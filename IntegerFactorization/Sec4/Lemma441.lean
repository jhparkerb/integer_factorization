module

public import IntegerFactorization.Sec4.E0Calculus
public import IntegerFactorization.Sec4.BoxWindow
public import IntegerFactorization.Sec3.Lemma364
public import IntegerFactorization.Prop24
public import IntegerFactorization.Sec4.Lemma43
public import IntegerFactorization.Sec4.Lemma421

@[expose] public section

/-!
# Lemma 4.4(1) — local second-moment concentration at algebraic nodes
(PDF pp. 35–38), item L4.4(1)

Depth 1: `lemma_4_4_1` is proved from skeleton steps, one theorem per
claim of the paper's proof. The assembly does the parts the paper leaves implicit: the
classification of pairs of `A_clean²`, the variance bound and Chebyshev's inequality, and the
summation of the `E_sk` bound.

Each moment step is stated under both laws (`lap = true`: `P_Lap(·|U ∩ L̃_N)`; `lap = false`:
`P₀(·|U)`). The paper proves them under `P₀` and transfers them to `P_Lap` in its last paragraph
(PDF p. 38, Lemma 4.2(3)(c)), "preserving every stated inequality"; at depth 2 each
step splits into its `P₀` part and the transfer.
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

/-! ### Evaluation data of a node (the input of Lemma 4.2(3) at a node)

The ancestors `a*_t` (`t < r`), followed by `e ≤ 2` extra points of `Λ_{q,r_q} ∩ B_q`
(`a₁, a₂`), form the evaluation points of an `EvalData`; the special prime `(q, r_q)` is the
optional condition on the `S` side. The facts below are the copy of the relevant part of
`NodeHyp.ancestorHyp` (which lives downstream, in `Sec6/TreeCancel.lean`); every name carries the
prefix `ev_` to avoid clashes. -/

namespace PolyCtx

variable (C : PolyCtx)

theorem sl_true (D : NodeData) : C.sl D true = C.sliceS D := rfl

theorem sl_false (D : NodeData) : C.sl D false = C.sliceO D := rfl

theorem ev_jj_chain {D : NodeData} (hD : C.NodeHyp D) :
    ∀ t₁ t₂ : Fin D.r, t₁ < t₂ → D.jj t₁ + 2 ≤ D.jj t₂ := by
  have hstep := hD.2.2.2.2.2.2.2.2.1
  have key : ∀ k : ℕ, ∀ t₁ t₂ : Fin D.r, (t₂ : ℕ) = t₁ + k + 1 → D.jj t₁ + 2 ≤ D.jj t₂ := by
    intro k
    induction k with
    | zero => intro t₁ t₂ h; exact hstep t₁ t₂ (by omega)
    | succ k ih =>
      intro t₁ t₂ h
      have hlt : (t₁ : ℕ) + k + 1 < D.r := by have := t₂.2; omega
      have h1 := ih t₁ ⟨t₁ + k + 1, hlt⟩ rfl
      have h2 := hstep ⟨t₁ + k + 1, hlt⟩ t₂ (by simp; omega)
      omega
  intro t₁ t₂ h
  exact key (t₂ - t₁ - 1) t₁ t₂ (by have : (t₁ : ℕ) < t₂ := h; omega)

theorem ev_jj_lt_j {D : NodeData} (hD : C.NodeHyp D) : ∀ t : Fin D.r, D.jj t + 2 ≤ D.j := by
  have hlast := hD.2.2.2.2.2.2.2.2.2.1
  intro t
  have hr : 0 < D.r := by have := t.2; omega
  set l : Fin D.r := ⟨D.r - 1, by omega⟩
  have hl := hlast l (by simp [l]; omega)
  rcases eq_or_lt_of_le (show (t : ℕ) ≤ l by simp [l]; omega) with h | h
  · rw [show t = l from Fin.ext h]; exact hl
  · have := C.ev_jj_chain hD t l h; omega

/-- Integer form of membership in `B_q`. -/
theorem ev_box_ints {q : ℕ} {w : ℤ × ℤ} (hB : w ∈ C.P.Bq q) :
    3 * (C.P.Efun q : ℤ) ≤ 4 * w.1 ∧ w.1 ≤ C.P.Efun q ∧ (C.P.Efun q : ℤ) ≤ 8 * w.2 ∧
      4 * w.2 ≤ C.P.Efun q := by
  have hB' := hB
  simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hB'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hB'
  have q1 : 3 * (C.P.Efun q : ℚ) ≤ 4 * (w.1 : ℚ) := by linarith
  have q3 : (C.P.Efun q : ℚ) ≤ 8 * (w.2 : ℚ) := by linarith
  have q4 : 4 * (w.2 : ℚ) ≤ (C.P.Efun q : ℚ) := by linarith
  exact ⟨by exact_mod_cast q1, h2, by exact_mod_cast q3, by exact_mod_cast q4⟩

/-- `E_q ≥ 1` for `q ∈ (B, Q₀]`. -/
theorem ev_Efun_pos {q : ℕ} (hP : C.P.Spec) (hL : LargeN C.P.N) (hBq : C.P.B < q)
    (hqQ : q ≤ C.P.Q0) : 1 ≤ C.P.Efun q := by
  obtain ⟨h1, -⟩ := Params.E_two_sided hP hL hBq hqQ
  have hK := Params.K_ge hP hL
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hs : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hq1
  have : (1 : ℝ) ≤ C.P.Efun q := by nlinarith
  exact_mod_cast this

/-- The ladder facts along the ancestors of a node. -/
theorem ev_anc_facts {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N) (hD : C.NodeHyp D) :
    (∀ t, 8 * C.P.Efun D.q < C.P.Efun (D.p t)) ∧
    (∀ t t' : Fin D.r, t < t' → 8 * C.P.Efun (D.p t') < C.P.Efun (D.p t)) ∧
    (∀ t, 3 * (C.P.Efun (D.p t) : ℤ) ≤ 4 * (D.astar t).1 ∧ (D.astar t).1 ≤ C.P.Efun (D.p t) ∧
      (C.P.Efun (D.p t) : ℤ) ≤ 8 * (D.astar t).2 ∧ 4 * (D.astar t).2 ≤ C.P.Efun (D.p t)) := by
  have hch := C.ev_jj_chain hD
  have hjj := C.ev_jj_lt_j hD
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, -, -, -⟩ := hD
  refine ⟨fun t => Params.chain_step hP hL (hall t).1 hj (hjj t) (hall t).2.1 hqb,
    fun t t' h => Params.chain_step hP hL (hall t).1 (hall t').1 (hch t t' h) (hall t).2.1
      (hall t').2.1, fun t => C.ev_box_ints (hall t).2.2.1⟩

/-- `∏_t (2 a*_t) · ∏ (2 e_i) ≤ L_N(2/3, 0.75)` for the evaluation points of a node (Lemma 2.8(3):
`∑_t ln(2E_{p_t}) ≤ ⅞ ln Q₀ + 0.01Λ_{2/3}` and `ln(2E_q) ≤ ½ℓ̂_Q + 2Λ_{1/3} + 5`). -/
theorem ev_prod_bound {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hD : C.NodeHyp D)
    {e : ℕ} (he : e ≤ 2) (ext : Fin e → ℤ × ℤ)
    (hext : ∀ i, 1 ≤ (ext i).1 ∧ (ext i).1 ≤ C.P.Efun D.q) :
    (((∏ s : Fin (D.r + e), 2 * (Fin.append D.astar ext s).1 : ℤ)) : ℝ) ≤ L23 C.P.N 0.75 := by
  classical
  have hD' := hD
  obtain ⟨hj, hqp, hqb, -, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hD'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hEpos : ∀ i : Fin D.r, (0 : ℝ) < C.P.Efun (D.p i) := fun i => by
    have := hEq8 i
    exact_mod_cast (by omega : 0 < C.P.Efun (D.p i))
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  push_cast
  -- the chain
  set p' : ℕ → ℕ := fun t => if h : t < D.r then D.p ⟨t, h⟩ else 0 with hp'
  set j' : ℕ → ℕ := fun t => if h : t < D.r then D.jj ⟨t, h⟩ else 0 with hj'
  have hb : ∀ t < D.r, j' t < C.P.J ∧ C.P.InBucket (j' t) (p' t) := by
    intro t ht
    simp only [hp', hj', dite_eq_left ht]
    exact ⟨(hall ⟨t, ht⟩).1, (hall ⟨t, ht⟩).2.1⟩
  have hs : ∀ t, t + 1 < D.r → j' t + 2 ≤ j' (t + 1) := by
    intro t ht
    have ht0 : t < D.r := by omega
    simp only [hj', dite_eq_left ht, dite_eq_left ht0]
    exact hstep ⟨t, ht0⟩ ⟨t + 1, ht⟩ rfl
  obtain ⟨-, -, -, hsum, hsum2⟩ := hch D.r p' j' hb hs  -- Lemma 2.8(3), chain clause
  have hA : (∏ i : Fin D.r, (2 * (((D.astar i).1 : ℤ) : ℝ))) ≤
      ∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · obtain ⟨b1, -, -, -⟩ := hbox i
      have : (0 : ℤ) ≤ (D.astar i).1 := by omega
      have : (0 : ℝ) ≤ (((D.astar i).1 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · have h := (hbox i).2.1
      have : (((D.astar i).1 : ℤ) : ℝ) ≤ C.P.Efun (D.p i) := by exact_mod_cast h
      linarith
  have hB : (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) =
      exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [exp_log (by have := hEpos i; linarith)]
  have hS : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) =
      ∑ t ∈ Finset.range D.r, log (2 * (C.P.Efun (p' t) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => log (2 * (C.P.Efun (p' t) : ℝ))) D.r]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hp']
  -- the extra points
  have hE1r : (1 : ℝ) ≤ 2 * (C.P.Efun D.q : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
    linarith
  have hq2 : (∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))) ≤ (2 * (C.P.Efun D.q : ℝ)) ^ 2 := by
    calc (∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))) ≤ ∏ _i : Fin e, (2 * (C.P.Efun D.q : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · have : (0 : ℝ) ≤ (((ext i).1 : ℤ) : ℝ) := by
              exact_mod_cast (by have := (hext i).1; omega : (0 : ℤ) ≤ (ext i).1)
            linarith
          · have : (((ext i).1 : ℤ) : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast (hext i).2
            linarith
      _ = (2 * (C.P.Efun D.q : ℝ)) ^ e := by simp
      _ ≤ (2 * (C.P.Efun D.q : ℝ)) ^ 2 := pow_le_pow_right₀ hE1r he
  have hct := Params.chain_term hP hL (t := 0) (j := D.j) (p := D.q) hj (by omega) hqb
  simp only [pow_zero, mul_one] at hct
  have hlogq : log ((2 * (C.P.Efun D.q : ℝ)) ^ 2) = 2 * log (2 * (C.P.Efun D.q : ℝ)) := by
    rw [log_pow]; push_cast; ring
  have hEq2 : (2 * (C.P.Efun D.q : ℝ)) ^ 2 = exp (2 * log (2 * (C.P.Efun D.q : ℝ))) := by
    rw [← hlogq, exp_log (by positivity)]
  -- numerics
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hQn1, hQn2⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨-, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hΛ : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]; nlinarith
  have htot : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
      2 * log (2 * (C.P.Efun D.q : ℝ)) ≤ 0.75 * Lambda23 (C.P.N : ℝ) := by
    rw [hS]
    linarith
  calc (∏ i : Fin D.r, (2 * (((D.astar i).1 : ℤ) : ℝ))) * ∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))
      ≤ (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) * (2 * (C.P.Efun D.q : ℝ)) ^ 2 := by
        refine mul_le_mul hA hq2 ?_ ?_
        · exact Finset.prod_nonneg fun i _ => by
            have : (0 : ℤ) ≤ ((ext i).1) := by have := (hext i).1; omega
            have : (0 : ℝ) ≤ (((ext i).1 : ℤ) : ℝ) := by exact_mod_cast this
            linarith
        · exact Finset.prod_nonneg fun i _ => by have := hEpos i; linarith
    _ = exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
          2 * log (2 * (C.P.Efun D.q : ℝ))) := by
        rw [hB, hEq2, exp_add]
    _ ≤ L23 C.P.N 0.75 := by
        unfold L23; exact exp_le_exp.2 htot

/-- The evaluation data of a node: the ancestors, followed by `e` extra points. -/
def evAnc (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) : EvalData C where
  R := D.r + e
  v := Fin.append D.astar ext
  opt := if s then some (D.q, D.rq) else none

theorem evAnc_E_ext (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) (c : C.Vec)
    (i : Fin e) : (C.evAnc D s ext).E c (Fin.natAdd D.r i) = C.f c (ext i).1 (ext i).2 := by
  simp [EvalData.E, evAnc, Fin.append_right]

theorem evAnc_E_anc (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) (c : C.Vec)
    (i : Fin D.r) :
    (C.evAnc D s ext).E c (Fin.castAdd e i) = C.f c (D.astar i).1 (D.astar i).2 := by
  simp [EvalData.E, evAnc, Fin.append_left]

/-- **The evaluation data of a node satisfies `V.Hyp` and cuts out the slice `U_s`.** -/
theorem ev_data {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hNH : C.NodeHyp D)
    (s : Bool) {e : ℕ} (he : e ≤ 2) (ext : Fin e → ℤ × ℤ)
    (hext : ∀ i, ext i ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd ((ext i).1 * C.g₁ - (ext i).2 * C.g₀) C.N = 1)
    (hinj : Function.Injective ext) :
    ∃ w : Fin (C.evAnc D s ext).R → ℤ, (C.evAnc D s ext).Hyp ∧
      (C.evAnc D s ext).slice D.r w = C.sl D s := by
  classical
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hextB : ∀ i, ext i ∈ C.P.Bq D.q := fun i =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hext i).1).1).1
  have hextP : ∀ i, Int.gcd (ext i).1 (ext i).2 = 1 := fun i =>
    (Finset.mem_filter.1 (hext i).1).2
  have hextbox := fun i => C.ev_box_ints (hextB i)
  have hv_good : ∀ s' : Fin (D.r + e), 1 ≤ (Fin.append D.astar ext s').1 ∧
      1 ≤ (Fin.append D.astar ext s').2 ∧
      Int.gcd (Fin.append D.astar ext s').1 (Fin.append D.astar ext s').2 = 1 ∧
      3 * (Fin.append D.astar ext s').2 ≤ (Fin.append D.astar ext s').1 ∧
      Int.gcd ((Fin.append D.astar ext s').1 * C.g₁ - (Fin.append D.astar ext s').2 * C.g₀)
        C.N = 1 := by
    intro s'
    induction s' using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      obtain ⟨b1, b2, b3, b4⟩ := hbox i
      have h8 := hEq8 i
      exact ⟨by omega, by omega, (hall i).2.2.2.1, by omega, (hall i).2.2.2.2.1⟩
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨b1, b2, b3, b4⟩ := hextbox i
      exact ⟨by omega, by omega, hextP i, by omega, (hext i).2⟩
  have hfirst : ∀ i j : Fin D.r, i < j → (D.astar j).1 < (D.astar i).1 := by
    intro i j hij
    obtain ⟨a1, a2, a3, a4⟩ := hbox i
    obtain ⟨b1, b2, b3, b4⟩ := hbox j
    have := hEt8 i j hij
    omega
  have hgt : ∀ i : Fin D.r, (C.P.Efun D.q : ℤ) < (D.astar i).1 := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := hbox i
    have := hEq8 i
    omega
  have hvinj : Function.Injective (Fin.append D.astar ext) := by
    intro s1 s2 h
    induction s1 using Fin.addCases with
    | left i =>
      induction s2 using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h
        by_contra hne
        have hij : i ≠ j := fun hh => hne (by rw [hh])
        rcases lt_or_gt_of_ne hij with hl | hl
        · have := hfirst i j hl; rw [h] at this; exact lt_irrefl _ this
        · have := hfirst j i hl; rw [h] at this; exact lt_irrefl _ this
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h1 := hgt i
        have h2 := (hextbox j).2.1
        rw [h] at h1
        omega
    | right i =>
      induction s2 using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h1 := hgt j
        have h2 := (hextbox i).2.1
        rw [← h] at h1
        omega
      | right j =>
        simp only [Fin.append_right] at h
        rw [hinj h]
  have hcross : ∀ s1 s2 : Fin (D.r + e), s1 ≠ s2 →
      (Fin.append D.astar ext s1).1 * (Fin.append D.astar ext s2).2 ≠
        (Fin.append D.astar ext s1).2 * (Fin.append D.astar ext s2).1 := by
    intro s1 s2 hne heq
    apply hne
    apply hvinj
    obtain ⟨a1, b1, g1, -, -⟩ := hv_good s1
    obtain ⟨a2, b2, g2, -, -⟩ := hv_good s2
    exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) g1 g2
      (by linarith)
  refine ⟨fun t => if h : (t : ℕ) < D.r then
      (if s then (D.yS ⟨t, h⟩ : ℤ) else (D.yO ⟨t, h⟩ : ℤ)) else 0, ?_, ?_⟩
  · unfold EvalData.Hyp
    dsimp only [evAnc]
    refine ⟨by omega, fun s1 s2 hne => hcross s1 s2 hne, fun s' => ?_, ?_,
      fun s' => (hv_good s').2.2.2.2, ?_⟩
    · obtain ⟨a1, b1, g1, h3, -⟩ := hv_good s'
      exact ⟨g1, h3, by omega⟩
    · have h := C.ev_prod_bound hP hL hch hNH' he ext (fun i => by
        obtain ⟨b1, b2, b3, b4⟩ := hextbox i
        exact ⟨by omega, b2⟩)
      have h0 : 0 ≤ Lambda23 (C.P.N : ℝ) := by
        rw [(hL.scales).2]
        exact mul_nonneg (by linarith [hL.U]) (by linarith [hL.lam])
      refine h.trans ?_
      unfold L23
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by norm_num) h0)
    · intro q rq hopt
      cases s
      · simp at hopt
      · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hopt
        obtain ⟨rfl, rfl⟩ := hopt
        have hqN : ¬ D.q ∣ C.N := by
          intro h
          apply hqexc
          unfold Params.Qexc
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hBq, hqQ⟩, hqp, Or.inl h⟩
        have h3 : ¬ D.q ∣ 3 := by
          intro h
          have h1 := Nat.le_of_dvd (by norm_num) h
          have h2 := Params.B_ge hP hL
          have h4 : (4 : ℕ) ≤ 2 ^ 100 := by norm_num
          omega
        refine ⟨hqp, hBq, hqQ, fun hdiv => ?_, hrq⟩
        rcases (Nat.Prime.dvd_mul hqp).1 hdiv with h | h
        · exact h3 h
        · exact hqN h
  · -- the slice
    ext c
    cases s
    · rw [C.sl_false]
      constructor
      · intro hc
        rw [EvalData.slice, Finset.mem_filter] at hc
        obtain ⟨hcB, h1, hopt⟩ := hc
        simp only [PolyCtx.sliceO, Finset.mem_filter]
        refine ⟨hcB, fun t => ?_⟩
        have := h1 (Fin.castAdd e t) (by simp)
        rw [C.evAnc_E_anc] at this
        simpa using this
      · intro hc
        simp only [PolyCtx.sliceO, Finset.mem_filter] at hc
        obtain ⟨hcB, hy⟩ := hc
        rw [EvalData.slice, Finset.mem_filter]
        refine ⟨hcB, fun s' hs' => ?_, by simp [EvalData.OptCond, evAnc]⟩
        have hs'' : s' = Fin.castAdd e ⟨s', hs'⟩ := Fin.ext rfl
        rw [hs'', C.evAnc_E_anc]
        simp [hy, hs']
    · rw [C.sl_true]
      constructor
      · intro hc
        rw [EvalData.slice, Finset.mem_filter] at hc
        obtain ⟨hcB, h1, hopt⟩ := hc
        simp only [PolyCtx.sliceS, Finset.mem_filter]
        refine ⟨hcB, fun t => ?_, ?_⟩
        · have := h1 (Fin.castAdd e t) (by simp)
          rw [C.evAnc_E_anc] at this
          simpa using this
        · simpa [EvalData.OptCond, evAnc] using hopt
      · intro hc
        simp only [PolyCtx.sliceS, Finset.mem_filter] at hc
        obtain ⟨hcB, hy, hq⟩ := hc
        rw [EvalData.slice, Finset.mem_filter]
        refine ⟨hcB, fun s' hs' => ?_, by simpa [EvalData.OptCond, evAnc] using hq⟩
        have hs'' : s' = Fin.castAdd e ⟨s', hs'⟩ := Fin.ext rfl
        rw [hs'', C.evAnc_E_anc]
        simp [hy, hs']

end PolyCtx

/-- **L4.4(1) (depth 2, evaluation data)**: the data `V` of Lemma 4.2(3) for the node: evaluation
points `a*_t` (`t < r`), then `a₁, a₂` (a single point if `a₁ = a₂`), the special prime `(q, r_q)`
on the `S` side (none on the `O` side), the fiber values `y*_{t,s}`, such that `V.slice r w` is the
conditioning set `U_s`, it meets `B̃_core` (`NodeSetting`), and `V.Hyp` holds. The hypotheses
`V.Hyp` are: `R ≤ (J+1)/2 + 3`; pairwise non-proportionality (`R_anc ≠ 0` since `q ∤ R_anc`,
`Δ_t(a) > 0` from `A_alg` (i), `a₁ ≠ a₂` primitive); `gcd = 1`, `3b ≤ a`, `b ≥ 1` (`B_q`);
`∏ 2a ≤ L_N(2/3, 0.80)` (`∏_t(2a*_t)(2E_q)² ≤ L_N(2/3,0.75)`, Lemma 2.8(3)); coprimality to `N`
(`NodeHyp`, `A_alg`); `q` prime in `(B, Q₀]`, `q ∤ 3N`, `r_q < q`. Proved from `PolyCtx.ev_data`. -/
theorem exists_evalData_of_nodeSetting : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ s : Bool,
      ∃ (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (i j : Fin V.R), V.Hyp ∧ r ≤ V.R ∧
        V.slice r w = C.sl D s ∧ (V.slice r w ∩ C.Bcore).Nonempty ∧
        ∀ c, V.E c i = C.f c w₁.1 w₁.2 ∧ V.E c j = C.f c w₂.1 w₂.2 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hS w₁ hw₁ w₂ hw₂ s
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨hHyp, -, hNH, hneS, hneO, hcl⟩ := hS
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  by_cases h12 : w₁ = w₂
  · subst h12
    obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 1) (by norm_num) (fun _ => w₁)
      (fun _ => hmem w₁ hw₁) (fun a b _ => Subsingleton.elim a b)
    refine ⟨C.evAnc D s (fun _ : Fin 1 => w₁), D.r, w, Fin.natAdd D.r (0 : Fin 1),
      Fin.natAdd D.r (0 : Fin 1), hV, ?_, hsl, ?_, ?_⟩
    · show D.r ≤ D.r + 1
      omega
    · rw [hsl]; exact hne
    · intro c
      exact ⟨C.evAnc_E_ext D s _ c 0, C.evAnc_E_ext D s _ c 0⟩
  · have hext : ∀ i : Fin 2, (![w₁, w₂] i) ∈ C.P.latBoxPrim D.q D.rq ∧
        Int.gcd ((![w₁, w₂] i).1 * C.g₁ - (![w₁, w₂] i).2 * C.g₀) C.N = 1 := by
      intro i
      fin_cases i
      · exact hmem w₁ hw₁
      · exact hmem w₂ hw₂
    have hinj : Function.Injective ![w₁, w₂] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 2) (by norm_num) ![w₁, w₂] hext hinj
    refine ⟨C.evAnc D s ![w₁, w₂], D.r, w, Fin.natAdd D.r (0 : Fin 2),
      Fin.natAdd D.r (1 : Fin 2), hV, ?_, hsl, ?_, ?_⟩
    · show D.r ≤ D.r + 2
      omega
    · rw [hsl]; exact hne
    · intro c
      exact ⟨C.evAnc_E_ext D s _ c 0, C.evAnc_E_ext D s _ c 1⟩

/-- **Fiber tail at a node** (Lemma 4.2(3)(a) for the evaluation data of the ancestors alone): the
mass of `U_s` outside `B̃_mid`, and with `8‖c̃‖_∞ > 5W`, is at most `L_N(1/3,−5) Z₀(U_s)`; and
`Z₀(U_s) > 0`. -/
theorem Z0_sl_pos_and_tails_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ s : Bool, 0 < C.Z0 (C.sl D s) ∧
      C.Z0 (C.sl D s \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (C.sl D s) ∧
      C.Z0 ((C.sl D s).filter fun c => 8 * C.linf c > 5 * P.W) ≤
        L13 P.N (-5) * C.Z0 (C.sl D s) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := EvParams.of_eventually (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ((lemma_4_2_3.and hLN).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨h423, hL⟩, -, hch⟩ C hCP D A hS s
  subst hCP
  obtain ⟨hHyp, -, hNH, hneS, hneO, hcl⟩ := hS
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  have hpos : 0 < C.Z0 (C.sl D s) := by
    obtain ⟨c0, hc0⟩ := hne
    have hc0S := (Finset.mem_inter.1 hc0).1
    have hc0B : c0 ∈ C.Bt := (Finset.mem_filter.1 (Finset.mem_inter.1 hc0).2).1
    have hg : 0 < C.GLap c0 := by
      unfold PolyCtx.GLap
      rw [ite_eq_left hc0B]
      exact exp_pos _
    calc 0 < C.GLap c0 := hg
      _ ≤ C.Z0 (C.sl D s) := by
        unfold PolyCtx.Z0
        exact Finset.single_le_sum (f := C.GLap) (fun c _ => C.GLap_nonneg c) hc0S
  obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 0) (by norm_num)
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun a _ _ => a.elim0)
  have hsl' : (C.evAnc D s (fun i : Fin 0 => i.elim0)).slice
      (C.evAnc D s (fun i : Fin 0 => i.elim0)).R w = C.sl D s := hsl
  obtain ⟨h1, h2⟩ := (h423 C rfl hHyp _ hV w).1 (by rw [hsl']; exact hne)
  rw [hsl'] at h1 h2
  exact ⟨hpos, h1, h2⟩

/-- **L4.4(1) (depth 2, one-sided transfer)** (PDF p. 38, Lemma 4.2(3)(c)): for any `[0,1]`-valued
function of `f_{c̃}(a₁), f_{c̃}(a₂)`, `a₁, a₂ ∈ A_clean` (`a₁ = a₂` allowed), on either side,
`|E_{P_Lap(·|U∩L̃_N)} − E_{P₀(·|U)}| ≤ 2εE_{P₀} + 5ε`, `ε = L_N(1/3,−5)`. This is Lemma 4.2(3)(c)
with evaluation points `a*_t`, `a₁`, `a₂` (`r ≤ (J+1)/2` plus two) and the special-prime condition;
its `V.Hyp` needs Lemma 2.8(3) (size of `∏ 2a*_t · (2E_q)²`), non-proportionality and
coprimality. -/
theorem abs_E0_lap_sub_P0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ g : ℤ → ℤ → ℝ,
      (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
      |C.E0 (C.US D true) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.US D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.US D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) ∧
      |C.E0 (C.UO D true) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.UO D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.UO D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) := by
  refine (exists_evalData_of_nodeSetting.and lemma_4_2_3).mono ?_
  rintro P hP ⟨hev, h423⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ g hg
  have key : ∀ s : Bool,
      |C.E0 (C.sl D s ∩ C.LNBt) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.sl D s) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.sl D s) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) := by
    intro s
    obtain ⟨V, r, w, i, j, hVH, hr, hsl, hne, hE⟩ := hev C hCP D A hset w₁ hw₁ w₂ hw₂ s
    have h := (h423 C hCP hset.1 V hVH w).2.2 r hr hne (fun x => g (x i) (x j))
      (fun x => hg _ _)
    have hφ : (fun x : Fin V.R → ℤ => g (x i) (x j)) ∘ V.E =
        fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2) := by
      funext c
      show g (V.E c i) (V.E c j) = g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)
      rw [(hE c).1, (hE c).2]
    rw [hφ, hsl] at h
    exact h
  exact ⟨by simpa [PolyCtx.US, PolyCtx.sl] using key true,
    by simpa [PolyCtx.UO, PolyCtx.sl] using key false⟩

/-- **L4.4(1) (depth 2, transfer `P₀ → P_Lap`)**: for any `[0,1]`-valued function of
`f_{c̃}(a₁), f_{c̃}(a₂)` on both sides, `|E_{Lap⊗Lap} − E_{P₀⊗P₀}| ≤ 6εE_{P₀⊗P₀} + 15ε`
(`(1 ± 2ε)² ≥ 1 ± 6ε`, `5ε(1+2ε) + 5ε ≤ 15ε`, `ε ≤ 1/2`), from `abs_E0_lap_sub_P0_le` applied to
one side at a time. -/
theorem abs_E2_lap_sub_P0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ G : ℤ → ℤ → ℤ → ℤ → ℝ,
      (∀ m₁ m₂ n₁ n₂, G m₁ m₂ n₁ n₂ ∈ Set.Icc (0 : ℝ) 1) →
      |C.E2 (C.US D true) (C.UO D true) (C.evalFn w₁ w₂ G) -
          C.E2 (C.US D false) (C.UO D false) (C.evalFn w₁ w₂ G)| ≤
        6 * L13 P.N (-5) * C.E2 (C.US D false) (C.UO D false) (C.evalFn w₁ w₂ G) +
          15 * L13 P.N (-5) := by
  have H := abs_E0_lap_sub_P0_le.and
    (EvParams.of_eventually (Φ := fun P => L13 P.N (-5) ≤ 1 / 2) (by
      filter_upwards [eventually_const_le_L13 2 (δ := 5) (by norm_num)] with N h P hPN _
      subst hPN
      have h1 : L13 (P.N : ℝ) (-5) * L13 (P.N : ℝ) 5 = 1 := by
        rw [L13_mul]; unfold L13; norm_num
      have hp : 0 < L13 (P.N : ℝ) (-5) := exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]))
  refine H.mono fun P _ ⟨h0, hε⟩ => ?_
  intro C hCP D A hset w₁ hw₁ w₂ hw₂ G hG
  subst hCP
  exact C.E2_transfer_gen (exp_pos _).le hε w₁ w₂ G hG
    (fun g hg => (h0 C rfl D A hset w₁ hw₁ w₂ hw₂ g hg).1)
    (fun g hg => (h0 C rfl D A hset w₁ hw₁ w₂ hw₂ g hg).2)

/-! ### The box average (redesign of the shift bridges)

The paper shifts `f_{c̃}` by `3 P_anc (b₂X − a₂Y) ∑ w_s X^s(−Y)^{n−s}` with `w` uniform in the box
`[−W₀, W₀]^{n+1}` (PDF p. 36). Proposition 2.4 turns the box sum into a mixture of window
sums (`prop_2_4`), and Lemma 4.2(4) (`lemma_4_2_4`, for a finitely supported measure on a subgroup
`L`) turns the box average of `Φ(c̃ + δ(w))` into `E_{P₀(·|U)}[Φ]`. The names of this section carry
the prefix `bx` (they do not clash with the `E0` calculus of `Lemma442.lean`). -/

namespace PolyCtx

variable (C : PolyCtx)

/-- The average of `Φ(c̃ + δ(x))` over the box. -/
noncomputable def boxAvg (n W₀ : ℕ) (δ : (Fin (n + 1) → ℤ) → C.Vec) (Φ : C.Vec → ℝ)
    (c : C.Vec) : ℝ :=
  (∑ x ∈ boxZ n W₀, Φ (c + δ x)) / ((2 * (W₀ : ℝ) + 1) ^ (n + 1))

end PolyCtx

open Classical in
/-- **Lemma 4.2(4) for a box average** (`lemma_4_2_4` with `μ` the push-forward of the uniform
measure on the box). -/
theorem E0_boxAvg_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (cstar : C.Vec) (L : AddSubgroup C.Vec) (εtail : ℝ) (Δ n W₀ : ℕ)
      (δ : (Fin (n + 1) → ℤ) → C.Vec),
      0 ≤ εtail →
      C.Z0 ((C.Bt.filter fun c => c - cstar ∈ L).filter fun c => 8 * C.linf c > 5 * P.W) ≤
        εtail * C.Z0 (C.Bt.filter fun c => c - cstar ∈ L) →
      (∀ x ∈ boxZ n W₀, δ x ∈ L ∧ C.linf (δ x) ≤ Δ) → 1 ≤ Δ → 8 * Δ ≤ P.W →
      ((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        exp (-(((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W)) *
            C.E0 (C.Bt.filter fun c => c - cstar ∈ L) Φ - εtail ≤
          C.E0 (C.Bt.filter fun c => c - cstar ∈ L) (C.boxAvg n W₀ δ Φ) ∧
        C.E0 (C.Bt.filter fun c => c - cstar ∈ L) (C.boxAvg n W₀ δ Φ) ≤
          exp (((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W) *
            C.E0 (C.Bt.filter fun c => c - cstar ∈ L) Φ + εtail := by
  classical
  refine lemma_4_2_4.mono fun P _ h4 => ?_
  intro C hCP hHyp cstar L εtail Δ n W₀ δ hε0 htail hsupp hΔ1 hΔW hlip Φ hΦ
  subst hCP
  set U := C.Bt.filter fun c => c - cstar ∈ L with hUdef
  have hcard : ((boxZ n W₀).card : ℝ) = (2 * (W₀ : ℝ) + 1) ^ (n + 1) :=
    card_boxZ_real n W₀
  have hcpos : (0 : ℝ) < ((boxZ n W₀).card : ℝ) := by
    rw [hcard]; positivity
  set μ : C.Vec →₀ ℝ :=
    ∑ x ∈ boxZ n W₀, Finsupp.single (δ x) (1 / ((boxZ n W₀).card : ℝ))
    with hμ
  have hsumf : ∀ f : C.Vec → ℝ → ℝ, (∀ a, f a 0 = 0) →
      (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
      μ.sum f = ∑ x ∈ boxZ n W₀, f (δ x) (1 / ((boxZ n W₀).card : ℝ)) := by
    intro f h0 hadd
    rw [hμ, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 _)
  have hmass : μ.sum (fun _ m => m) = 1 := by
    rw [hsumf _ (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hcpos.ne'
  have hnn : ∀ δ', 0 ≤ μ δ' := by
    intro δ'
    rw [hμ, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun x _ => by
      rw [Finsupp.single_apply]; split_ifs <;> positivity
  have hsuppμ : ∀ δ' ∈ μ.support, δ' ∈ L ∧ C.linf δ' ≤ Δ := by
    intro δ' hδ'
    have := Finsupp.support_finsetSum hδ'
    rw [Finset.mem_biUnion] at this
    obtain ⟨x, hx, hδx⟩ := this
    have := Finsupp.support_single_subset hδx
    rw [Finset.mem_singleton] at this
    subst this
    exact hsupp x hx
  have key := h4 C rfl hHyp cstar L εtail Δ μ
  dsimp only at key
  obtain ⟨hlow, hup⟩ := key hε0 htail hsuppμ hnn hmass hΔ1 hΔW hlip Φ hΦ
  have hboxc : ∀ c, C.boxAvg n W₀ δ Φ c =
      1 / ((boxZ n W₀).card : ℝ) * ∑ x ∈ boxZ n W₀, Φ (c + δ x) := by
    intro c
    unfold PolyCtx.boxAvg
    rw [hcard, one_div, inv_mul_eq_div]
  have hEA : μ.sum (fun δ' m => m * C.E0 U (fun c => Φ (c + δ'))) =
      C.E0 U (C.boxAvg n W₀ δ Φ) := by
    rw [hsumf _ (fun _ => by simp) (fun _ _ _ => by ring)]
    beta_reduce
    rw [← Finset.mul_sum, ← C.E0_sum (boxZ n W₀) U (fun x c => Φ (c + δ x)),
      ← C.E0_const_mul]
    congr 1
    funext c
    exact (hboxc c).symm
  rw [hEA] at hlow hup
  exact ⟨hlow, hup⟩

/-- Reindexing a symmetric window by `z ↦ −z`. -/
theorem bx_sum_neg (R : ℕ) (g : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc (-(R : ℤ)) R, g (-z) = ∑ z ∈ Finset.Icc (-(R : ℤ)) R, g z := by
  refine Finset.sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
  · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

/-! ### The shift vectors `δ(x) = 3 P_anc(X,Y)(b₂X − a₂Y) ∑_s x_s X^s(−Y)^{n−s}` (as coefficient
vectors) -/

namespace NodeData

/-- `G(X) = ∏_{t<r}(b*_t X − a*_t) · (b₂ X − a₂)`, the dehomogenization of
`P_anc(X,Y)(b₂X − a₂Y)`. -/
noncomputable def Ghat (D : NodeData) (w₂ : ℤ × ℤ) : Polynomial ℤ :=
  (∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1)) *
    (Polynomial.C w₂.2 * Polynomial.X - Polynomial.C w₂.1)

/-- `H_x(X) = ∑_k x_k (−1)^{n−k} X^k`, the dehomogenization of `∑ x_k X^k (−Y)^{n−k}`. -/
noncomputable def Hhat (n : ℕ) (x : Fin (n + 1) → ℤ) : Polynomial ℤ :=
  ∑ k : Fin (n + 1), Polynomial.C (x k * (-1) ^ (n - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

/-- `1 + ‖G‖₁` (the sum is over the coefficients up to degree `d`). -/
noncomputable def GL1 (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs

theorem Ghat_natDegree (D : NodeData) (w₂ : ℤ × ℤ) : (D.Ghat w₂).natDegree ≤ D.r + 1 := by
  unfold NodeData.Ghat
  have hlin : ∀ b a : ℤ, (Polynomial.C b * Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by
    intro b a
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.natDegree_linear_le
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X -
      Polynomial.C (D.astar t).1)).natDegree ≤ D.r := by
    refine (Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun t : Fin D.r =>
      Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1)).trans ?_
    have hs : ∑ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X -
          Polynomial.C (D.astar t).1).natDegree ≤ ∑ _t : Fin D.r, 1 :=
      Finset.sum_le_sum fun (t : Fin D.r) _ => hlin (D.astar t).2 (D.astar t).1
    exact hs.trans (by simp)
  have h2 := hlin w₂.2 w₂.1
  omega

theorem Hhat_natDegree (n : ℕ) (x : Fin (n + 1) → ℤ) : (Hhat n x).natDegree ≤ n := by
  unfold Hhat
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)

end NodeData

/-- Evaluating `∑_{i ≤ k} P_i aⁱ b^{k−i}` as `b^k P(a/b)`. -/
theorem bx_hom_eval (P : Polynomial ℤ) {k : ℕ} (hk : P.natDegree ≤ k) (a b : ℤ) (hb : b ≠ 0) :
    (((∑ i ∈ Finset.range (k + 1), P.coeff i * a ^ i * b ^ (k - i) : ℤ)) : ℚ) =
      (b : ℚ) ^ k * Polynomial.eval ((a : ℚ) / b) (P.map (Int.castRingHom ℚ)) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [← Polynomial.eval₂_eq_eval_map,
    Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (Nat.lt_succ_of_le hk)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h : (b : ℚ) ^ k = (b : ℚ) ^ (k - i) * (b : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [h, div_pow]
  try simp only [eq_intCast]
  first | (field_simp; ring) | field_simp

theorem bx_Ghat_eval (D : NodeData) (w₂ : ℤ × ℤ) (a b : ℤ) (hb : b ≠ 0) :
    (b : ℚ) ^ (D.r + 1) * Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ)) =
      (((∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) : ℤ) :
        ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [NodeData.Ghat, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  simp only [eq_intCast]
  have hprod : (b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
      ((D.astar t).1 : ℚ)) = ∏ t : Fin D.r,
          ((((D.astar t).2 * a - (D.astar t).1 * b : ℤ)) : ℚ) := by
    calc (b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ))
        = (∏ _t : Fin D.r, (b : ℚ)) * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ)) := by simp
      _ = ∏ t : Fin D.r, ((b : ℚ) * (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ))) := (Finset.prod_mul_distrib).symm
      _ = _ := Finset.prod_congr rfl fun t _ => by
        push_cast
        first | (field_simp; ring) | field_simp
  have hQ : (b : ℚ) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ)) =
      (((w₂.2 * a - w₂.1 * b : ℤ)) : ℚ) := by
    push_cast
    first | (field_simp; ring) | field_simp
  calc (b : ℚ) ^ (D.r + 1) * ((∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
        ((D.astar t).1 : ℚ))) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ)))
      = ((b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
        ((D.astar t).1 : ℚ))) * ((b : ℚ) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ))) := by ring
    _ = _ := by
      rw [hprod, hQ]
      first | (push_cast; ring) | push_cast

theorem bx_Hhat_eval (n : ℕ) (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    (b : ℚ) ^ n * Polynomial.eval ((a : ℚ) / b) ((NodeData.Hhat n x).map (Int.castRingHom ℚ)) =
      (((∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) : ℤ)) : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [NodeData.Hhat, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [eq_intCast]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  have h : (b : ℚ) ^ n = (b : ℚ) ^ (n - (k : ℕ)) * (b : ℚ) ^ (k : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h, div_pow, neg_pow]
  first | (field_simp; ring) | field_simp

/-- The homogeneous evaluation of the shift: `F_{δ(x)}(a,b) = P_anc(a,b)(b₂a − a₂b) S_n(x)`. -/
theorem bx_GH_hom (D : NodeData) (w₂ : ℤ × ℤ) (d n : ℕ) (hn : d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    ∑ i : Fin (d + 1), (D.Ghat w₂ * NodeData.Hhat n x).coeff (i : ℕ) * a ^ (i : ℕ) *
        b ^ (d - (i : ℕ)) =
      (∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) *
        ∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) := by
  have hdeg : (D.Ghat w₂ * NodeData.Hhat n x).natDegree ≤ d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := D.Ghat_natDegree w₂
    have h2 := NodeData.Hhat_natDegree n x
    omega
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (D.Ghat w₂ * NodeData.Hhat n x).coeff i * a ^ i * b ^ (d - i)) (d + 1)]
  apply Int.cast_injective (α := ℚ)
  rw [bx_hom_eval _ hdeg a b hb, Polynomial.map_mul, Polynomial.eval_mul]
  have e1 := bx_Ghat_eval D w₂ a b hb
  have e2 := bx_Hhat_eval n x a b hb
  calc (b : ℚ) ^ d * (Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ)) *
        Polynomial.eval ((a : ℚ) / b) ((NodeData.Hhat n x).map (Int.castRingHom ℚ)))
      = ((b : ℚ) ^ (D.r + 1) *
          Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ))) *
        ((b : ℚ) ^ n * Polynomial.eval ((a : ℚ) / b)
          ((NodeData.Hhat n x).map (Int.castRingHom ℚ))) := by
        rw [hn]; ring
    _ = _ := by
        rw [e1, e2]
        exact (Int.cast_mul _ _).symm

/-- Coefficients of `G · H_x`. -/
theorem bx_GH_coeff (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) (i : ℕ) :
    (D.Ghat w₂ * NodeData.Hhat n x).coeff i =
      ∑ k : Fin (n + 1), if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0 := by
  unfold NodeData.Hhat
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
  by_cases h : (k : ℕ) ≤ i
  · simp only [h, ite_true]; exact Polynomial.coeff_mul_C _ _ _
  · simp only [h, ite_false]

theorem bx_GH_abs_le (D : NodeData) (w₂ : ℤ × ℤ) (n W₀ d : ℕ) (x : Fin (n + 1) → ℤ)
    (hx : ∀ k, |x k| ≤ W₀) (i : ℕ) (hi : i ≤ d) :
    |(D.Ghat w₂ * NodeData.Hhat n x).coeff i| ≤ (W₀ : ℤ) * ((D.GL1 w₂ d : ℕ) : ℤ) := by
  rw [bx_GH_coeff]
  set g : ℕ → ℤ := fun j => |(D.Ghat w₂).coeff j| with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => abs_nonneg _
  have hsum : ∑ k : Fin (n + 1), (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) ≤
      ∑ j ∈ Finset.range (d + 1), g j := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i then g (i - k) else 0) (n + 1)]
    calc ∑ k ∈ Finset.range (n + 1), (if k ≤ i then g (i - k) else 0)
        = ∑ k ∈ (Finset.range (n + 1)).filter (· ≤ i), g (i - k) :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ k ∈ Finset.range (i + 1), g (i - k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg0 _
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          omega
      _ = ∑ j ∈ Finset.range (i + 1), g j := by
          simpa using Finset.sum_range_reflect g (i + 1)
      _ ≤ ∑ j ∈ Finset.range (d + 1), g j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg0 _
          intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
  have hGL : ∑ j ∈ Finset.range (d + 1), g j ≤ ((D.GL1 w₂ d : ℕ) : ℤ) := by
    unfold NodeData.GL1
    push_cast
    have : ∑ j ∈ Finset.range (d + 1), g j =
        ∑ j ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff j).natAbs : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hg, Int.abs_eq_natAbs]
    rw [this]
    linarith
  calc |∑ k : Fin (n + 1), if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0|
      ≤ ∑ k : Fin (n + 1), |if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), (W₀ : ℤ) * (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h : (k : ℕ) ≤ i
        · simp only [h, ite_true]
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          calc |(D.Ghat w₂).coeff (i - (k : ℕ))| * |x k|
              ≤ |(D.Ghat w₂).coeff (i - (k : ℕ))| * W₀ :=
                mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
            _ = (W₀ : ℤ) * g (i - (k : ℕ)) := by
                change |(D.Ghat w₂).coeff (i - (k : ℕ))| * (W₀ : ℤ) =
                  (W₀ : ℤ) * |(D.Ghat w₂).coeff (i - (k : ℕ))|
                ring
        · simp [h]
    _ = (W₀ : ℤ) * ∑ k : Fin (n + 1), (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (W₀ : ℤ) * ((D.GL1 w₂ d : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left (hsum.trans hGL) (by positivity)

/-! ### Linear-algebraic setting of the shift -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `F_δ(a, b) = ∑ δᵢ aⁱ b^{d−i}`. -/
def Fhom (δ : C.Vec) (a b : ℤ) : ℤ :=
  ∑ i : Fin (C.d + 1), δ i * a ^ (i : ℕ) * b ^ (C.d - (i : ℕ))

theorem Fhom_add (δ δ' : C.Vec) (a b : ℤ) :
    C.Fhom (δ + δ') a b = C.Fhom δ a b + C.Fhom δ' a b := by
  unfold Fhom
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Fhom_neg (δ : C.Vec) (a b : ℤ) : C.Fhom (-δ) a b = - C.Fhom δ a b := by
  unfold Fhom
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem Fhom_zero (a b : ℤ) : C.Fhom 0 a b = 0 := by
  unfold Fhom
  simp

/-- `f_{c̃ + δ}(a, b) = f_{c̃}(a, b) + 3 F_δ(a, b)`. -/
theorem bx_f_add (c δ : C.Vec) (a b : ℤ) :
    C.f (c + δ) a b = C.f c a b + 3 * C.Fhom δ a b := by
  unfold PolyCtx.f PolyCtx.Fhom PolyCtx.coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

/-- The subgroup of shifts preserving the slice `U_s`: `F_δ(a*_t) = 0`, and `q ∣ F_δ(r_q, 1)` on the
`S` side. -/
def Ls (D : NodeData) (s : Bool) : AddSubgroup C.Vec where
  carrier := {δ | (∀ t, C.Fhom δ (D.astar t).1 (D.astar t).2 = 0) ∧
    (s = true → (D.q : ℤ) ∣ C.Fhom δ D.rq 1)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun t => C.Fhom_zero _ _, fun _ => by rw [C.Fhom_zero]; exact dvd_zero _⟩
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨fun t => by simp [C.Fhom_add, ha1 t, hb1 t],
      fun hs => by rw [C.Fhom_add]; exact dvd_add (ha2 hs) (hb2 hs)⟩
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    exact ⟨fun t => by simp [C.Fhom_neg, ha1 t],
      fun hs => by rw [C.Fhom_neg]; exact (dvd_neg).2 (ha2 hs)⟩

theorem mem_Ls {D : NodeData} {s : Bool} {δ : C.Vec} :
    δ ∈ C.Ls D s ↔ (∀ t, C.Fhom δ (D.astar t).1 (D.astar t).2 = 0) ∧
      (s = true → (D.q : ℤ) ∣ C.Fhom δ D.rq 1) := Iff.rfl

open Classical in
/-- The slice `U_s` is a coset of `L_s` in `B̃`. -/
theorem sl_eq_filter (D : NodeData) (hqp : D.q.Prime) (hq3 : ¬ D.q ∣ 3) (s : Bool)
    {cstar : C.Vec} (hcs : cstar ∈ C.sl D s) :
    C.sl D s = C.Bt.filter fun c => c - cstar ∈ C.Ls D s := by
  classical
  have hpq : Prime (D.q : ℤ) := Nat.prime_iff_prime_int.1 hqp
  have hq3' : ¬ (D.q : ℤ) ∣ 3 := by
    intro h; exact hq3 (by exact_mod_cast h)
  ext c
  cases s
  · rw [C.sl_false] at hcs ⊢
    simp only [PolyCtx.sliceO, Finset.mem_filter] at hcs ⊢
    obtain ⟨hcsB, hcs1⟩ := hcs
    constructor
    · rintro ⟨hcB, hc1⟩
      refine ⟨hcB, (C.mem_Ls).2 ⟨fun t => ?_, fun h => absurd h (by simp)⟩⟩
      have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
      rw [add_sub_cancel] at h1
      have h2 := hc1 t
      have h3 := hcs1 t
      omega
    · rintro ⟨hcB, hF⟩
      obtain ⟨hF1, -⟩ := (C.mem_Ls).1 hF
      refine ⟨hcB, fun t => ?_⟩
      have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
      rw [add_sub_cancel] at h1
      have h2 := hF1 t
      have h3 := hcs1 t
      omega
  · rw [C.sl_true] at hcs ⊢
    simp only [PolyCtx.sliceS, Finset.mem_filter] at hcs ⊢
    obtain ⟨hcsB, hcs1, hcs2⟩ := hcs
    constructor
    · rintro ⟨hcB, hc1, hc2⟩
      refine ⟨hcB, (C.mem_Ls).2 ⟨fun t => ?_, fun _ => ?_⟩⟩
      · have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
        rw [add_sub_cancel] at h1
        have h2 := hc1 t
        have h3 := hcs1 t
        omega
      · have h1 := C.bx_f_add cstar (c - cstar) D.rq 1
        rw [add_sub_cancel] at h1
        have h4 : (D.q : ℤ) ∣ 3 * C.Fhom (c - cstar) D.rq 1 := by
          have : 3 * C.Fhom (c - cstar) D.rq 1 = C.f c D.rq 1 - C.f cstar D.rq 1 := by omega
          rw [this]; exact dvd_sub hc2 hcs2
        rcases hpq.dvd_or_dvd h4 with h | h
        · exact absurd h hq3'
        · exact h
    · rintro ⟨hcB, hF⟩
      obtain ⟨hF1, hF2⟩ := (C.mem_Ls).1 hF
      refine ⟨hcB, fun t => ?_, ?_⟩
      · have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
        rw [add_sub_cancel] at h1
        have h2 := hF1 t
        have h3 := hcs1 t
        omega
      · have h1 := C.bx_f_add cstar (c - cstar) D.rq 1
        rw [add_sub_cancel] at h1
        rw [h1]
        exact dvd_add hcs2 (dvd_mul_of_dvd_right (hF2 rfl) 3)

/-- The shift vector `δ(x) ∈ ℤ^{d+1}`: coefficients of `G(X) H_x(X)`. -/
noncomputable def boxδ (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) : C.Vec :=
  fun i => (D.Ghat w₂ * NodeData.Hhat n x).coeff (i : ℕ)

/-- `Λ = 3 P_anc(a₁,b₁)(b₂a₁ − a₂b₁)`: `f_{c̃+δ(x)}(a₁) = f_{c̃}(a₁) + Λ S_n(x)`. -/
def lam (_C : PolyCtx) (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℤ :=
  3 * (∏ t : Fin D.r, ((D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2)) *
    (w₂.2 * w₁.1 - w₂.1 * w₁.2)

theorem Fhom_boxδ (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (hn : C.d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    C.Fhom (C.boxδ D w₂ n x) a b =
      (∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) *
        ∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) :=
  bx_GH_hom D w₂ C.d n hn x a b hb

/-- `f_{c̃ + δ(x)}(a₁, b₁) = f_{c̃}(a₁, b₁) + Λ S_n(x)`. -/
theorem f_boxδ (D : NodeData) (w₁ w₂ : ℤ × ℤ) (n : ℕ) (hn : C.d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (hb : w₁.2 ≠ 0) (c : C.Vec) :
    C.f (c + C.boxδ D w₂ n x) w₁.1 w₁.2 = C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ *
      ∑ k : Fin (n + 1), x k * (w₁.1 ^ (k : ℕ) * (-w₁.2) ^ (n - (k : ℕ))) := by
  rw [C.bx_f_add, C.Fhom_boxδ D w₂ n hn x w₁.1 w₁.2 hb]
  unfold lam
  ring

end PolyCtx

/-! #### `P₀` shift bridges (mirroring `Lemma442`) and the proved derivations of the moment bounds

As in L4.4(2): the geometric content (Proposition 2.4 applied to the shift `δ(w)`, Lemma
4.2(3)(a),(4), the AP-hypothesis checks of Lemma 3.5(4)(a)/(b), 3.6(3)) is one bridge per
claim; Lemma 3.5(4)(a), 3.5(3) continuity and the arithmetic are proved. Every bridge is for `P₀`
(`lap = false`) and for either side `s` (`true` = `U_S`, `false` = `U_O`). -/

theorem exp_neg_llN_sq_small : EvParams fun P =>
    exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧ exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 ∧
      exp (-30 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 28) (b := 27) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 30) (b := 27) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN; unfold Params.llN
  exact ⟨h1, by linarith, by linarith⟩

/-- Pure arithmetic: closeness of `avgW` to `ν` from `|a − n| ≤ e n`, `|n − ν| ≤ e₈ ν`,
`e₈ ≤ e/100`. -/
theorem avg_alg {a n v e e8 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (_he8 : 0 ≤ e8)
    (he8' : e8 ≤ e / 100) (hv : 0 ≤ v) (h1 : |a - n| ≤ e * n) (h2 : |n - v| ≤ e8 * v) :
    |a - v| ≤ 11 / 10 * e * v := by
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  have k1 := mul_le_mul_of_nonneg_right he8' hv
  have k2 : e * n ≤ e * (v + e8 * v) := mul_le_mul_of_nonneg_left (by linarith) he0
  have k3 : e * e8 * v ≤ e * (e / 100) * v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he8' he0) hv
  have k4 : e * e * v ≤ e * (1 / 100) * v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he he0) hv
  have k5 := mul_nonneg he0 hv
  have n0 : 0 ≤ n := by nlinarith [mul_nonneg (show 0 ≤ 1 - e8 by linarith) hv]
  have k6 := mul_nonneg he0 n0
  rw [abs_le]; constructor <;> nlinarith [k1, k2, k3, k4, k5, k6]

/-- Lemma 3.5(4)(a) in the form used here (`APAsympHyp` bundled). -/
theorem abs_avgW_sub_nu_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y u z0 R mAP : ℕ, APAsympHyp P y u z0 R mAP →
      |avgW y u z0 mAP R - nu (z0 : ℝ) y u| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) y u :=
  (lemma_3_5_4a hC).mono fun _P _ h y u z0 R mAP hA =>
    h y u z0 R mAP hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2

/-- `avgW` is within `1.1 e^{−27(ln ln N)²} ν_s(a)` of `ν_s(a)` under the hypotheses of Lemma
3.5(4)(a) with `z₀ ≈ X_s(a)` (Lemma 3.5(4)(a) and the continuity of `ν`, Lemma 3.5(3)). -/
theorem abs_avgW_sub_νs_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ (s : Bool) (z0 R mAP : ℕ),
      APAsympHyp P (C.tn D w s).2 (C.tn D w s).1 z0 R mAP →
      |(z0 : ℝ) - C.Xs D w s| ≤ exp (-29 * P.llN ^ 2) * C.Xs D w s →
      |avgW (C.tn D w s).2 (C.tn D w s).1 z0 mAP R - C.νs D w s| ≤
        11 / 10 * exp (-27 * P.llN ^ 2) * C.νs D w s := by
  refine ((abs_avgW_sub_nu_le hC).and ((abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and
    ((latBoxPrim_card_ν_tn_bounds hC).and exp_neg_llN_sq_small))).mono ?_
  rintro P hP ⟨h4a, hcont, hnu, hs1, hs2, -⟩ C hCP D A hset w hw s z0 R mAP hA hz0
  subst hCP
  obtain ⟨hadm, hX0, hz, -⟩ :=
    (hnu C rfl D A hset).2.2 w (C.A_subset_latBoxPrim hset.2.2.2.2.2 hw) s
  have h1 := h4a _ _ z0 R mAP hA
  have h2 := hcont _ _ hadm _ hX0 (hz.trans (by norm_num)) (z0 : ℝ) hz0
  rw [← C.νs_eq D w s] at h2
  exact avg_alg (exp_pos _).le hs1 (exp_pos _).le hs2 (C.νs_nonneg D w s) h1 h2

/-! ### Real-number lemmas for the pointwise bounds and their assembly -/

theorem bx_up_alg {x ν Qt εP : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2)
    (_hQ0 : 0 ≤ Qt) (hQ : Qt ≤ x / 10) (hε0 : 0 ≤ εP) (hε : εP ≤ x * ν / 40) :
    Qt * ((1 + 11 / 10 * x) * ν) + (1 + 11 / 10 * x) * ν * (1 + εP) + εP ≤ (1 + 2 * x) * ν := by
  have ht : 0 ≤ x * ν := mul_nonneg hx0 hν0
  have hAb : (1 + 11 / 10 * x) * ν ≤ 1.011 * ν := by
    nlinarith [mul_le_mul_of_nonneg_right hx hν0]
  have hAb0 : 0 ≤ (1 + 11 / 10 * x) * ν := by positivity
  have h1 : Qt * ((1 + 11 / 10 * x) * ν) ≤ (x / 10) * (1.011 * ν) :=
    mul_le_mul hQ hAb hAb0 (by positivity)
  have h2 : (1 + 11 / 10 * x) * ν * εP ≤ (1.011 * ν) * (x * ν / 40) :=
    mul_le_mul hAb hε hε0 (by positivity)
  have h3 : (1.011 * ν) * (x * ν / 40) ≤ 1.011 * 2 * (x * ν) / 40 := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 hν2)]
  nlinarith [h1, h2, h3, hε, ht]

theorem bx_lo_alg {x ν s εP : ℝ} (hx0 : 0 ≤ x) (_hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2)
    (hs0 : 0 ≤ s) (hs : s ≤ x / 10) (hε0 : 0 ≤ εP) (hε : εP ≤ x * ν / 40) :
    (1 - 2 * x) * ν ≤ (1 - 11 / 10 * x) * ν * (1 - εP - s) - εP := by
  have ht : 0 ≤ x * ν := mul_nonneg hx0 hν0
  have h1 : ν * s ≤ ν * (x / 10) := mul_le_mul_of_nonneg_left hs hν0
  have h2 : ν * εP ≤ ν * (x * ν / 40) := mul_le_mul_of_nonneg_left hε hν0
  have h3 : ν * (x * ν / 40) ≤ 2 * (x * ν) / 40 := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 hν2)]
  have h5 : (1 - 11 / 10 * x) * (ν * (εP + s)) ≤ ν * (εP + s) := by
    nlinarith [mul_nonneg hx0 (mul_nonneg hν0 (add_nonneg hε0 hs0))]
  nlinarith [h1, h2, h3, h5, ht, hε]

/-- Assembly of the upper bound: `E_U[Φ] ≤ (1+4x)ν` from the box mixture. -/
theorem bx_asm_up {E M ν x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ x * ν / 100) (hel0 : 0 ≤ el) (hel : el ≤ x / 100)
    (hE0 : 0 ≤ E) (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ (1 + 2 * x) * ν + ε) :
    E ≤ (1 + 4 * x) * ν := by
  have h1 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
  have hR : (1 - el) * E ≤ (1 + 2 * x) * ν + 2 * ε := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hel' : el ≤ 1 / 2 := by linarith
  have hR0 : 0 ≤ (1 + 2 * x) * ν + 2 * ε := by positivity
  have hE : E ≤ ((1 + 2 * x) * ν + 2 * ε) * (1 + 2 * el) := by
    have h2 : 0 < 1 - el := by linarith
    have : E ≤ ((1 + 2 * x) * ν + 2 * ε) / (1 - el) := by
      rw [le_div_iff₀ h2]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ h2]
    nlinarith [mul_nonneg hR0 (mul_nonneg hel0 (sub_nonneg.2 hel'))]
  have hxν : 0 ≤ x * ν := mul_nonneg hx0 hν0
  nlinarith [mul_le_mul_of_nonneg_right hel hν0, mul_le_mul_of_nonneg_right hel hxν,
    mul_le_mul_of_nonneg_right hel hε0, mul_le_mul_of_nonneg_right hx hxν,
    mul_le_mul_of_nonneg_left hε hx0, mul_nonneg hx0 hxν]

/-- Assembly of the lower bound. -/
theorem bx_asm_lo {E M ν x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ x * ν / 100) (hel0 : 0 ≤ el) (hel : el ≤ x / 100)
    (hE0 : 0 ≤ E) (hmix : M ≤ exp el * E + ε) (hM : (1 - 2 * x) * ν - ε ≤ M) :
    (1 - 3 * x) * ν ≤ E := by
  have hel' : el ≤ 1 / 2 := by linarith
  have h1 := exp_le_one_add_two hel0 hel'
  have h2 : (1 - 2 * x) * ν - 2 * ε ≤ (1 + 2 * el) * E := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hxν : 0 ≤ x * ν := mul_nonneg hx0 hν0
  by_contra hcon
  push Not at hcon
  have h3 : (1 + 2 * el) * E < (1 + 2 * el) * ((1 - 3 * x) * ν) :=
    mul_lt_mul_of_pos_left hcon (by linarith)
  have h4 : el * ν ≤ x / 100 * ν := mul_le_mul_of_nonneg_right hel hν0
  nlinarith [h2, h3, h4, hε, hxν, mul_nonneg hel0 hxν, mul_nonneg hx0 hxν]

/-! ### Parameters of the box shift and the pointwise bound -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `n = d − r − 1`. -/
def boxN (D : NodeData) : ℕ := C.d - D.r - 1

/-- `W₀ = ⌊e^{−32(ln ln N)²} W / ((d+1) Λ₀ (1 + ‖G‖₁))⌋`. -/
noncomputable def boxW0 (D : NodeData) (w₂ : ℤ × ℤ) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
    (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))⌋₊

/-- `Δ = W₀ (1 + ‖G‖₁) ≥ ‖δ(x)‖_∞`. -/
noncomputable def boxΔ (D : NodeData) (w₂ : ℤ × ℤ) : ℕ := C.boxW0 D w₂ * D.GL1 w₂ C.d

/-- The top of the support `R_n = W₀ ∑ᵢ |a|ⁱ|b|^{n−i}` of `q̃_n` (Proposition 2.4). -/
noncomputable def boxRn (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  C.boxW0 D w₂ * ∑ i ∈ Finset.range (C.boxN D + 1),
    (|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat

/-- The splitting point `R_min = ⌊e^{−32(ln ln N)²} W₀ aⁿ⌋` (`C = max(|a|,|b|)`). -/
noncomputable def boxRmin (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D⌋₊

/-- `λ_s`: the step of the progression `z₀ + λ_s z` (`Λ/q` on the `S` side, `Λ` on the `O` side). -/
def lamS (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) : ℤ :=
  if s then C.lam D w₁ w₂ / D.q else C.lam D w₁ w₂

/-- `m_AP = |λ_s|`. -/
def mAPs (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) : ℕ := (C.lamS D w₁ w₂ s).natAbs

/-- `z₀ = f_{c̃}(a)/q` on the `S` side, `f_{c̃}(a)` on the `O` side. -/
def Z0c (D : NodeData) (w : ℤ × ℤ) (s : Bool) (c : C.Vec) : ℤ :=
  if s then C.f c w.1 w.2 / D.q else C.f c w.1 w.2

/-- `q ∣ f_{c̃}(r_q, 1)` and `a ≡ r_q b (mod q)` give `q ∣ f_{c̃}(a, b)`. -/
theorem f_dvd_of_lat {c : C.Vec} {a b rq q : ℤ} (hf : q ∣ C.f c rq 1) (hlat : q ∣ a - rq * b) :
    q ∣ C.f c a b := by
  have h1 : C.f c a b = b ^ C.d * C.f c rq 1 +
      ∑ i : Fin (C.d + 1), C.coeff c i * b ^ (C.d - (i : ℕ)) *
          (a ^ (i : ℕ) - (rq * b) ^ (i : ℕ)) := by
    unfold PolyCtx.f
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ C.d := Nat.lt_succ_iff.1 i.2
    have : b ^ C.d = b ^ (i : ℕ) * b ^ (C.d - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this]
    simp only [one_pow, mul_pow]
    ring
  rw [h1]
  refine dvd_add (dvd_mul_of_dvd_right hf _) (Finset.dvd_sum fun i _ => ?_)
  exact dvd_mul_of_dvd_right (dvd_trans hlat (sub_dvd_pow_sub_pow _ _ _)) _

theorem gs_shift_eq (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (S : ℤ)
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) :
    C.gs D w₁ s (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S) : ℝ) := by
  cases s
  · simp [PolyCtx.gs, PolyCtx.gV, PolyCtx.tn, PolyCtx.Z0c, PolyCtx.lamS]
  · obtain ⟨u, hu⟩ := hqf rfl
    obtain ⟨v, hv⟩ := hql
    simp only [PolyCtx.gs, PolyCtx.gU, PolyCtx.tn, PolyCtx.Z0c, PolyCtx.lamS, ite_true]
    rw [hu, hv]
    have e1 : ((D.q : ℤ) * u + (D.q : ℤ) * v * S) / D.q = u + v * S := by
      rw [show (D.q : ℤ) * u + (D.q : ℤ) * v * S = (D.q : ℤ) * (u + v * S) by ring]
      exact Int.mul_ediv_cancel_left _ hq0
    have e2 : (D.q : ℤ) * u / D.q = u := Int.mul_ediv_cancel_left _ hq0
    have e3 : (D.q : ℤ) * v / D.q = v := Int.mul_ediv_cancel_left _ hq0
    rw [e1, e2, e3]

/-- **Pointwise bound for the box average, abstract form.** `Fz(z) = w̃_{y,u}(Z + λ z)`,
`m_AP = |λ|`; `ν` is the main term, and the window averages `avgW(R)` are within `1.1xν` of `ν` for
`R ∈ [R_min, R_n]` unless `q ∣ Z` and `q ∣ m_AP` (then all values vanish). -/
theorem bx_pt_abs (y u n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Fz : ℤ → ℝ)
    {x ν Cb : ℝ} (hFz : ∀ z, Fz z = (wt y u (Z + lS * z) : ℝ))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hν0 : 0 ≤ ν) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, wt y u (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn,
      |avgW y u Z.toNat mA R - ν| ≤ 11 / 10 * x * ν)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ x / 10)
    (_hs : (Rmin : ℝ) / (W₀ * Cb ^ n) ≤ x / 10)
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ x * ν / 40) :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ (1 + 2 * x) * ν ∧
      (¬ q ∣ Z → (1 - 2 * x) * ν ≤
        (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
          ((2 * (W₀ : ℝ) + 1) ^ (n + 1))) := by
  classical
  have hCb0 : 0 ≤ Cb := by rw [hCb]; exact_mod_cast le_trans (abs_nonneg _) (le_max_left _ _)
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = (wt y u ((Z.toNat : ℤ) + (mA : ℤ) * t) : ℝ) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R = avgW y u Z.toNat mA R := by
    intro R
    have hsum : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, Fz z = ∑ t ∈ Finset.Icc (-(R : ℤ)) R, G t := by
      by_cases h : 0 ≤ lS
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFz, hG, hmA, abs_of_nonneg h, hZnat]
      · push Not at h
        rw [← bx_sum_neg R G]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e : Z + lS * z = Z + -lS * -z := by ring
        rw [hFz, hG, hmA, abs_of_neg h, hZnat, e]
    unfold winAvg avgW
    rw [hsum]
    simp only [hG]
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · -- all values vanish
    have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]; simp
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]; simp
    have hs0 : (∑ v ∈ boxZ n W₀,
        Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero' _
    rw [hs0, zero_div]
    exact ⟨by positivity, fun hnq => absurd hbad.1 hnq⟩
  · have hav' := hav hbad
    have hRb : IntegerFactorization.boxRn n a b W₀ = Rn := hRn.symm
    have hAb0' : 0 ≤ (1 - 11 / 10 * x) * ν := mul_nonneg (by linarith) hν0
    have hbw := box_window n a b W₀ hn1 ha hb hab hW Rmin (hRb ▸ hRmin) Fz hFz01
      ((1 - 11 / 10 * x) * ν) ((1 + 11 / 10 * x) * ν) hAb0' (fun R h1 h2 => by
        have h := abs_le.1 (hav' R (Finset.mem_Icc.2 ⟨h1, hRb ▸ h2⟩))
        rw [hwin]
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩)
    have hν2 : ν ≤ 2 := by
      have hRm : Rmin ∈ Finset.Icc Rmin Rn := Finset.mem_Icc.2 ⟨le_rfl, hRmin⟩
      have h1 := (abs_le.1 (hav' Rmin hRm)).1
      have h2 : avgW y u Z.toNat mA Rmin ≤ 1 := by
        rw [← hwin Rmin]; exact winAvg_le_one (fun z => (hFz01 z).2) Rmin
      linarith only [h1, h2, mul_le_mul_of_nonneg_right hx hν0]
    have hεP0 : 0 ≤ 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by positivity
    have hQ0 : 0 ≤ 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by positivity
    have hη : boxEta n a b W₀ = 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by
      unfold boxEta; rw [hCb]
    have hρ : boxRho n a b W₀ Rmin = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by
      unfold boxRho; rw [hCb]; ring
    have hE : (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) = boxEf n W₀ (fun w => Fz (boxS n a b w)) := rfl
    rw [hE]
    refine ⟨?_, fun _ => ?_⟩
    · calc _ ≤ _ := hbw.1
        _ = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) * ((1 + 11 / 10 * x) * ν) +
            (1 + 11 / 10 * x) * ν * (1 + 9 * (n : ℝ) * (n + 1) * Cb / W₀) +
            9 * (n : ℝ) * (n + 1) * Cb / W₀ := by rw [hη, hρ]; ring
        _ ≤ _ := bx_up_alg hx0 hx hν0 hν2 hQ0 hQ hεP0 hεP
    · calc _ ≤ _ := bx_lo_alg hx0 hx hν0 hν2 hQ0 hQ hεP0 hεP
        _ = _ := by rw [hη, hρ]
        _ ≤ _ := hbw.2

/-- **Pointwise bound for the box average** (the `P₀` computation of PDF p. 36 at one
`c̃`): the box average of `g_s(f_{c̃+δ(x)}(a₁))` is at most `(1+2x)ν`, and at least `(1−2x)ν` unless
`q ∣ z₀`; `x = e^{−27(ln ln N)²}`. -/
theorem bx_pt (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec)
    {n W₀ Rmin Rn : ℕ} {x ν Cb : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂)
    (hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν = C.νs D w₁ s) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        |avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R - ν| ≤
          11 / 10 * x * ν)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ x / 10)
    (hs : (Rmin : ℝ) / (W₀ * Cb ^ n) ≤ x / 10)
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ x * ν / 40) :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
        (1 + 2 * x) * ν ∧
      (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c) →
        (1 - 2 * x) * ν ≤
          C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c) := by
  classical
  have hν0 : 0 ≤ ν := by rw [hν]; exact C.νs_nonneg D w₁ s
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have hFz01 : ∀ z : ℤ, (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1
      (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * z)
    rwa [C.gs_shift_eq D w₁ w₂ s c z hq0 hqf hql] at this
  have key := bx_pt_abs (C.tn D w₁ s).2 (C.tn D w₁ s).1 n W₀ Rmin Rn w₁.1 w₁.2
    (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s) (C.mAPs D w₁ w₂ s) (D.q : ℤ)
    (fun z => (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ))
    (fun z => rfl) hFz01 hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hν0 hx0 hx hzero hav hQ hs hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀,
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ)))) : ℝ)) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact C.gs_shift_eq D w₁ w₂ s c _ hq0 hqf hql
  rw [hbox]
  exact key

end PolyCtx

/-! ### Numerics, legitimacy of the box shift, the arithmetic bridges -/

theorem box_shift_numeric : EvParams fun P =>
    LargeN P.N ∧ exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧
    100 * exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) ∧
    1000 * L13 P.N (-5) ≤ exp (-27 * P.llN ^ 2) ∧
    100 * L13 P.N (-5) ≤ exp (-27 * P.llN ^ 2) * L13 P.N (-0.97) ∧
    40 * L23 P.N (-7) ≤ exp (-27 * P.llN ^ 2) * L13 P.N (-0.97) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 32) (b := 27) (by norm_num),
    eventually_exp_loglog_sq_le_L13 27 (δ := 1) (by norm_num),
    eventually_const_le_L13 1000 (δ := 1) (by norm_num),
    eventually_const_mul_L13_le 100 (a := -5) (b := -1.97) (by norm_num),
    eventually_const_le_L13 40 (δ := 1) (by norm_num)]
    with N hL h27 h32 hsq h1000 hc h40 P hPN _
  subst hPN
  unfold Params.llN
  have hΛ0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hsq' : 27 * log (log (P.N : ℝ)) ^ 2 ≤ Lambda13 (P.N : ℝ) := by
    unfold L13 at hsq
    have := exp_le_exp.1 hsq
    linarith
  have e1 : exp (-Lambda13 (P.N : ℝ)) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) :=
    exp_le_exp.2 (by linarith)
  have h1000' : 1000 ≤ exp (Lambda13 (P.N : ℝ)) := by simpa [L13] using h1000
  have h40' : 40 ≤ exp (Lambda13 (P.N : ℝ)) := by simpa [L13] using h40
  have hL23 : 0 < L23 (P.N : ℝ) (-7) := exp_pos _
  obtain ⟨-, e2⟩ := hL.scales
  have hΛ : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; nlinarith [hL.U, hL.lam]
  refine ⟨hL, h27, h32, ?_, ?_, ?_⟩
  · calc 1000 * L13 (P.N : ℝ) (-5) ≤ exp (Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-5) :=
          mul_le_mul_of_nonneg_right h1000' (exp_pos _).le
      _ = exp (-4 * Lambda13 (P.N : ℝ)) := by
          unfold L13; rw [← exp_add]; congr 1; ring
      _ ≤ exp (-Lambda13 (P.N : ℝ)) := exp_le_exp.2 (by linarith)
      _ ≤ _ := e1
  · calc 100 * L13 (P.N : ℝ) (-5) ≤ L13 (P.N : ℝ) (-1.97) := hc
      _ = exp (-Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-0.97) := by
          unfold L13; rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (exp_pos _).le
  · calc 40 * L23 (P.N : ℝ) (-7) ≤ exp (Lambda13 (P.N : ℝ)) * L23 (P.N : ℝ) (-7) :=
          mul_le_mul_of_nonneg_right h40' hL23.le
      _ = exp (Lambda13 (P.N : ℝ) + -7 * Lambda23 (P.N : ℝ)) := by
          unfold L23; rw [← exp_add]
      _ ≤ exp (-Lambda13 (P.N : ℝ) + -0.97 * Lambda13 (P.N : ℝ)) :=
          exp_le_exp.2 (by linarith)
      _ = exp (-Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-0.97) := by
          unfold L13; rw [exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (exp_pos _).le

namespace PolyCtx

variable (C : PolyCtx)

theorem box_n (hP : C.P.Spec) (hL : LargeN C.P.N) (D : NodeData) (hr : D.r ≤ (C.P.J + 1) / 2) :
    C.d = D.r + 1 + C.boxN D ∧ 1 ≤ C.boxN D := by
  obtain ⟨h1, -⟩ := Params.dJ hP hL
  have h1' : C.P.J + 4 < C.d := h1
  unfold PolyCtx.boxN
  omega

/-- The numerical properties of `Δ = W₀(1 + ‖G‖₁)`: `1 ≤ Δ`, `8Δ ≤ W`,
`ε_lip ≤ e^{−32(ln ln N)²}`. -/
theorem box_Delta (hP : C.P.Spec) (hL : LargeN C.P.N) (hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8)
    (D : NodeData) (w₂ : ℤ × ℤ) (hW0 : 1 ≤ C.boxW0 D w₂) :
    1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ C.P.W ∧
      ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W ≤ exp (-32 * C.P.llN ^ 2) := by
  have hG : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
  have hΛ0 : 1 ≤ C.P.Λ0 := by
    obtain ⟨h1a, h1b⟩ := abs_le.1 hP.Λ13h_near
    have h2 := hL.lam
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    intro h
    have := Nat.ceil_eq_zero.1 h
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    linarith
  have hWpos : (0 : ℝ) < C.P.W := by
    have := Params.W_ge hP hL
    exact lt_of_lt_of_le (exp_pos _) this
  have hden : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0
    have : (1 : ℝ) ≤ D.GL1 w₂ C.d := by exact_mod_cast hG
    positivity
  have hfl : (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤
      exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.boxW0 D w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) :=
      Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hden] at h1
  have hd1 : (1 : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
    have : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0
    have : (0 : ℝ) ≤ C.P.d := by positivity
    nlinarith
  have hΔ : ((C.boxΔ D w₂ : ℕ) : ℝ) = (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) := by
    unfold PolyCtx.boxΔ; push_cast; ring
  have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    rw [hΔ]; linarith [hfl]
  refine ⟨?_, ?_, ?_⟩
  · unfold PolyCtx.boxΔ; exact Nat.mul_pos hW0 hG
  · have h1 : (C.boxΔ D w₂ : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ := by
      have h0 : (0 : ℝ) ≤ C.boxΔ D w₂ := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hd1 h0]
    have h2 : (8 : ℝ) * C.boxΔ D w₂ ≤ C.P.W := by
      have : exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) ≤ 1 / 8 * C.P.W :=
        mul_le_mul_of_nonneg_right hsmall hWpos.le
      linarith
    exact_mod_cast h2
  · rw [div_le_iff₀ hWpos]; exact hlip

/-- A node-slice element is divisible as in the paper: `q ∣ f_{c̃}(a)` on the `S` side. -/
theorem sl_dvd (D : NodeData) {c : C.Vec} (hc : c ∈ C.sl D true) {w : ℤ × ℤ}
    (hw : w ∈ C.P.latBoxPrim D.q D.rq) : (D.q : ℤ) ∣ C.f c w.1 w.2 := by
  classical
  rw [C.sl_true] at hc
  simp only [PolyCtx.sliceS, Finset.mem_filter] at hc
  have hlat : Params.InLam D.q D.rq w := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2
  exact C.f_dvd_of_lat hc.2.2 hlat

/-- Legitimacy of the box shift: membership in `L_s`, the `ℓ^∞` bound and invariance of `f(a₂)`. -/
theorem box_legit (D : NodeData) (w₂ : ℤ × ℤ) (s : Bool) (n W₀ : ℕ) (hn : C.d = D.r + 1 + n)
    (hanc : ∀ t, (D.astar t).2 ≠ 0) (hb2 : w₂.2 ≠ 0)
    (hlat : s = true → (D.q : ℤ) ∣ w₂.1 - (D.rq : ℤ) * w₂.2) (x : Fin (n + 1) → ℤ)
    (hx : x ∈ boxZ n W₀) :
    C.boxδ D w₂ n x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ n x) ≤ W₀ * D.GL1 w₂ C.d ∧
      ∀ c, C.f (c + C.boxδ D w₂ n x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2 := by
  refine ⟨(C.mem_Ls).2 ⟨fun t => ?_, fun hs => ?_⟩, ?_, fun c => ?_⟩
  · rw [C.Fhom_boxδ D w₂ n hn x _ _ (hanc t)]
    have : (∏ t' : Fin D.r, ((D.astar t').2 * (D.astar t).1 - (D.astar t').1 * (D.astar t).2)) =
        0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
    rw [this]; simp
  · rw [C.Fhom_boxδ D w₂ n hn x D.rq 1 one_ne_zero]
    have h := hlat hs
    have : w₂.2 * (D.rq : ℤ) - w₂.1 * 1 = -(w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [this]; exact (dvd_neg).2 h
  · unfold PolyCtx.linf
    refine Finset.sup_le fun i _ => ?_
    have hxk : ∀ k, |x k| ≤ (W₀ : ℤ) := by
      intro k
      have := Fintype.mem_piFinset.1 hx k
      rw [Finset.mem_Icc] at this
      exact abs_le.2 this
    have h := bx_GH_abs_le D w₂ n W₀ C.d x hxk (i : ℕ) (Nat.lt_succ_iff.1 i.2)
    have h2 : (((C.boxδ D w₂ n x i).natAbs : ℕ) : ℤ) ≤ ((W₀ * D.GL1 w₂ C.d : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact h
    exact_mod_cast h2
  · rw [C.bx_f_add, C.Fhom_boxδ D w₂ n hn x _ _ hb2]
    have : (w₂.2 * w₂.1 - w₂.1 * w₂.2) = 0 := by ring
    rw [this]; simp

/-! #### The arithmetic bridges (Lemma 2.8, Lemma 3.5(4)(a), Lemma 3.6(4)) -/

end PolyCtx

/-! #### `ℓ¹` mass of products of linear forms (for `‖G‖₁`) -/

/-- `∑_{k < N} |coeff_k P|`. -/
noncomputable def l1Z (N : ℕ) (P : Polynomial ℤ) : ℤ := ∑ k ∈ Finset.range N, |P.coeff k|

theorem l1Z_lin_mul (b a : ℤ) (P : Polynomial ℤ) (n : ℕ) (hP : P.natDegree ≤ n) :
    l1Z (n + 2) ((Polynomial.C b * Polynomial.X - Polynomial.C a) * P) ≤
      (|b| + |a|) * l1Z (n + 1) P := by
  have hco : ∀ k, ((Polynomial.C b * Polynomial.X - Polynomial.C a) * P).coeff k =
      b * (Polynomial.X * P).coeff k - a * P.coeff k := by
    intro k
    have : (Polynomial.C b * Polynomial.X - Polynomial.C a) * P =
        Polynomial.C b * (Polynomial.X * P) - Polynomial.C a * P := by ring
    rw [this, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hP' : P.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hXP : ∑ k ∈ Finset.range (n + 2), |(Polynomial.X * P).coeff k| =
      ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, abs_zero, add_zero]
  have hP2 : ∑ k ∈ Finset.range (n + 2), |P.coeff k| =
      ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_range_succ, hP', abs_zero, add_zero]
  unfold l1Z
  have h1 : ∑ k ∈ Finset.range (n + 2),
        |((Polynomial.C b * Polynomial.X - Polynomial.C a) * P).coeff k| ≤
      ∑ k ∈ Finset.range (n + 2),
        (|b| * |(Polynomial.X * P).coeff k| + |a| * |P.coeff k|) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hco k, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
  have h2 : ∑ k ∈ Finset.range (n + 2),
        (|b| * |(Polynomial.X * P).coeff k| + |a| * |P.coeff k|) =
      (|b| + |a|) * ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hXP, hP2]; ring
  exact h1.trans h2.le

theorem l1Z_prod_lin {ι : Type*} [DecidableEq ι] (s : Finset ι) (b a : ι → ℤ) :
    (∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X - Polynomial.C (a i))).natDegree ≤ s.card ∧
    l1Z (s.card + 1) (∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X - Polynomial.C (a i))) ≤
      ∏ i ∈ s, (|b i| + |a i|) := by
  induction s using Finset.induction_on with
  | empty => simp [l1Z]
  | insert j s hj ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    refine ⟨?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      have : (Polynomial.C (b j) * Polynomial.X - Polynomial.C (a j)).natDegree ≤ 1 := by
        rw [sub_eq_add_neg, ← map_neg]; exact Polynomial.natDegree_linear_le
      omega
    · refine (l1Z_lin_mul (b j) (a j) _ s.card ih1).trans ?_
      exact mul_le_mul_of_nonneg_left ih2 (by positivity)

/-- `1 + ‖G‖₁ ≤ 1 + ∏_t(|b*_t| + |a*_t|)·(|b₂| + |a₂|)`. -/
theorem NodeData.GL1_le (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) (hd : D.r + 1 ≤ d) :
    ((D.GL1 w₂ d : ℕ) : ℤ) ≤
      1 + (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) := by
  classical
  obtain ⟨h1, h2⟩ := l1Z_prod_lin (Finset.univ : Finset (Fin D.r))
    (fun t => (D.astar t).2) (fun t => (D.astar t).1)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  have h3 := l1Z_lin_mul w₂.2 w₂.1 _ D.r h1
  have hG : D.Ghat w₂ = (Polynomial.C w₂.2 * Polynomial.X - Polynomial.C w₂.1) *
      ∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1) := by
    unfold NodeData.Ghat; ring
  have hz : ∀ k ∈ Finset.range (d + 1), k ∉ Finset.range (D.r + 2) →
      |(D.Ghat w₂).coeff k| = 0 := by
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := D.Ghat_natDegree w₂; omega),
      abs_zero]
  have hsum : ∑ k ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff k).natAbs : ℤ) =
      l1Z (D.r + 2) (D.Ghat w₂) := by
    calc ∑ k ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff k).natAbs : ℤ)
        = ∑ k ∈ Finset.range (d + 1), |(D.Ghat w₂).coeff k| :=
          Finset.sum_congr rfl fun k _ => (Int.abs_eq_natAbs _).symm
      _ = l1Z (D.r + 2) (D.Ghat w₂) :=
          (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) hz).symm
  have hGLeq : ((D.GL1 w₂ d : ℕ) : ℤ) = 1 + l1Z (D.r + 2) (D.Ghat w₂) := by
    unfold NodeData.GL1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, hsum]
  rw [hGLeq, hG]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ |w₂.2| + |w₂.1|)
  have h5 : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) =
      (|w₂.2| + |w₂.1|) * ∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|) := mul_comm _ _
  rw [h5]
  linarith

theorem exp_four_ge : (33 : ℝ) ≤ exp 4 := by
  have h1 := Real.exp_one_gt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [h4]; norm_num at h5 ⊢; linarith

theorem exp_three_ge : (8 : ℝ) ≤ exp 3 := by
  have h1 := Real.exp_one_gt_d9
  have h4 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [h4]; norm_num at h5 ⊢; linarith

theorem mul_le_exp_aux {A t : ℝ} (hA : 0 ≤ A) (ht : 2 * A ≤ t) : A * t ≤ Real.exp t := by
  have h0 : 0 ≤ t := by linarith
  have := Real.quadratic_le_exp_of_nonneg h0
  nlinarith [mul_nonneg h0 (sub_nonneg.2 ht)]

/-- **Arithmetic of the box (PDF p. 36)**: `W₀ = ⌊e^{−32(ln ln N)²} W/((d+1)Λ₀ (1+‖G‖₁))⌋`
with `‖G‖₁ ≤ ∏_t(2a*_t)·(2E_q) ≤ L_N(2/3, 0.75)` (Lemma 2.8(3), `ev_prod_bound`) and
`W ≥ e^{7.995Λ_{2/3}}` (Lemma 2.8(2)) give `W₀ ≥ L_N(2/3, 7.1)`, hence the three inequalities; and
`R_min ≤ R_n` since `R_n ≥ W₀ Cⁿ` (the term `i = n` or `i = 0` of the sum). -/
theorem boxW0_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      exp (32 * P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) ∧
      4 * (C.boxN D : ℤ) * max |w₁.1| |w₁.2| ≤ (C.boxW0 D w₂ : ℤ) ∧
      9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) /
        C.boxW0 D w₂ ≤ L23 P.N (-7) ∧
      C.boxRmin D w₁ w₂ ≤ C.boxRn D w₁ w₂ ∧
      exp (33 * P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) ∧
      exp (-33 * P.llN ^ 2) * (P.W : ℝ) /
        (((P.d : ℝ) + 1) * P.Λ0 * (D.GL1 w₂ P.d : ℝ)) ≤ (C.boxW0 D w₂ : ℝ) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset w₁ hw₁ w₂ hw₂
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  have hW := Params.W_ge hP hL
  obtain ⟨-, hE2', hE3'⟩ := Params.E_log hP hL hBq1 hqQ
  have hΛh := abs_le.1 hP.Λ13h_near
  have hU := hL.U
  have hl := hL.lam
  have hll : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hL.lamloglog
  have hll0 : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hw₁B := hBqA w₁ hw₁
  have hw₂B := hBqA w₂ hw₂
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hw₁B
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw₂B
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  -- sizes of `Lambda`'s
  set Lb := Lambda23 (C.P.N : ℝ) with hLbdef
  set Lm := Lambda13 (C.P.N : ℝ) with hLmdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hLmLb : 10 ^ 6 * Lm ≤ Lb := by
    rw [e2]
    nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ Lm)]
  have hULb : U ≤ Lb := by
    rw [e2]
    nlinarith only [mul_nonneg (sub_nonneg.2 (by linarith only [hl] : (1 : ℝ) ≤ Lm))
      (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hLb0 : 0 ≤ Lb := by linarith only [hm]
  have hll32 : 32 * C.P.llN ^ 2 ≤ 0.001 * Lb := by
    have : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll0]
    nlinarith only [this, hll, hLmLb, sq_nonneg C.P.llN, hll0]
  -- `‖G‖₁`
  have hbox := (C.ev_anc_facts hP hL hNH').2.2
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hGL := D.GL1_le w₂ C.d (by omega)
  have hprodZ : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) ≤
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
    refine mul_le_mul (Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)) ?_
      (by positivity) (Finset.prod_nonneg fun t _ => by obtain ⟨b1, b2, b3, b4⟩ := hbox t; omega)
    rw [abs_of_nonneg (show 0 ≤ w₂.2 by omega), abs_of_nonneg (show 0 ≤ w₂.1 by omega)]
    omega
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 1) (by norm_num) (fun _ => w₂)
    (fun _ => ⟨by show 1 ≤ w₂.1; omega, c2⟩)
  have hheq : (∏ s : Fin (D.r + 1), 2 * (Fin.append D.astar (fun _ : Fin 1 => w₂) s).1 : ℤ) =
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [hheq] at hprodev
  have hGLint : ((D.GL1 w₂ C.d : ℕ) : ℤ) ≤
      1 + (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by linarith only [hGL, hprodZ]
  have hGLr : (D.GL1 w₂ C.d : ℝ) ≤ 1 + L23 C.P.N 0.75 := by
    have h1 : (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) ≤
        1 + ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) : ℤ)) : ℝ) := by
      exact_mod_cast hGLint
    have h2 : (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) = ((D.GL1 w₂ C.d : ℕ) : ℝ) := by simp
    linarith only [h1, h2, hprodev]
  have hexp1 : (1 : ℝ) ≤ exp (0.75 * Lb) := one_le_exp (by linarith only [hLb0])
  have hG2 : (D.GL1 w₂ C.d : ℝ) ≤ 2 * exp (0.75 * Lb) := by
    have : L23 C.P.N 0.75 = exp (0.75 * Lb) := rfl
    linarith only [this, hGLr, hexp1]
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  -- `Λ₀`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    exact_mod_cast this
  have hΛ0le : (C.P.Λ0 : ℝ) ≤ 33 * Lm := by
    have h0q : (0 : ℚ) ≤ 32 * C.P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hl]
      have h4 : (0 : ℚ) ≤ C.P.Λ13h := by exact_mod_cast h3
      linarith only [h4]
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (C.P.Λ0 : ℝ) ≤ 32 * ((C.P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith only [h6, hΛh.2, hl]
  have hden0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos (mul_pos (by positivity) (by linarith only [hΛ0one])) (by linarith only [hG1])
  have h66 : 66 * Lb ≤ exp (0.01 * Lb) := by
    have := mul_le_exp_aux (A := 6600) (t := 0.01 * Lb) (by norm_num) (by linarith only [hm])
    linarith only [this]
  have hdenle : ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) ≤ exp (0.761 * Lb) := by
    have h1 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 33 * Lb := by
      have e : ((C.P.d : ℝ) + 1) ≤ U := by linarith only [hd2, hU]
      calc ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ U * (33 * Lm) :=
            mul_le_mul e hΛ0le (by positivity) (by linarith only [hU])
        _ = 33 * Lb := by rw [e2]; ring
    calc ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)
        ≤ (33 * Lb) * (2 * exp (0.75 * Lb)) := mul_le_mul h1 hG2 (by linarith only [hG1])
          (by linarith only [hLb0])
      _ = (66 * Lb) * exp (0.75 * Lb) := by ring
      _ ≤ exp (0.01 * Lb) * exp (0.75 * Lb) := mul_le_mul_of_nonneg_right h66 (exp_pos _).le
      _ = exp (0.76 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (0.761 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
  have hnumge : exp (7.994 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have hs : exp (-0.001 * Lb) ≤ exp (-32 * C.P.llN ^ 2) := exp_le_exp.2 (by linarith only [hll32])
    calc exp (7.994 * Lb) = exp (-0.001 * Lb) * exp (7.995 * Lb) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hs hW (exp_pos _).le (exp_pos _).le
  have hx : exp (7.233 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := by
    rw [le_div_iff₀ hden0]
    calc exp (7.233 * Lb) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))
        ≤ exp (7.233 * Lb) * exp (0.761 * Lb) := mul_le_mul_of_nonneg_left hdenle (exp_pos _).le
      _ = exp (7.994 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := hnumge
  have hW0 : exp (7.2 * Lb) ≤ (C.boxW0 D w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    have h2 : exp (7.2 * Lb) + 1 ≤ exp (7.233 * Lb) := by
      have e1 : exp (7.233 * Lb) = exp (7.2 * Lb) * exp (0.033 * Lb) := by
        rw [← exp_add]; congr 1; ring
      have e2' : 2 ≤ exp (0.033 * Lb) := by
        have := add_one_le_exp (0.033 * Lb); linarith only [this, hm]
      have e3 : 1 ≤ exp (7.2 * Lb) := one_le_exp (by linarith only [hLb0])
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2' (exp_pos (7.2 * Lb)).le
      linarith only [this, e3]
    unfold PolyCtx.boxW0
    linarith only [hfl, h2, hx]
  have hW0pos : (0 : ℝ) < (C.boxW0 D w₂ : ℝ) := lt_of_lt_of_le (exp_pos _) hW0
  -- sizes of `n` and `max(|a|,|b|)`
  have hEle : (C.P.Efun D.q : ℝ) ≤ exp (0.17 * Lb) := by
    have hq0 : (0 : ℝ) < D.q := by exact_mod_cast (by omega : 0 < D.q)
    have hlq : log (D.q : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
    have hE0 : (0 : ℝ) < C.P.Efun D.q := by exact_mod_cast hEq1
    calc (C.P.Efun D.q : ℝ) = exp (log (C.P.Efun D.q : ℝ)) := (exp_log hE0).symm
      _ ≤ exp (0.17 * Lb) := exp_le_exp.2 (by linarith only [hE2', hlq, hq2, hLmLb, hm])
  have hmmE : max |w₁.1| |w₁.2| ≤ (C.P.Efun D.q : ℤ) :=
    max_le (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
  have hmmR : ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ≤ exp (0.17 * Lb) :=
    le_trans (by exact_mod_cast hmmE) hEle
  have hm0 : (0 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by
    exact_mod_cast (le_max_of_le_left (abs_nonneg w₁.1) : (0 : ℤ) ≤ max |w₁.1| |w₁.2|)
  have hnle : C.boxN D ≤ C.d := by omega
  have hnR : (C.boxN D : ℝ) ≤ Lb := by
    have h1 : (C.boxN D : ℝ) ≤ (C.P.d : ℝ) := by exact_mod_cast hnle
    linarith only [h1, hd2, hULb, hm]
  have hn0 : (0 : ℝ) ≤ (C.boxN D : ℝ) := Nat.cast_nonneg _
  have hexp1' : exp (0.001 * Lb) ≤ exp (7.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
  -- the four claims
  have k1 : exp (32 * C.P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) :=
    le_trans (exp_le_exp.2 (by linarith only [hll32])) (hexp1'.trans hW0)
  have k2 : (4 : ℝ) * (C.boxN D : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ≤ C.boxW0 D w₂ := by
    have h4 : 4 * Lb ≤ exp (0.01 * Lb) := by
      have := mul_le_exp_aux (A := 400) (t := 0.01 * Lb) (by norm_num) (by linarith only [hm])
      linarith only [this]
    have hnm := mul_le_mul hnR hmmR hm0 hLb0
    calc (4 : ℝ) * (C.boxN D : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ)
        ≤ 4 * Lb * exp (0.17 * Lb) := by linarith only [hnm]
      _ ≤ exp (0.01 * Lb) * exp (0.17 * Lb) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
      _ = exp (0.18 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (7.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
      _ ≤ _ := hW0
  have k3 : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) /
      C.boxW0 D w₂ ≤ L23 C.P.N (-7) := by
    rw [div_le_iff₀ hW0pos]
    have h5 : 5 * Lb ≤ exp (0.005 * Lb) := by
      have := mul_le_exp_aux (A := 1000) (t := 0.005 * Lb) (by norm_num) (by linarith only [hm])
      linarith only [this]
    have hLsq : 18 * Lb ^ 2 ≤ exp (0.01 * Lb) :=
      calc 18 * Lb ^ 2 ≤ (5 * Lb) * (5 * Lb) := by nlinarith only [sq_nonneg Lb]
        _ ≤ exp (0.005 * Lb) * exp (0.005 * Lb) :=
          mul_le_mul h5 h5 (by linarith only [hLb0]) (exp_pos _).le
        _ = exp (0.01 * Lb) := by rw [← exp_add]; congr 1; ring
    have hnn : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) ≤ 18 * Lb ^ 2 := by
      have h1 := mul_le_mul hnR hnR hn0 hLb0
      have h2 : Lb ≤ Lb ^ 2 := by nlinarith only [hm, hLb0, mul_nonneg hLb0 (sub_nonneg.2 hm)]
      nlinarith only [h1, hnR, h2]
    have hL7 : exp (0.2 * Lb) ≤ L23 C.P.N (-7) * (C.boxW0 D w₂ : ℝ) :=
      calc exp (0.2 * Lb) = exp (-7 * Lb) * exp (7.2 * Lb) := by
            rw [← exp_add]; congr 1; ring
        _ ≤ L23 C.P.N (-7) * (C.boxW0 D w₂ : ℝ) :=
            mul_le_mul_of_nonneg_left hW0 (exp_pos _).le
    calc 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ)
        ≤ 18 * Lb ^ 2 * exp (0.17 * Lb) :=
          mul_le_mul hnn hmmR hm0 (by positivity)
      _ ≤ exp (0.01 * Lb) * exp (0.17 * Lb) := mul_le_mul_of_nonneg_right hLsq (exp_pos _).le
      _ = exp (0.18 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (0.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
      _ ≤ _ := hL7
  have k4 : C.boxRmin D w₁ w₂ ≤ C.boxRn D w₁ w₂ := by
    have key : ∃ i ∈ Finset.range (C.boxN D + 1),
        (max |w₁.1| |w₁.2|) ^ C.boxN D = |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) := by
      rcases le_total |w₁.2| |w₁.1| with h | h
      · refine ⟨C.boxN D, Finset.mem_range.2 (by omega), ?_⟩
        rw [max_eq_left h]; simp
      · refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
        rw [max_eq_right h]; simp
    obtain ⟨i, hi, hieq⟩ := key
    have hT : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℤ) =
        (max |w₁.1| |w₁.2|) ^ C.boxN D := by
      rw [Int.toNat_of_nonneg (show 0 ≤ |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) by positivity),
        hieq]
    have hTR : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) =
        ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hT
      simp only [Int.cast_natCast, Int.cast_pow] at this
      exact this
    have hexp0 : exp (-32 * C.P.llN ^ 2) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith only [sq_nonneg C.P.llN])
    unfold PolyCtx.boxRmin PolyCtx.boxRn
    refine (Nat.floor_le_of_le ?_).trans (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun i => (|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat)
        (fun _ _ => Nat.zero_le _) hi))
    simp only [Nat.cast_mul]
    rw [hTR]
    calc exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
          ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D
        ≤ 1 * (C.boxW0 D w₂ : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
          have : 0 ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := pow_nonneg hm0 _
          nlinarith only [mul_nonneg (sub_nonneg.2 hexp0) (mul_nonneg hW0pos.le this)]
      _ = _ := by ring
  have k5 : exp (33 * C.P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) :=
    (exp_le_exp.2 (by linarith only [hll32, hLb0])).trans hW0
  have k6 : exp (-33 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤ (C.boxW0 D w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    have h2x : 2 ≤ exp (7.233 * Lb) := by
      have := add_one_le_exp (7.233 * Lb); linarith only [this, hm]
    have hx2 : 2 ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := h2x.trans hx
    have e1 : exp (-C.P.llN ^ 2) ≤ 1 / 2 := by
      rw [exp_neg]
      have h2 : 2 ≤ exp (C.P.llN ^ 2) := by
        nlinarith only [add_one_le_exp (C.P.llN ^ 2), hll0,
          mul_nonneg (sub_nonneg.2 hll0) (sub_nonneg.2 hll0)]
      calc (exp (C.P.llN ^ 2))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 2 := by norm_num
    have e2 : exp (-33 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) =
        exp (-C.P.llN ^ 2) * (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))) := by
      have : exp (-33 * C.P.llN ^ 2) = exp (-C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
        rw [← exp_add]; congr 1; ring
      rw [this]; ring
    rw [e2]
    unfold PolyCtx.boxW0
    have :=
        mul_le_mul_of_nonneg_right e1
        (by positivity : (0 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    linarith only [this, hfl, hx2]
  refine ⟨k1, ?_, k3, k4, k5, k6⟩
  exact_mod_cast k2

/-! #### Helpers for the AP data at a point of the slice -/

theorem wt_zero_of_prime_dvd {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) {q : ℕ} (hq : q.Prime)
    (hyq : y < q) {n : ℤ} (h : (q : ℤ) ∣ n) : wt y u n = 0 := by
  by_contra hne
  have hpos : 0 < wt y u n := lt_of_le_of_ne (wt_nonneg y u n) (Ne.symm hne)
  have hn0 : 0 < n := by
    by_contra h'
    unfold wt at hpos
    rw [ite_eq_right h'] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
  have hs := (lemma_3_5_1 y u N hy hu hpos).1
  have hqN : q ∣ N := Int.natCast_dvd_natCast.1 h
  have hN0 : N ≠ 0 := by omega
  have := hs q (Nat.mem_primeFactors.2 ⟨hq, hqN, hN0⟩)
  omega

/-- `K_ξ ≥ e^{29.9 (ln ln N)²}`. -/
theorem Params.Kξ_ge_exp {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp (29.9 * P.llN ^ 2) ≤ P.Kξ := by
  have hw := (Params.expWin_bounds hP.Kξ_win).1
  have h1 := abs_le.1 hP.L2h_err
  have h25 : ((2 : ℝ)⁻¹) ^ 25 ≤ 1 / 1000 := by norm_num
  have hll : (105 : ℝ) ≤ P.llN := hL.loglog
  have hllN : P.llN = log (log (P.N : ℝ)) := rfl
  have hL2 : P.llN - 1 / 1000 ≤ (P.L2h : ℝ) := by rw [hllN]; linarith [h1.1]
  have hsq : 29.99 * P.llN ^ 2 ≤ 30 * (P.L2h : ℝ) ^ 2 := by nlinarith
  have hexp : exp (29.99 * P.llN ^ 2) ≤ exp (30 * (P.L2h : ℝ) ^ 2) := exp_le_exp.2 hsq
  have e1 : exp (29.99 * P.llN ^ 2) = exp (29.9 * P.llN ^ 2) * exp (0.09 * P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : (900 : ℝ) ≤ exp (0.09 * P.llN ^ 2) := by
    have := add_one_le_exp (0.09 * P.llN ^ 2); nlinarith
  have e3 : 1 ≤ exp (29.9 * P.llN ^ 2) := one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left e2 (exp_pos (29.9 * P.llN ^ 2)).le]

/-- `f_{c̃}` is `≈ M a^d` on `B_q`, for every `c̃ ∈ B̃` (the Archimedean part of Lemma 4.2(1)). -/
theorem f_bounds_of_mem_Bq : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c ∈ C.Bt, ∀ q : ℕ, P.B < q → q ≤ P.Q0 → ∀ w ∈ P.Bq q,
      (P.M : ℝ) * (w.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ) ≤ C.f c w.1 w.2 ∧
      (C.f c w.1 w.2 : ℝ) ≤ P.M * (w.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP hC c hc q hBq hqQ w hw
  subst hCP
  classical
  have hlast := C.coeff_last c
  have hcdi := abs_le.1 (C.abs_le_W_of_mem_Bt hc (Fin.last C.d))
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith)) hW
  have hK0 : 0 < C.P.Kξ := by
    rcases Nat.eq_zero_or_pos C.P.Kξ with h | h
    · exfalso
      have : C.P.W = 0 := by simp [Params.W, h]
      have : (C.P.W : ℝ) = 0 := by exact_mod_cast this
      linarith
    · exact h
  have hK0r : (0 : ℝ) < C.P.Kξ := by exact_mod_cast hK0
  have hWM : (6 * C.P.Kξ * C.P.W : ℝ) ≤ C.P.M := by
    have := Nat.div_mul_le_self C.P.M (6 * C.P.Kξ)
    have : (C.P.W * (6 * C.P.Kξ) : ℕ) ≤ C.P.M := this
    have : ((C.P.W * (6 * C.P.Kξ) : ℕ) : ℝ) ≤ C.P.M := by exact_mod_cast this
    push_cast at this; linarith
  have hMK : 6 * (C.P.W : ℝ) ≤ C.P.M / C.P.Kξ := by
    rw [le_div_iff₀ hK0r]; linarith
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
  set a := (w.1 : ℝ)
  set b := (w.2 : ℝ)
  have hb0 : 0 ≤ b := by linarith
  have hba : 3 * b ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlow := C.low_part_le hC.2.2.1 hc hb0 hba
  have hlowa := abs_le.1 hlow
  have hfr : (C.f c w.1 w.2 : ℝ) =
      ∑ i : Fin C.d, (C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i) +
        (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d := by
    rw [C.f_split]; push_cast; rfl
  have hco1 : (C.P.M : ℝ) + 1 ≤ C.coeff c (Fin.last C.d) := by
    rw [hlast]; push_cast
    have : (-(C.P.W : ℝ)) ≤ c (Fin.last C.d) := hcdi.1
    linarith
  have hco2 : (C.coeff c (Fin.last C.d) : ℝ) ≤ C.P.M + 6 * C.P.W + 1 := by
    rw [hlast]; push_cast
    have : (c (Fin.last C.d) : ℝ) ≤ C.P.W := hcdi.2
    linarith
  have had : 0 ≤ a ^ C.d := pow_nonneg ha0 _
  have e1 : (C.P.M : ℝ) * a ^ C.d * (1 - 1 / C.P.Kξ) =
      C.P.M * a ^ C.d - C.P.M / C.P.Kξ * a ^ C.d := by ring
  have e2 : (C.P.M : ℝ) * a ^ C.d * (1 + 2 / C.P.Kξ) =
      C.P.M * a ^ C.d + 2 * (C.P.M / C.P.Kξ) * a ^ C.d := by ring
  have hW6 : 6 * (C.P.W : ℝ) * a ^ C.d ≤ C.P.M / C.P.Kξ * a ^ C.d :=
    mul_le_mul_of_nonneg_right hMK had
  have hWa : a ^ C.d ≤ C.P.W * a ^ C.d := le_mul_of_one_le_left had hW1
  have hc1 : (C.P.M + 1) * a ^ C.d ≤ (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d :=
    mul_le_mul_of_nonneg_right hco1 had
  have hc2 : (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d ≤ (C.P.M + 6 * C.P.W + 1) * a ^ C.d :=
    mul_le_mul_of_nonneg_right hco2 had
  rw [hfr, e1, e2]
  constructor <;> nlinarith

namespace PolyCtx

variable (C : PolyCtx)

theorem f_sub_dvd1 (c : C.Vec) (X X' Y : ℤ) :
    (X - X') ∣ C.f c X Y - C.f c X' Y := by
  unfold PolyCtx.f
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h := sub_dvd_pow_sub_pow X X' (i : ℕ)
  have e : C.coeff c i * X ^ (i : ℕ) * Y ^ (C.d - i) - C.coeff c i * X' ^ (i : ℕ) * Y ^ (C.d - i) =
      C.coeff c i * (X ^ (i : ℕ) - X' ^ (i : ℕ)) * Y ^ (C.d - i) := by ring
  rw [e]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _

theorem f_sub_dvd2 (c : C.Vec) (X Y Y' : ℤ) :
    (Y - Y') ∣ C.f c X Y - C.f c X Y' := by
  unfold PolyCtx.f
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h := sub_dvd_pow_sub_pow Y Y' (C.d - (i : ℕ))
  have e : C.coeff c i * X ^ (i : ℕ) * Y ^ (C.d - i) - C.coeff c i * X ^ (i : ℕ) * Y' ^ (C.d - i) =
      C.coeff c i * X ^ (i : ℕ) * (Y ^ (C.d - i) - Y' ^ (C.d - i)) := by ring
  rw [e]
  exact Dvd.dvd.mul_left h _

theorem f_smul (c : C.Vec) (t a b : ℤ) : C.f c (t * a) (t * b) = t ^ C.d * C.f c a b := by
  unfold PolyCtx.f
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ C.d := Nat.lt_succ_iff.1 i.2
  have : t ^ C.d = t ^ (i : ℕ) * t ^ (C.d - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [this, mul_pow, mul_pow]
  ring

/-- If `g ∣ f(a,b)` and `g ∣ b'a − a'b` with `gcd(a,b) = 1`, then `g ∣ f(a',b')`. -/
theorem f_dvd_anc (c : C.Vec) {a b a' b' g : ℤ} (hab : IsCoprime a b)
    (hg1 : g ∣ C.f c a b) (hg2 : g ∣ b' * a - a' * b) : g ∣ C.f c a' b' := by
  have h1 : g ∣ b ^ C.d * C.f c a' b' := by
    have hd := C.f_sub_dvd1 c (b' * a) (b * a') (b' * b)
    have e1 : C.f c (b' * a) (b' * b) = b' ^ C.d * C.f c a b := C.f_smul c b' a b
    have e2 : C.f c (b * a') (b' * b) = b ^ C.d * C.f c a' b' := by
      rw [mul_comm b' b]; exact C.f_smul c b a' b'
    rw [e1, e2] at hd
    have hX : g ∣ b' * a - b * a' := by
      have : b' * a - b * a' = b' * a - a' * b := by ring
      rw [this]; exact hg2
    have h3 : g ∣ b' ^ C.d * C.f c a b := Dvd.dvd.mul_left hg1 _
    have h4 := dvd_sub h3 (dvd_trans hX hd)
    have : b' ^ C.d * C.f c a b - (b' ^ C.d * C.f c a b - b ^ C.d * C.f c a' b') =
        b ^ C.d * C.f c a' b' := by ring
    rwa [this] at h4
  have h2 : g ∣ a ^ C.d * C.f c a' b' := by
    have hd := C.f_sub_dvd2 c (a' * a) (a' * b) (a * b')
    have e1 : C.f c (a' * a) (a' * b) = a' ^ C.d * C.f c a b := C.f_smul c a' a b
    have e2 : C.f c (a' * a) (a * b') = a ^ C.d * C.f c a' b' := by
      rw [mul_comm a' a]; exact C.f_smul c a a' b'
    rw [e1, e2] at hd
    have hY : g ∣ a' * b - a * b' := by
      have : a' * b - a * b' = -(b' * a - a' * b) := by ring
      rw [this]; exact (dvd_neg).2 hg2
    have h3 : g ∣ a' ^ C.d * C.f c a b := Dvd.dvd.mul_left hg1 _
    have h4 := dvd_sub h3 (dvd_trans hY hd)
    have : a' ^ C.d * C.f c a b - (a' ^ C.d * C.f c a b - a ^ C.d * C.f c a' b') =
        a ^ C.d * C.f c a' b' := by ring
    rwa [this] at h4
  have hcop : IsCoprime (a ^ C.d) (b ^ C.d) := hab.pow
  obtain ⟨s, t, hst⟩ := hcop
  have : C.f c a' b' = s * (a ^ C.d * C.f c a' b') + t * (b ^ C.d * C.f c a' b') := by
    linear_combination (-(C.f c a' b')) * hst
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h2 _) (Dvd.dvd.mul_left h1 _)

end PolyCtx

theorem Delta_le {a b a' b' : ℤ} (hb : 0 ≤ b) (h : 3 * b ≤ a) (hb' : 0 ≤ b') (h' : 3 * b' ≤ a') :
    |b' * a - a' * b| ≤ a' * a := by
  have ha : 0 ≤ a := by linarith
  have ha' : 0 ≤ a' := by linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha ha', mul_nonneg hb' ha, mul_nonneg ha' hb,
    mul_le_mul_of_nonneg_left h ha', mul_le_mul_of_nonneg_left h' ha]

/-- `Z ≥ M a^d/(2q)` has `ln Z ≥ 13.1 Λ_{2/3}`. -/
theorem Params.log_Z_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {Z : ℝ}
    (hZ : (P.M : ℝ) * (w.1 : ℝ) ^ P.d / (2 * q) ≤ Z) : 13.1 * Lambda23 (P.N : ℝ) ≤ log Z := by
  obtain ⟨ha0, -, hla1, -⟩ := Params.a_log hP hL hBq hqQ hw
  obtain ⟨hLM1, -, -⟩ := Params.M_log hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm, e2, -, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hMpos : (0 : ℝ) < P.M := by
    rcases Nat.eq_zero_or_pos P.M with h | h
    · rw [h] at hLM1; simp at hLM1; linarith
    · exact_mod_cast h
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlqB : log (P.B : ℝ) ≤ log q := log_le_log hB0 (by exact_mod_cast hBq.le)
  have hlqQ : log (q : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
  have hZpos : 0 < Z := lt_of_lt_of_le
    (div_pos (mul_pos hMpos (pow_pos ha0 _)) (by linarith)) hZ
  have hlogZ : log ((P.M : ℝ) * (w.1 : ℝ) ^ P.d / (2 * q)) =
      log P.M + P.d * log (w.1 : ℝ) - (log 2 + log q) := by
    rw [log_div (mul_pos hMpos (pow_pos ha0 _)).ne' (mul_pos (by norm_num) hq0).ne',
        log_mul hMpos.ne'
      (pow_pos ha0 _).ne', log_pow, log_mul (by norm_num) hq0.ne']
  have hlz := log_le_log (div_pos (mul_pos hMpos (pow_pos ha0 _)) (by linarith)) hZ
  rw [hlogZ] at hlz
  have hlog2 : log (2 : ℝ) ≤ 1 := by have := log_two_lt_d9; linarith
  have hla : 11 * Lambda13 (P.N : ℝ) - 17 ≤ log (w.1 : ℝ) := by linarith
  have hdpos : (0 : ℝ) ≤ P.d := by positivity
  have hLmLb : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have h11 : (0 : ℝ) ≤ 11 * Lambda13 (P.N : ℝ) - 17 := by linarith
  have hp1 : (Ups (P.N : ℝ) / 2 - 2) * (11 * Lambda13 (P.N : ℝ) - 17) ≤
      P.d * (11 * Lambda13 (P.N : ℝ) - 17) := mul_le_mul_of_nonneg_right hd1 h11
  have hp2 : (P.d : ℝ) * (11 * Lambda13 (P.N : ℝ) - 17) ≤ P.d * log (w.1 : ℝ) :=
    mul_le_mul_of_nonneg_left hla hdpos
  nlinarith

theorem Params.m_le_QAP {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u z0 m : ℕ}
    (hadm : P.Admissible y u)
    (hlog : |4 * (u : ℝ) * (log y - κ0) - log (z0 : ℝ)| ≤ 1)
    (hz : 13.1 * Lambda23 (P.N : ℝ) ≤ log (z0 : ℝ)) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ exp (1.6 * Lambda23 (P.N : ℝ))) : m ≤ QAP y u := by
  obtain ⟨hB, hy4, hu1, hu2, -, -⟩ := hadm
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hmm, -, -, -⟩ := Params.m_facts hP hL
  have hyb0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hB
  have hκ : 0 ≤ κ0 := by
    unfold κ0; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  unfold QAP x1
  apply Nat.le_floor
  have hxpos : (0 : ℝ) < ((y ^ u : ℕ) : ℝ) := by
    have : 0 < y := by exact_mod_cast hyb0
    exact_mod_cast pow_pos this _
  have hrhs : 0 < ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) :=
    mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hyb0 _)
  rw [← Real.log_le_log_iff hmpos hrhs, Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne'
    (Real.rpow_pos_of_pos hyb0 _).ne', Real.log_rpow hxpos, Real.log_rpow hyb0]
  have hlogx : Real.log ((y ^ u : ℕ) : ℝ) = u * Real.log y := by
    push_cast; exact Real.log_pow _ _
  rw [hlogx]
  have hlm : log (m : ℝ) ≤ 1.6 * Lambda23 (P.N : ℝ) := (log_le_iff_le_exp hmpos).2 hm
  have hly : log (y : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hyb0 (by exact_mod_cast hy4)
  have hukap : 0 ≤ (u : ℝ) * κ0 := mul_nonneg hu0 hκ
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlog
  nlinarith

namespace PolyCtx

variable (C : PolyCtx)

/-- `∏_t(2a*_t) · 2a ≤ L_N(2/3, 0.75)` for `a` the first coordinate of a point of `B_q`. -/
theorem anc_prod_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hNH : C.NodeHyp D)
    {w : ℤ × ℤ} (hw : w ∈ C.P.Bq D.q) :
    ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w.1) : ℤ)) : ℝ) ≤ L23 C.P.N 0.75 := by
  have hNH' := hNH
  obtain ⟨-, -, hqb, -, -, -, -, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 1) (by norm_num) (fun _ => w)
    (fun _ => ⟨by show 1 ≤ w.1; omega, c2⟩)
  have hheq : (∏ s : Fin (D.r + 1), 2 * (Fin.append D.astar (fun _ : Fin 1 => w) s).1 : ℤ) =
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w.1) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [hheq] at hprodev
  exact hprodev

end PolyCtx

/-- An AP-admissible pair has nonzero cross term `b₂a₁ − a₂b₁` (`E_q ≥ 1`, `M_pair > 0`). -/
theorem Params.APAdmissible.cross_ne {P : Params} {D : AncestorData} {w₁ w₂ : ℤ × ℤ}
    (hadm : P.APAdmissible D w₁ w₂) (hE1 : 1 ≤ P.Efun D.q) :
    w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
  intro h0
  have h1 := hadm.2.1
  have h2 : (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = 0 := by
    have : w₂.2 * w₁.1 - w₁.2 * w₂.1 = 0 := by linarith
    rw [this]; rfl
  rw [h2] at h1
  have hMp : (0 : ℝ) < (Mpair P.N : ℝ) := by
    unfold Mpair; exact_mod_cast Nat.ceil_pos.2 (exp_pos _)
  have hEr : (1 : ℝ) ≤ P.Efun D.q := by exact_mod_cast hE1
  have : (0 : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N := by positivity
  push_cast at h1
  exact absurd h1 (not_le.2 this)

/-- Takes `cross ≠ 0`, which AP-admissibility implies (`Params.APAdmissible.cross_ne`). -/
theorem lam_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 →
      0 < (C.lam D w₁ w₂).natAbs ∧
      ((C.lam D w₁ w₂).natAbs : ℝ) ≤ exp (1.6 * Lambda23 (P.N : ℝ)) ∧
      (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset w₁ hw₁ w₂ hw₂ hcross0
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  have hΔ : ∀ w ∈ A, ∀ t : Fin D.r, 0 < D.anc.Δ t w := by
    intro w hw t
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h4 : (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤ (C.P.Mwed : ℤ) * ((D.anc.Δ t w : ℕ) : ℤ) :=
      (((Finset.mem_filter.1 h2).2).2 t).1
    by_contra h0
    have h00 : D.anc.Δ t w = 0 := by omega
    rw [h00] at h4
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    have hpos : (0 : ℤ) < (D.astar t).1 := by omega
    have hEpos : (0 : ℤ) < (C.P.Efun D.q : ℤ) := by omega
    have := mul_pos hpos hEpos
    simp at h4
    nlinarith
  have hlam0 : C.lam D w₁ w₂ ≠ 0 := by
    unfold PolyCtx.lam
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hcross0
    refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
    have := hΔ w₁ hw₁ t
    unfold AncestorData.Δ at this
    exact Int.natAbs_pos.1 this
  refine ⟨Int.natAbs_pos.2 hlam0, ?_, ?_⟩
  · -- size
    obtain ⟨P1, hP1⟩ : ∃ P1 : ℤ, P1 = ∏ t : Fin D.r, (D.astar t).1 := ⟨_, rfl⟩
    have hP1pos : 0 ≤ P1 := by
      rw [hP1]
      exact Finset.prod_nonneg fun t _ => by
        obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
    have hEr : (C.P.Efun D.q : ℤ) ^ D.r ≤ P1 := by
      rw [hP1]
      calc (C.P.Efun D.q : ℤ) ^ D.r = ∏ _t : Fin D.r, (C.P.Efun D.q : ℤ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => by
          obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega)
    have hpow : w₁.1 ^ D.r ≤ P1 :=
      (pow_le_pow_left₀ (by omega) a2 _).trans hEr
    have hΔprod : (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) ≤
        P1 * w₁.1 ^ D.r := by
      rw [hP1]
      calc _ ≤ ∏ t : Fin D.r, ((D.astar t).1 * w₁.1) :=
            Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
              obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
              exact Delta_le (by omega) (by omega) (by omega) (by omega))
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have hcross : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
      Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    have hlamabs : |C.lam D w₁ w₂| = 3 * (∏ t : Fin D.r,
        |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) * |w₂.2 * w₁.1 - w₂.1 * w₁.2| := by
      unfold PolyCtx.lam
      rw [abs_mul, abs_mul, Finset.abs_prod]
      norm_num
    have hprodnn : 0 ≤ ∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hstep1 : |C.lam D w₁ w₂| ≤ 3 * (P1 * w₁.1 ^ D.r) * (w₂.1 * w₁.1) := by
      rw [hlamabs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hΔprod (by norm_num)) hcross (abs_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg hP1pos (pow_nonneg (by omega) _)))
    have ha1' : w₁.1 ≤ 2 * w₂.1 := by omega
    have hstep2 : 3 * (P1 * w₁.1 ^ D.r) * (w₂.1 * w₁.1) ≤ 6 * (P1 * w₂.1) ^ 2 := by
      have h1 : 3 * (P1 * w₁.1 ^ D.r) ≤ 3 * (P1 * P1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hP1pos) (by norm_num)
      have h2 : w₂.1 * w₁.1 ≤ w₂.1 * (2 * w₂.1) :=
        mul_le_mul_of_nonneg_left ha1' (by omega)
      have h3 := mul_le_mul h1 h2 (by nlinarith) (by positivity)
      nlinarith [h3]
    have hX : P1 * w₂.1 ≤ (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
      have e : (∏ t : Fin D.r, 2 * (D.astar t).1) = 2 ^ D.r * P1 := by
        rw [hP1, Finset.prod_mul_distrib]; simp
      rw [e]
      have h2r : (1 : ℤ) ≤ 2 ^ D.r := one_le_pow₀ (by norm_num)
      have : 0 ≤ P1 * w₂.1 := mul_nonneg hP1pos (by omega)
      nlinarith
    have hXr := C.anc_prod_le hP hL hch hNH' (hBqA w₂ hw₂)
    have hXZ : (((P1 * w₂.1 : ℤ)) : ℝ) ≤ exp (0.75 * Lambda23 (C.P.N : ℝ)) := by
      have : (((P1 * w₂.1 : ℤ)) : ℝ) ≤
          ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) : ℤ)) : ℝ) :=
        by exact_mod_cast hX
      exact this.trans hXr
    have hXnn : (0 : ℝ) ≤ (((P1 * w₂.1 : ℤ)) : ℝ) := by
      have : 0 ≤ P1 * w₂.1 := mul_nonneg hP1pos (by omega)
      exact_mod_cast this
    have hlamZ : (|C.lam D w₁ w₂| : ℤ) ≤ 6 * (P1 * w₂.1) ^ 2 := hstep1.trans hstep2
    have hlamR : ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 6 * ((((P1 * w₂.1 : ℤ)) : ℝ)) ^ 2 := by
      have h1 : ((C.lam D w₁ w₂).natAbs : ℝ) = ((|C.lam D w₁ w₂| : ℤ) : ℝ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [h1]
      exact_mod_cast hlamZ
    have h6 : (6 : ℝ) ≤ exp (0.1 * Lambda23 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.1 * Lambda23 (C.P.N : ℝ)); linarith
    calc ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 6 * ((((P1 * w₂.1 : ℤ)) : ℝ)) ^ 2 := hlamR
      _ ≤ 6 * (exp (0.75 * Lambda23 (C.P.N : ℝ))) ^ 2 := by gcongr
      _ = 6 * exp (1.5 * Lambda23 (C.P.N : ℝ)) := by
          rw [← exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ exp (0.1 * Lambda23 (C.P.N : ℝ)) * exp (1.5 * Lambda23 (C.P.N : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (exp_pos _).le
      _ = exp (1.6 * Lambda23 (C.P.N : ℝ)) := by rw [← exp_add]; congr 1; ring
  · unfold PolyCtx.lam
    refine dvd_mul_of_dvd_right ?_ _
    have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
    have h1 := hlatw w₁ hw₁
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

theorem nat_gcd_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ) (g : ℕ)
    (hg : 0 < g) : Nat.gcd g (∏ i ∈ s, x i) ≤ ∏ i ∈ s, Nat.gcd g (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h1 := gcd_mul_dvd_mul_gcd g (x j) (∏ i ∈ s, x i)
    have hpos : 0 < Nat.gcd g (x j) * Nat.gcd g (∏ i ∈ s, x i) :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)
    exact (Nat.le_of_dvd hpos h1).trans (Nat.mul_le_mul_left _ ih)

/-- `g ∣ A * B` gives `g ≤ B · ∏ gcd(g, x_t)` when `A = ∏ x_t`. -/
theorem nat_le_of_dvd_prod_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ) {g B : ℕ}
    (hg : 0 < g) (hB : 0 < B) (h : g ∣ (∏ i ∈ s, x i) * B) :
    g ≤ B * ∏ i ∈ s, Nat.gcd g (x i) := by
  have h1 : Nat.gcd g ((∏ i ∈ s, x i) * B) = g := Nat.gcd_eq_left h
  have h2 : Nat.gcd g ((∏ i ∈ s, x i) * B) ∣ Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B :=
    gcd_mul_dvd_mul_gcd g (∏ i ∈ s, x i) B
  rw [h1] at h2
  have hpos : 0 < Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)
  have h3 := Nat.le_of_dvd hpos h2
  have h4 : Nat.gcd g B ≤ B := Nat.le_of_dvd hB (Nat.gcd_dvd_right _ _)
  have h5 := nat_gcd_prod_le s x g hg
  calc g ≤ Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B := h3
    _ ≤ (∏ i ∈ s, Nat.gcd g (x i)) * B := Nat.mul_le_mul h5 h4
    _ = _ := by ring

theorem Params.Egcd_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.Egcd : ℝ) ≤ exp ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 3) := by
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  have hLq := abs_le.1 hP.L1qh_err
  have hL1 := abs_le.1 hP.L1h_near
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlogN := hL.logN
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
    rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
    one_le_rpow (by linarith) (by norm_num)
  refine hEg.trans ((two_exp_add_one_le (by linarith)).trans (exp_le_exp.2 ?_))
  linarith

/-- Takes `cross ≠ 0`, which AP-admissibility implies (`Params.APAdmissible.cross_ne`).
The conclusion is `≤ min B y^{3/10}`, as the paper
states (`g_AP ≤ L_N(1/3,4.02) ≤ min(B, y^{3/10})`); needed by Lemma 3.6(3) in `E_sk`. -/
theorem gcd_Z0c_mAPs_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 → ∀ s : Bool,
      ∀ c ∈ C.sl D s, 0 < C.Z0c D w₁ s c →
      ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ((Nat.gcd (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) : ℕ) : ℝ) ≤
        min (C.P.B : ℝ) (((C.tn D w₁ s).2 : ℝ) ^ ((3 : ℝ) / 10)) := by
  classical
  have H := lam_bounds.and ((latBoxPrim_card_ν_tn_bounds hC).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ 165 * (log (log (P.N : ℝ)) + 2) ^ 3 *
        ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN,
        eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num)] with N hL hc P hPN _
      subst hPN; exact ⟨hL, hc⟩)))
  refine H.mono ?_
  rintro P hP ⟨hls, hnu, hL, hcube⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hcr0 s c hc hZpos hbad
  subst hCP
  obtain ⟨hlampos, -, hqlam⟩ := hls C rfl D A hset w₁ hw₁ w₂ hw₂ hcr0
  obtain ⟨-, -, hnu3⟩ := hnu C rfl D A hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, hall, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  have hg1 : Int.gcd w₁.1 w₁.2 = 1 := (Finset.mem_filter.1 (hmem w₁ hw₁)).2
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  have hqpos : 0 < D.q := hqp.pos
  -- `Q_n`, `F`
  obtain ⟨Qn, hFQ, hlamQ, -⟩ : ∃ Qn : ℕ, (Qn : ℤ) * C.Z0c D w₁ s c = C.f c w₁.1 w₁.2 ∧
      (Qn : ℤ) * C.lamS D w₁ w₂ s = C.lam D w₁ w₂ ∧ (Qn = D.q ∨ Qn = 1) := by
    cases s
    · exact ⟨1, by simp [PolyCtx.Z0c], by simp [PolyCtx.lamS], Or.inr rfl⟩
    · refine ⟨D.q, ?_, ?_, Or.inl rfl⟩
      · have := C.sl_dvd D hc (hmem w₁ hw₁)
        simp only [PolyCtx.Z0c, ite_true]
        exact Int.mul_ediv_cancel' this
      · simp only [PolyCtx.lamS, ite_true]
        exact Int.mul_ediv_cancel' hqlam
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0pos : 0 < (C.Z0c D w₁ s c).toNat := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hz0pos
  have hgz : (g : ℤ) ∣ C.Z0c D w₁ s c := by
    rw [← hz0Z, hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  have hgm : g ∣ C.mAPs D w₁ w₂ s := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have hgF : (g : ℤ) ∣ C.f c w₁.1 w₁.2 := by rw [← hFQ]; exact Dvd.dvd.mul_left hgz _
  have hq_g : ¬ D.q ∣ g := fun h =>
    hbad ⟨dvd_trans (Int.natCast_dvd_natCast.2 h) hgz,
      Int.natCast_dvd_natCast.2 (dvd_trans h hgm)⟩
  have h3_g : ¬ 3 ∣ g := by
    intro h
    have hd : 2 ≤ C.d := by have := (Params.dJ hP hL).1; show 2 ≤ C.P.d; omega
    refine C.not_three_dvd_f hHyp hd c hg1 ?_
    have : ((3 : ℕ) : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 h
    exact dvd_trans (by exact_mod_cast this) hgF
  -- divisibility of `∏ Δ · cr`
  have hcross_dvd : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
    have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
    have h1 := hlatw w₁ hw₁
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  obtain ⟨crZ, hcr⟩ := hcross_dvd
  obtain ⟨ProdZ, hProdZ⟩ : ∃ ProdZ : ℤ, ProdZ = ∏ t : Fin D.r,
      ((D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2) := ⟨_, rfl⟩
  have hlam_eq : C.lam D w₁ w₂ = 3 * (D.q * (ProdZ * crZ)) := by
    unfold PolyCtx.lam
    rw [← hProdZ, hcr]; ring
  have hglamS : (g : ℤ) ∣ C.lamS D w₁ w₂ s := Int.natCast_dvd.2 hgm
  have hglam : (g : ℤ) ∣ C.lam D w₁ w₂ := by
    rw [← hlamQ]; exact Dvd.dvd.mul_left hglamS _
  have hc3 : IsCoprime (g : ℤ) 3 := by
    have : Nat.Coprime g 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3_g).symm
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have hcq : IsCoprime (g : ℤ) (D.q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hqp).2 hq_g).symm
  have hgPC : (g : ℤ) ∣ ProdZ * crZ := by
    rw [hlam_eq] at hglam
    exact hcq.dvd_of_dvd_mul_left (hc3.dvd_of_dvd_mul_left hglam)
  have hcr0 : crZ ≠ 0 := by
    intro h0
    have : C.lam D w₁ w₂ = 0 := by rw [hlam_eq, h0]; ring
    rw [this] at hlampos
    simp at hlampos
  have hgNat : g ∣ (∏ t : Fin D.r, D.anc.Δ t w₁) * crZ.natAbs := by
    have h1 := Int.natCast_dvd.1 hgPC
    rw [Int.natAbs_mul, hProdZ, Int.natAbs_prod] at h1
    exact h1
  have hBpos : 0 < crZ.natAbs := Int.natAbs_pos.2 hcr0
  have hgle := nat_le_of_dvd_prod_mul (Finset.univ : Finset (Fin D.r)) (fun t => D.anc.Δ t w₁)
    hgpos hBpos hgNat
  -- each gcd is at most `E_gcd`
  have hAalg : ∀ t : Fin D.r, Nat.gcd (D.anc.Δ' t w₁) (D.anc.ystar t) ≤ C.P.Egcd := by
    intro t
    have h1 := hcl.1 hw₁
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    exact (((Finset.mem_filter.1 h2).2).2 t).2.1
  have hyv : ∀ t : Fin D.r, (C.f c (D.astar t).1 (D.astar t).2).natAbs ∣ D.anc.ystar t := by
    intro t
    cases s
    · have hc' : c ∈ C.sliceO D := hc
      have := (Finset.mem_filter.1 hc').2 t
      rw [this, Int.natAbs_natCast]
      exact Dvd.intro_left _ rfl
    · have hc' : c ∈ C.sliceS D := hc
      have := ((Finset.mem_filter.1 hc').2.1) t
      rw [this, Int.natAbs_natCast]
      exact Dvd.intro _ rfl
  have hgcdt : ∀ t : Fin D.r, Nat.gcd g (D.anc.Δ t w₁) ≤ C.P.Egcd := by
    intro t
    obtain ⟨h, hh⟩ : ∃ h, h = Nat.gcd g (D.anc.Δ t w₁) := ⟨_, rfl⟩
    rw [← hh]
    have hhg : h ∣ g := by rw [hh]; exact Nat.gcd_dvd_left _ _
    have hhΔ : h ∣ D.anc.Δ t w₁ := by rw [hh]; exact Nat.gcd_dvd_right _ _
    have hhF : (h : ℤ) ∣ C.f c w₁.1 w₁.2 :=
      dvd_trans (Int.natCast_dvd_natCast.2 hhg) hgF
    have hhΔZ : (h : ℤ) ∣ (D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2 :=
      Int.natCast_dvd.2 hhΔ
    have hab : IsCoprime w₁.1 w₁.2 := Int.isCoprime_iff_gcd_eq_one.2 hg1
    have hhy := C.f_dvd_anc c hab hhF hhΔZ
    have hhy' : h ∣ D.anc.ystar t :=
      dvd_trans (Int.natCast_dvd.1 hhy) (hyv t)
    have hqh : ¬ D.q ∣ h := fun hq => hq_g (dvd_trans hq hhg)
    have hcop : Nat.Coprime h (D.q ^ ((D.anc.Δ t w₁).factorization D.q)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqh).symm
    have hΔdec : D.q ^ ((D.anc.Δ t w₁).factorization D.q) * D.anc.Δ' t w₁ = D.anc.Δ t w₁ :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have hhΔ' : h ∣ D.anc.Δ' t w₁ := by
      rw [← hΔdec] at hhΔ
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hhΔ
    have hyspos : 0 < D.anc.ystar t := by
      have h1 := (hall t).2.2.2.2.2.1
      have h2 := (hall t).2.2.2.2.2.2.2.1
      show 0 < D.yS t * D.yO t
      exact Nat.mul_pos (by omega) (by omega)
    have hdg : h ∣ Nat.gcd (D.anc.Δ' t w₁) (D.anc.ystar t) := Nat.dvd_gcd hhΔ' hhy'
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hyspos) hdg).trans (hAalg t)
  have hprodle : ∏ t : Fin D.r, Nat.gcd g (D.anc.Δ t w₁) ≤ C.P.Egcd ^ D.r := by
    calc _ ≤ ∏ _t : Fin D.r, C.P.Egcd := Finset.prod_le_prod (fun t _ => hgcdt t)
      _ = _ := by simp
  have hgB : g ≤ crZ.natAbs * C.P.Egcd ^ D.r :=
    hgle.trans (Nat.mul_le_mul_left _ hprodle)
  -- numerics
  obtain ⟨hBlog, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, hE2', -⟩ := Params.E_log hP hL hBq1 hqQ
  have hadm1 := (hnu3 w₁ (hmem w₁ hw₁) s).1
  have hyB : (C.P.B : ℝ) ^ (0.99 : ℝ) ≤ ((C.tn D w₁ s).2 : ℝ) := hadm1.1
  have hy3 : ((C.P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) ≤
      ((C.tn D w₁ s).2 : ℝ) ^ ((3 : ℝ) / 10) :=
    rpow_le_rpow (rpow_nonneg hB0.le _) hyB (by norm_num)
  have hBy : exp (0.297 * log (C.P.B : ℝ)) =
      ((C.P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
    rw [← rpow_mul hB0.le, rpow_def_of_pos hB0]; congr 1; ring
  -- `|cr| ≤ E²/q`
  have hcrabs : (D.q : ℝ) * (crZ.natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
    have h1 : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
      Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    rw [hcr, abs_mul] at h1
    have h2 : (D.q : ℤ) * (crZ.natAbs : ℤ) ≤ w₂.1 * w₁.1 := by
      have : |(D.q : ℤ)| = D.q := abs_of_nonneg (by positivity)
      rw [this] at h1
      rwa [Int.natCast_natAbs]
    have h3 : w₂.1 * w₁.1 ≤ (C.P.Efun D.q : ℤ) * (C.P.Efun D.q : ℤ) :=
      mul_le_mul c2 a2 (by omega) (by omega)
    have h4 : (D.q : ℤ) * (crZ.natAbs : ℤ) ≤ (C.P.Efun D.q : ℤ) ^ 2 := by
      nlinarith only [h2, h3]
    exact_mod_cast h4
  have hEq : (C.P.Efun D.q : ℝ) ^ 2 ≤ D.q * exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
    have hE0 : (0 : ℝ) < C.P.Efun D.q := by
      have : (0 : ℝ) < ((C.P.Efun D.q : ℕ) : ℝ) := by exact_mod_cast hE1
      exact this
    have hq0r : (0 : ℝ) < D.q := by exact_mod_cast hqpos
    calc (C.P.Efun D.q : ℝ) ^ 2 = exp (log (C.P.Efun D.q : ℝ)) ^ 2 := by rw [exp_log hE0]
      _ = exp (2 * log (C.P.Efun D.q : ℝ)) := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log (D.q : ℝ) + (4 * Lambda13 (C.P.N : ℝ) + 4)) :=
          exp_le_exp.2 (by linarith only [hE2'])
      _ = _ := by rw [exp_add, exp_log hq0r]
  have hBle : (crZ.natAbs : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
    have hq0r : (0 : ℝ) < D.q := by exact_mod_cast hqpos
    have := hcrabs.trans hEq
    exact le_of_mul_le_mul_left this hq0r
  have hEgcd := Params.Egcd_le hP hL
  have hJ := Params.J_le hP hL
  have hJ4 := Params.four_le_J hP hL
  have hll : (105 : ℝ) ≤ log (log (C.P.N : ℝ)) := hL.loglog
  have hrle : (D.r : ℝ) ≤ log (log (C.P.N : ℝ)) + 2 := by
    have : 2 * D.r ≤ C.P.J + 1 := by omega
    have h1 : (2 * D.r : ℝ) ≤ C.P.J + 1 := by exact_mod_cast this
    linarith only [h1, hJ, hll]
  have hEgr : (C.P.Egcd : ℝ) ^ D.r ≤ exp (0.03 * Lambda13 (C.P.N : ℝ)) := by
    obtain ⟨Ep, hEp⟩ : ∃ Ep : ℝ, Ep = (log (C.P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
    rw [← hEp] at hEgcd hcube
    have hEp0 : 0 ≤ Ep := by rw [hEp]; positivity
    have hE0 : (0 : ℝ) ≤ C.P.Egcd := Nat.cast_nonneg _
    calc (C.P.Egcd : ℝ) ^ D.r ≤ exp (Ep + 3) ^ D.r := pow_le_pow_left₀ hE0 hEgcd _
      _ = exp ((D.r : ℝ) * (Ep + 3)) := by rw [← exp_nat_mul]
      _ ≤ exp (0.03 * Lambda13 (C.P.N : ℝ)) := by
          refine exp_le_exp.2 ?_
          have h1 : (D.r : ℝ) * (Ep + 3) ≤ (log (log (C.P.N : ℝ)) + 2) * (Ep + 3) :=
            mul_le_mul_of_nonneg_right hrle (by linarith only [hEp0])
          have hx : 1 ≤ (log (log (C.P.N : ℝ)) + 2) ^ 2 := by nlinarith only [hll]
          have h2 : (log (log (C.P.N : ℝ)) + 2) * (Ep + 3) ≤
              3 * ((log (log (C.P.N : ℝ)) + 2) ^ 3 * (Ep + 1)) := by
            nlinarith only [mul_nonneg
              (by linarith only [hll] : (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2) hEp0,
              mul_nonneg (mul_nonneg
                (by linarith only [hll] : (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2)
                (by linarith only [hEp0] : (0 : ℝ) ≤ Ep + 1))
                    (by linarith only [hx] : (0 : ℝ) ≤ (log (log (C.P.N : ℝ)) + 2) ^ 2 - 1)]
          linarith only [h1, h2, hcube,
            mul_nonneg (pow_nonneg (by linarith only [hll] :
              (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2) 3) (by linarith only [hEp0] : (0 : ℝ) ≤ Ep + 1)]
  have hfin : ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := by
    have h1 : ((g : ℕ) : ℝ) ≤ (crZ.natAbs : ℝ) * (C.P.Egcd : ℝ) ^ D.r := by exact_mod_cast hgB
    calc ((g : ℕ) : ℝ) ≤ _ := h1
      _ ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) * exp (0.03 * Lambda13 (C.P.N : ℝ)) :=
          mul_le_mul hBle hEgr (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  refine le_min ?_ ?_
  · calc ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := hfin
      _ ≤ exp (log (C.P.B : ℝ)) := exp_le_exp.2 (by linarith only [hL.lam, hBlog])
      _ = _ := exp_log hB0
  · calc ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := hfin
      _ ≤ exp (0.297 * log (C.P.B : ℝ)) := exp_le_exp.2 (by linarith only [hL.lam, hBlog])
      _ = _ := hBy
      _ ≤ _ := hy3

theorem NodeData.GL1_ge (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) (ha : ∀ t, 0 ≤ (D.astar t).1)
    (hb : 0 ≤ w₂.1) :
    1 + (∏ t : Fin D.r, (D.astar t).1) * w₂.1 ≤ ((D.GL1 w₂ d : ℕ) : ℤ) := by
  have h0 : (D.Ghat w₂).coeff 0 = (∏ t : Fin D.r, (-(D.astar t).1)) * (-w₂.1) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold NodeData.Ghat
    simp [Polynomial.eval_mul, Polynomial.eval_prod]
  have h1 : (∏ t : Fin D.r, (D.astar t).1) * w₂.1 = |(D.Ghat w₂).coeff 0| := by
    rw [h0, abs_mul, Finset.abs_prod, abs_neg, abs_of_nonneg hb]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by rw [abs_neg, abs_of_nonneg (ha t)]
  have h2 : ((D.Ghat w₂).coeff 0).natAbs ≤
      ∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs :=
    Finset.single_le_sum (f := fun k => ((D.Ghat w₂).coeff k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos d))
  have h3 : ((((D.Ghat w₂).coeff 0).natAbs : ℕ) : ℤ) ≤
      ((∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h4 : |(D.Ghat w₂).coeff 0| = ((((D.Ghat w₂).coeff 0).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
  unfold NodeData.GL1
  rw [Nat.cast_add, Nat.cast_one, h1, h4]
  linarith

theorem Lm_eq_Ups_ll {N : ℝ} (h : 1 < log N) : Lambda13 N = Ups N * log (log N) := by
  have hU := Ups_pos h
  have hll : 0 < log (log N) := log_pos h
  have h3 : Ups N ^ 3 = log N / log (log N) := by
    unfold Ups; rw [rpow_third_cube (div_nonneg (by linarith) hll.le)]
  have h4 : log N = Ups N ^ 3 * log (log N) := by rw [h3]; field_simp
  rw [Lambda13_eq_div h, div_eq_iff (pow_pos hU 2).ne']
  exact h4.trans (by ring)

namespace PolyCtx

variable (C : PolyCtx)

/-- `|λ| ≤ 3 (∏ a*_t) a₁^r · a₂ a₁`. -/
theorem lam_abs_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N) (hNH : C.NodeHyp D)
    {w₁ w₂ : ℤ × ℤ} (hw₁ : w₁ ∈ C.P.Bq D.q) (hw₂ : w₂ ∈ C.P.Bq D.q) :
    |C.lam D w₁ w₂| ≤ 3 * ((∏ t : Fin D.r, (D.astar t).1) * w₁.1 ^ D.r) * (w₂.1 * w₁.1) := by
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hw₁
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw₂
  have hΔprod : (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) ≤
      (∏ t : Fin D.r, (D.astar t).1) * w₁.1 ^ D.r := by
    calc _ ≤ ∏ t : Fin D.r, ((D.astar t).1 * w₁.1) :=
          Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
            obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
            exact Delta_le (by omega) (by omega) (by omega) (by omega))
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hcross : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
    Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
      (by omega) (by omega)
  have hlamabs : |C.lam D w₁ w₂| = 3 * (∏ t : Fin D.r,
      |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) * |w₂.2 * w₁.1 - w₂.1 * w₁.2| := by
    unfold PolyCtx.lam
    rw [abs_mul, abs_mul, Finset.abs_prod]
    norm_num
  rw [hlamabs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΔprod (by norm_num)) hcross (abs_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg (Finset.prod_nonneg fun t _ => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega) (pow_nonneg (by omega) _)))

end PolyCtx

theorem lam_mul_boxRn_le_M_pow : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      3 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRn D w₁ w₂ : ℝ) ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ)) := by
  classical
  have H := boxW0_bounds.and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))
  refine H.mono ?_
  rintro P hP ⟨hbp, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
  subst hCP
  have hset' := hset
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hpar6⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hK0r : (0 : ℝ) < C.P.Kξ := by linarith only [hK2]
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith only [hm])) hW
  have hWM : (6 * C.P.Kξ * C.P.W : ℝ) ≤ C.P.M := by
    have := Nat.div_mul_le_self C.P.M (6 * C.P.Kξ)
    have : (C.P.W * (6 * C.P.Kξ) : ℕ) ≤ C.P.M := this
    have : ((C.P.W * (6 * C.P.Kξ) : ℕ) : ℝ) ≤ C.P.M := by exact_mod_cast this
    push_cast at this; linarith only [this]
  have ha0 : (0 : ℝ) ≤ (w₁.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.1)
  have hb0 : (0 : ℝ) ≤ (w₁.2 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.2)
  have hba : (w₁.2 : ℝ) ≤ w₁.1 := by exact_mod_cast (by omega : w₁.2 ≤ w₁.1)
  -- `R_n ≤ W₀ (n+1) a^n`
  have hRn : (C.boxRn D w₁ w₂ : ℝ) ≤ (C.boxW0 D w₂ : ℝ) * ((C.boxN D : ℝ) + 1) *
      (w₁.1 : ℝ) ^ C.boxN D := by
    unfold PolyCtx.boxRn
    push_cast
    have hterm : ∀ i ∈ Finset.range (C.boxN D + 1),
        (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) ≤ (w₁.1 : ℝ) ^ C.boxN D := by
      intro i hi
      have hi' : i ≤ C.boxN D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h0 : 0 ≤ |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) := by positivity
      have e : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) =
          (w₁.1 : ℝ) ^ i * (w₁.2 : ℝ) ^ (C.boxN D - i) := by
        have := congrArg (fun z : ℤ => (z : ℝ))
          (Int.toNat_of_nonneg h0 : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℤ) = _)
        simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at this
        rw [this, Int.cast_abs, Int.cast_abs,
            abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ w₁.1)),
          abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ w₁.2))]
      rw [e]
      calc (w₁.1 : ℝ) ^ i * (w₁.2 : ℝ) ^ (C.boxN D - i) ≤
          (w₁.1 : ℝ) ^ i * (w₁.1 : ℝ) ^ (C.boxN D - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba _) (pow_nonneg ha0 _)
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    calc (C.boxW0 D w₂ : ℝ) * ∑ i ∈ Finset.range (C.boxN D + 1),
          (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ)
        ≤ (C.boxW0 D w₂ : ℝ) * (((C.boxN D + 1 : ℕ) : ℝ) * (w₁.1 : ℝ) ^ C.boxN D) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  -- `λ` bound
  have hlam := C.lam_abs_le hP hL hNH' (hBqA w₁ hw₁) (hBqA w₂ hw₂)
  have hP1nn : ∀ t, 0 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hGL := D.GL1_ge w₂ C.d hP1nn (by omega)
  have hlamR : ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) *
      (w₁.1 : ℝ) ^ D.r) * ((w₂.1 : ℝ) * (w₁.1 : ℝ)) := by
    have h1 : ((C.lam D w₁ w₂).natAbs : ℝ) = ((|C.lam D w₁ w₂| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1]
    exact_mod_cast hlam
  have hP1R : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) + 1 ≤ (D.GL1 w₂ C.d : ℝ) := by
    have h1 : (((∏ t : Fin D.r, (D.astar t).1) * w₂.1 + 1 : ℤ) : ℝ) ≤
        (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) := by exact_mod_cast (by linarith only [hGL] : _ ≤ _)
    push_cast at h1
    linarith only [h1]
  -- `W₀ · GL1 ≤ e^{-32} W / ((d+1) Λ₀)`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    obtain ⟨h1a, -⟩ := abs_le.1 hP.Λ13h_near
    have hl := hL.lam
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [h1a, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    exact_mod_cast this
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  have hden0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos (mul_pos (by positivity) (by linarith only [hΛ0one])) (by linarith only [hG1])
  have hW0le : (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤
      exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.boxW0 D w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) :=
      Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hden0] at h1
  have hn1d : (C.boxN D : ℝ) + 1 ≤ (C.P.d : ℝ) + 1 := by
    have : C.boxN D ≤ C.d := by omega
    have h : (C.boxN D : ℝ) ≤ (C.P.d : ℝ) := by exact_mod_cast this
    linarith only [h]
  -- the final chain
  have hpowd : (w₁.1 : ℝ) ^ D.r * (w₁.1 : ℝ) * (w₁.1 : ℝ) ^ C.boxN D = (w₁.1 : ℝ) ^ C.P.d := by
    have hnd' : C.P.d = D.r + 1 + C.boxN D := hnd
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hW0nn : (0 : ℝ) ≤ C.boxW0 D w₂ := Nat.cast_nonneg _
  have hP1nnR : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) :=
    Finset.prod_nonneg fun t _ => by exact_mod_cast hP1nn t
  have ha2 : (0 : ℝ) ≤ (w₂.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₂.1)
  have hadn : 0 ≤ (w₁.1 : ℝ) ^ C.P.d := pow_nonneg ha0 _
  -- `3 λ R_n ≤ 9 (P₁ a₂) a^d (n+1) W₀`
  have hstep : 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRn D w₁ w₂ : ℝ) ≤
      9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
        (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) := by
    have h1 := mul_le_mul hlamR hRn (Nat.cast_nonneg _) (by positivity)
    have e : 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₁.1 : ℝ) ^ D.r) *
        ((w₂.1 : ℝ) * (w₁.1 : ℝ)) * ((C.boxW0 D w₂ : ℝ) * ((C.boxN D : ℝ) + 1) *
          (w₁.1 : ℝ) ^ C.boxN D) =
        3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * ((w₁.1 : ℝ) ^ D.r * (w₁.1 : ℝ) *
          (w₁.1 : ℝ) ^ C.boxN D) * (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) := by ring
    rw [e, hpowd] at h1
    linarith only [h1]
  have hfinal1 : 9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
      (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) ≤
      9 * exp (-32 * C.P.llN ^ 2) * C.P.W * (w₁.1 : ℝ) ^ C.P.d := by
    have h1 : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
      linarith only [hP1R]
    have hd1 : (0 : ℝ) ≤ (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) :=
      mul_nonneg hW0nn (by linarith only [hG1])
    have hd0 : (0 : ℝ) ≤ (C.P.d : ℝ) + 1 := by positivity
    have hW0GL : ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) ≤
        exp (-32 * C.P.llN ^ 2) * C.P.W := by
      calc ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)
          = ((C.boxN D : ℝ) + 1) * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) := by ring
        _ ≤ ((C.P.d : ℝ) + 1) * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hn1d hd1
        _ ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) := by
            nlinarith only [mul_nonneg (mul_nonneg hd0 hd1)
                (by linarith only [hΛ0one] : (0 : ℝ) ≤ C.P.Λ0 - 1)]
        _ = (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := by ring
        _ ≤ _ := hW0le
    have hZ : (0 : ℝ) ≤ ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) := by positivity
    calc 9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
          (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ))
        ≤ 9 * (D.GL1 w₂ C.d : ℝ) * (w₁.1 : ℝ) ^ C.P.d *
          (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num)) hadn) hZ
      _ = 9 * (w₁.1 : ℝ) ^ C.P.d * (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) *
            (D.GL1 w₂ C.d : ℝ)) := by ring
      _ ≤ 9 * (w₁.1 : ℝ) ^ C.P.d * (exp (-32 * C.P.llN ^ 2) * C.P.W) :=
          mul_le_mul_of_nonneg_left hW0GL (by positivity)
      _ = _ := by ring
  have hK1 : (1 : ℝ) ≤ C.P.Kξ := by linarith only [hK2]
  have hMpos : (0 : ℝ) ≤ C.P.M := by positivity
  have h12 : (1 : ℝ) / C.P.Kξ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
  have hMa : 3 * (C.P.W : ℝ) ≤ (C.P.M : ℝ) * (1 - 1 / C.P.Kξ) := by
    have hW0' : (0 : ℝ) ≤ C.P.W := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hK1 hW0', hWM, h12, hMpos,
      mul_nonneg hMpos (sub_nonneg.2 h12)]
  have he3 : (3 : ℝ) ≤ exp (3 * C.P.llN ^ 2) := by
    nlinarith only [add_one_le_exp (3 * C.P.llN ^ 2), hll,
      mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
  have he29 : exp (-29 * C.P.llN ^ 2) = exp (-32 * C.P.llN ^ 2) * exp (3 * C.P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have hex0 : 0 < exp (-32 * C.P.llN ^ 2) := exp_pos _
  have hlast : 9 * exp (-32 * C.P.llN ^ 2) * C.P.W * (w₁.1 : ℝ) ^ C.P.d ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ)) := by
    have h1 := mul_le_mul_of_nonneg_right hMa hadn
    have h2 : 3 * exp (-32 * C.P.llN ^ 2) ≤ exp (-29 * C.P.llN ^ 2) := by
      rw [he29]; linarith only [mul_le_mul_of_nonneg_left he3 hex0.le]
    have h3 := mul_le_mul h2 h1 (by positivity) (exp_pos _).le
    linarith only [h3]
  exact hstep.trans (hfinal1.trans hlast)

/-- The parameter product of the lower window bound:
`8 K_ξ M_wed^r M_pair (d+1)Λ₀ 2^{r+2} e^{65 (ln ln N)²} ≤ e^{Λ_{1/3}/5}` for `r ≤ (J+1)/2`. -/
theorem M_pow_le_lam_mul_boxRmin_numeric : EvParams fun P => LargeN P.N ∧ ∀ r : ℕ, r ≤
    (P.J + 1) / 2 →
    8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
      2 ^ (r + 2)) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_loglog_cube_mul_log_quarter_le 10000 (by norm_num)] with N hL hcube P hPN hP
  subst hPN
  refine ⟨hL, fun r hr => ?_⟩
  have hll : (105 : ℝ) ≤ P.llN := hL.loglog
  have hllN : P.llN = log (log (P.N : ℝ)) := rfl
  have hE0 : (0 : ℝ) ≤ (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
    rpow_nonneg (by have := hL.logN; linarith only [this]) _
  have hy3 : 10000 * (P.llN + 2) ^ 3 ≤ Lambda13 (P.N : ℝ) := by
    rw [hllN]
    nlinarith only [hcube, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000)
        (pow_nonneg
        (by have h' := hll; rw [hllN] at h'; linarith only [h'] : (0 : ℝ) ≤ log (log (P.N : ℝ)) + 2)
        3)) hE0]
  set y := P.llN + 2 with hy
  have hy0 : (107 : ℝ) ≤ y := by linarith only [hll, hy]
  have hy2 : y ^ 2 ≤ y ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg y)
      (sub_nonneg.2 (le_trans (by norm_num) hy0 : (1 : ℝ) ≤ y))]
  have hy1 : y ≤ y ^ 2 := by nlinarith only [hy0]
  have hLm : 10000 * y ^ 3 ≤ Lambda13 (P.N : ℝ) := hy3
  have hLm0 : 10 ^ 8 ≤ Lambda13 (P.N : ℝ) := by
    nlinarith only [hLm, hy0, mul_le_mul_of_nonneg_right hy0 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hy0 (le_trans (by norm_num) hy0 : (0 : ℝ) ≤ y)]
  -- `r ≤ y`
  have hJ := Params.J_le hP hL
  have hrJ : (r : ℝ) ≤ y := by
    have : 2 * r ≤ P.J + 1 := by omega
    have h1 : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast this
    have hy0' := hy0
    rw [hy, hllN] at hy0' ⊢
    linarith only [h1, hJ, hy0']
  -- `K_ξ`
  have hK := Params.Kξ_le hP hL
  have hKe : (P.Kξ : ℝ) ≤ exp (2 + 30 * y ^ 2) := by
    refine hK.trans ?_
    have h3 : (3 : ℝ) ≤ exp 2 := by
      have := add_one_le_exp (2 : ℝ); linarith only [this]
    have : exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) ≤ exp (30 * y ^ 2) :=
      exp_le_exp.2 (by rw [hy, hllN]; nlinarith only [hll, hllN])
    calc 3 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) ≤ exp 2 * exp (30 * y ^ 2) :=
          mul_le_mul h3 this (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]
  -- `M_wed`
  have hMw := (Params.expWin_bounds hP.Mwed_win).2
  have hL2 := abs_le.1 hP.L2h_near
  have hMwe : (P.Mwed : ℝ) ≤ exp (2 + 45 * y ^ 2) := by
    have h1 : (P.L2h : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [hy, hllN]
      apply pow_le_pow_left₀ (by linarith only [hL2.1, hll, hllN]) (by linarith only [hL2.2, hllN])
    have h2 : exp (45 * (P.L2h : ℝ) ^ 2) ≤ exp (45 * y ^ 2) := exp_le_exp.2 (by linarith only [h1])
    have h3 : (3 : ℝ) ≤ exp 2 := by
      have := add_one_le_exp (2 : ℝ); linarith only [this]
    have h4 := one_le_exp (show (0 : ℝ) ≤ 45 * (P.L2h : ℝ) ^ 2 by positivity)
    calc (P.Mwed : ℝ) ≤ 2 * exp (45 * (P.L2h : ℝ) ^ 2) + 1 := hMw
      _ ≤ 3 * exp (45 * y ^ 2) := by linarith only [h2, h4]
      _ ≤ exp 2 * exp (45 * y ^ 2) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = _ := by rw [← exp_add]
  have hMwr : (P.Mwed : ℝ) ^ r ≤ exp (y * (2 + 45 * y ^ 2)) := by
    calc (P.Mwed : ℝ) ^ r ≤ exp (2 + 45 * y ^ 2) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMwe _
      _ = exp ((r : ℝ) * (2 + 45 * y ^ 2)) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_right hrJ (by positivity))
  -- `M_pair`
  have hMp : (Mpair P.N : ℝ) ≤ exp (0.15 * Lambda13 (P.N : ℝ) + 1) := by
    unfold Mpair
    have h1 := Nat.ceil_lt_add_one (exp_pos ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))).le
    have h2 := one_le_exp (show (0 : ℝ) ≤ 3 / 20 * Lambda13 (P.N : ℝ) by positivity)
    have h3 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith only [this]
    have : exp (0.15 * Lambda13 (P.N : ℝ) + 1) =
        exp ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ)) * exp 1 := by
      rw [← exp_add]; congr 1; ring
    rw [this]
    show ((⌈exp ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))⌉₊ : ℕ) : ℝ) ≤ _
    linarith only [h1, h2,
      mul_le_mul_of_nonneg_left h3 (exp_pos ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))).le]
  -- `(d+1) Λ₀`
  have hΛh := abs_le.1 hP.Λ13h_near
  have hΛ0 : (P.Λ0 : ℝ) ≤ 33 * Lambda13 (P.N : ℝ) := by
    have h0q : (0 : ℚ) ≤ 32 * P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hLm0]
      have h4 : (0 : ℚ) ≤ P.Λ13h := by exact_mod_cast h3
      linarith only [h4]
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (P.Λ0 : ℝ) ≤ 32 * ((P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith only [h6, hΛh.2, hLm0]
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  have hN1 : 1 < log (P.N : ℝ) := by have := hL.logN; linarith only [this]
  have hUL : Ups (P.N : ℝ) ≤ Lambda13 (P.N : ℝ) := by
    rw [Lm_eq_Ups_ll hN1]
    have h1 := Ups_pos hN1
    have h2 : (1 : ℝ) ≤ log (log (P.N : ℝ)) := by linarith only [hll, hllN]
    nlinarith only [h1, h2, mul_nonneg h1.le (sub_nonneg.2 h2)]
  have hdL : ((P.d : ℝ) + 1) * P.Λ0 ≤ exp (0.01 * Lambda13 (P.N : ℝ) + 4) := by
    have hU6 := hL.U
    have hd1 : (P.d : ℝ) + 1 ≤ Lambda13 (P.N : ℝ) := by linarith only [hd2, hUL, hU6]
    have h5 : 400 * (0.005 * Lambda13 (P.N : ℝ)) ≤ exp (0.005 * Lambda13 (P.N : ℝ)) :=
      mul_le_exp_aux (by norm_num) (by linarith only [hLm0])
    have h33 : (33 : ℝ) ≤ exp 4 := exp_four_ge
    have h6 : Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) ≤
        exp (0.005 * Lambda13 (P.N : ℝ)) * exp (0.005 * Lambda13 (P.N : ℝ)) :=
      mul_le_mul (by linarith only [h5, hLm0]) (by linarith only [h5, hLm0])
        (by linarith only [hLm0]) (exp_pos _).le
    calc ((P.d : ℝ) + 1) * P.Λ0 ≤ Lambda13 (P.N : ℝ) * (33 * Lambda13 (P.N : ℝ)) :=
          mul_le_mul hd1 hΛ0 (Nat.cast_nonneg _) (by linarith only [hLm0])
      _ = 33 * (Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ)) := by ring
      _ ≤ exp 4 * (exp (0.005 * Lambda13 (P.N : ℝ)) * exp (0.005 * Lambda13 (P.N : ℝ))) :=
          mul_le_mul h33 h6 (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  -- `2^{r+2}`
  have h2r : (2 : ℝ) ^ (r + 2) ≤ exp (y + 2) := by
    calc (2 : ℝ) ^ (r + 2) ≤ exp 1 ^ (r + 2) :=
          pow_le_pow_left₀ (by norm_num) (by have := add_one_le_exp (1 : ℝ); linarith only [this]) _
      _ = exp (((r + 2 : ℕ) : ℝ) * 1) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (by push_cast; linarith only [hrJ])
  have h8 : (8 : ℝ) ≤ exp 3 := exp_three_ge
  have h65 : exp (65 * P.llN ^ 2) ≤ exp (65 * y ^ 2) :=
    exp_le_exp.2 (by rw [hy]; nlinarith only [hll])
  have hpos1 : 0 ≤ (P.Mwed : ℝ) ^ r := by positivity
  calc 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * exp (65 * P.llN ^ 2)
      ≤ exp 3 * exp (2 + 30 * y ^ 2) * (exp (y * (2 + 45 * y ^ 2)) *
        exp (0.15 * Lambda13 (P.N : ℝ) + 1) * exp (0.01 * Lambda13 (P.N : ℝ) + 4) *
        exp (y + 2)) * exp (65 * y ^ 2) := by
        gcongr
    _ = exp (3 + (2 + 30 * y ^ 2) + (y * (2 + 45 * y ^ 2) + (0.15 * Lambda13 (P.N : ℝ) + 1) +
        (0.01 * Lambda13 (P.N : ℝ) + 4) + (y + 2)) + 65 * y ^ 2) := by
        simp only [← exp_add]
    _ ≤ exp (Lambda13 (P.N : ℝ) / 5) := exp_le_exp.2 (by nlinarith only [hy0, hy1, hy2, hLm])

theorem M_pow_mul_le_lam_mul_boxRmin : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ Mq eL : ℝ, 0 < Mq → 0 < eL →
      (P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * Mq →
      (∀ r : ℕ, r ≤ (P.J + 1) / 2 →
        8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * Mq * (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2)) * eL ≤
          exp (-65 * P.llN ^ 2)) →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * eL ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) := by
  classical
  have H := boxW0_bounds.and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL))
  refine H.mono ?_
  rintro P hP ⟨hbp, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ Mq eL hMq heLp hcrQ hnumG
  subst hCP
  have hset' := hset
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2h, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hpar6⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hr' : D.r ≤ (C.P.J + 1) / 2 := hr
  have hnum' := hnumG D.r hr'
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hP1nn : ∀ t, 0 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hP1pos : ∀ t, 1 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hEr1 : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
  -- (f1) lower bound for `m_O`
  have hΔint : ∀ t : Fin D.r, (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤
      (C.P.Mwed : ℤ) * ((D.anc.Δ t w₁ : ℕ) : ℤ) := by
    intro t
    have h1 := hcl.1 hw₁
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    exact (((Finset.mem_filter.1 h2).2).2 t).1
  have hprodZ : (∏ t : Fin D.r, (D.astar t).1) * (C.P.Efun D.q : ℤ) ^ D.r ≤
      (C.P.Mwed : ℤ) ^ D.r * ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℤ) := by
    calc (∏ t : Fin D.r, (D.astar t).1) * (C.P.Efun D.q : ℤ) ^ D.r
        = ∏ t : Fin D.r, ((D.astar t).1 * (C.P.Efun D.q : ℤ)) := by
          rw [Finset.prod_mul_distrib]; simp
      _ ≤ ∏ t : Fin D.r, ((C.P.Mwed : ℤ) * ((D.anc.Δ t w₁ : ℕ) : ℤ)) :=
          Finset.prod_le_prod₀ (fun t _ => mul_nonneg (hP1nn t) (by positivity))
            (fun t _ => hΔint t)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hprodR : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (C.P.Efun D.q : ℝ) ^ D.r ≤
      (C.P.Mwed : ℝ) ^ D.r * ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 hprodZ
    push_cast at this
    exact this
  have hlamN : (C.lam D w₁ w₂).natAbs =
      3 * (∏ t : Fin D.r, D.anc.Δ t w₁) * (w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs := by
    unfold PolyCtx.lam
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_prod]
    rfl
  have hmO : ((C.lam D w₁ w₂).natAbs : ℝ) = 3 * (∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ)) *
      ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
    rw [hlamN]; push_cast; ring
  have hMpos : (0 : ℝ) < Mq := hMq
  have hcrR : (C.P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * Mq := hcrQ
  have hΔnn : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hPr0 : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) :=
    Finset.prod_nonneg fun t _ => by exact_mod_cast hP1nn t
  have hPr1 : (1 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) := by
    have : (1 : ℤ) ≤ ∏ t : Fin D.r, (D.astar t).1 := by
      have := Finset.prod_pos (s := (Finset.univ : Finset (Fin D.r)))
        (f := fun t => (D.astar t).1) (fun t _ => by have := hP1pos t; omega)
      omega
    exact_mod_cast this
  have hA : 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (C.P.Efun D.q : ℝ) ^ D.r) *
      (C.P.Efun D.q : ℝ) ^ 2 ≤ ((C.lam D w₁ w₂).natAbs : ℝ) *
        ((C.P.Mwed : ℝ) ^ D.r * Mq) := by
    rw [hmO]
    have h1 := mul_le_mul hprodR hcrR (by positivity) (by positivity)
    linarith only [h1]
  -- (f2) `R_min`
  have hmax : max |w₁.1| |w₁.2| = w₁.1 := by
    rw [abs_of_nonneg (by omega : 0 ≤ w₁.1), abs_of_nonneg (by omega : 0 ≤ w₁.2)]
    exact max_eq_left (by omega)
  have haR : (1 : ℝ) ≤ (w₁.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ w₁.1)
  have hxge : 2 ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * (w₁.1 : ℝ) ^ C.boxN D := by
    have h1 : exp (-32 * C.P.llN ^ 2) * exp (33 * C.P.llN ^ 2) ≤
        exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hpar5 (exp_pos _).le
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (33 * C.P.llN ^ 2) = exp (C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3 : 2 ≤ exp (C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    have h4 : 1 ≤ (w₁.1 : ℝ) ^ C.boxN D := one_le_pow₀ haR
    have h5 : 0 ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) := by positivity
    linarith only [h1, h2, h3, mul_le_mul_of_nonneg_left h4 h5]
  have hRm : exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * (w₁.1 : ℝ) ^ C.boxN D ≤
      2 * (C.boxRmin D w₁ w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
      ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D)
    rw [hmax] at hfl
    unfold PolyCtx.boxRmin
    rw [hmax]
    linarith only [hfl, hxge]
  -- (f4) `GL ≤ 2^{r+2} P₁ a₂`
  have hGL := D.GL1_le w₂ C.d (by omega)
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hprodAt : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) ≤
      (2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1) * (2 * w₂.1) := by
    have e : (∏ t : Fin D.r, 2 * (D.astar t).1) = 2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1 := by
      rw [Finset.prod_mul_distrib]; simp
    rw [← e]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)) ?_
      (by positivity) (Finset.prod_nonneg fun t _ => by have := hP1nn t; omega)
    rw [abs_of_nonneg (show 0 ≤ w₂.2 by omega), abs_of_nonneg (show 0 ≤ w₂.1 by omega)]
    omega
  have hGLR : (D.GL1 w₂ C.d : ℝ) ≤ 2 ^ (D.r + 2) *
      ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) := by
    have h1 : ((D.GL1 w₂ C.d : ℕ) : ℤ) ≤
        1 + (2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1) * (2 * w₂.1) :=
      hGL.trans (by linarith only [hprodAt])
    have h2 : (D.GL1 w₂ C.d : ℝ) ≤ 1 + (2 ^ D.r * ∏ t : Fin D.r, ((D.astar t).1 : ℝ)) *
        (2 * (w₂.1 : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).2 h1
      push_cast at this
      exact this
    have h3 : (1 : ℝ) ≤ (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) := by
      have : (1 : ℝ) ≤ (w₂.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ w₂.1)
      nlinarith only [hPr1, this, mul_nonneg (sub_nonneg.2 hPr1) (sub_nonneg.2 this)]
    have h4 : (1 : ℝ) ≤ 2 ^ D.r := one_le_pow₀ (by norm_num)
    calc (D.GL1 w₂ C.d : ℝ) ≤ _ := h2
      _ ≤ 2 ^ (D.r + 2) * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) := by
          rw [pow_add]
          nlinarith only [h3, h4, mul_le_mul h4 h3 zero_le_one (by positivity : (0 : ℝ) ≤ 2 ^ D.r)]
  -- `M ≤ 12 K_ξ W`
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith only [hm])) hW
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hKpos : 0 < C.P.Kξ := by
    have : (2 : ℝ) ≤ C.P.Kξ := hK2
    exact_mod_cast (by linarith only [hK2] : (0 : ℝ) < C.P.Kξ)
  have hM12 : (C.P.M : ℝ) ≤ 12 * C.P.Kξ * C.P.W := by
    have h1 := Nat.lt_mul_div_succ C.P.M (by omega : 0 < 6 * C.P.Kξ)
    have h2 : (C.P.M : ℝ) < ((6 * C.P.Kξ : ℕ) : ℝ) * (((C.P.M / (6 * C.P.Kξ) : ℕ) : ℝ) + 1) := by
      exact_mod_cast h1
    have e : C.P.W = C.P.M / (6 * C.P.Kξ) := rfl
    rw [← e] at h2
    push_cast at h2
    nlinarith only [h2, mul_nonneg (by linarith only [hK2] : (0 : ℝ) ≤ C.P.Kξ) (sub_nonneg.2 hW1)]
  -- the positive pieces
  have hddpos : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
    obtain ⟨h1a, -⟩ := abs_le.1 hP.Λ13h_near
    have hl := hL.lam
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [h1a, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    have h5 : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast this
    positivity
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  have hdenpos : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos hddpos (by linarith only [hG1])
  -- final chain
  set Pr : ℝ := ∏ t : Fin D.r, ((D.astar t).1 : ℝ) with hPr
  set E : ℝ := (C.P.Efun D.q : ℝ) with hEdef
  set a : ℝ := (w₁.1 : ℝ) with hadef
  set a2 : ℝ := (w₂.1 : ℝ) with ha2def
  set mO : ℝ := ((C.lam D w₁ w₂).natAbs : ℝ) with hmOdef
  set Mw : ℝ := (C.P.Mwed : ℝ) with hMwdef
  set Mp : ℝ := Mq with hMpdef
  set dd : ℝ := ((C.P.d : ℝ) + 1) * C.P.Λ0 with hdddef
  set GLv : ℝ := (D.GL1 w₂ C.d : ℝ) with hGLdef
  set W0 : ℝ := (C.boxW0 D w₂ : ℝ) with hW0def
  set W : ℝ := (C.P.W : ℝ) with hWdef
  set Kx : ℝ := (C.P.Kξ : ℝ) with hKxdef
  have haE : a ≤ E := by simp only [hadef, hEdef]; exact_mod_cast a2h
  have ha2E : a2 ≤ E := by simp only [ha2def, hEdef]; exact_mod_cast c2
  have ha2one : 1 ≤ a2 := by simp only [ha2def]; exact_mod_cast (by omega : 1 ≤ w₂.1)
  have ha0 : 0 ≤ a := by linarith only [haR]
  have hE0 : 0 ≤ E := by linarith only [haR, haE]
  have hPrpos : 0 < Pr := by linarith only [hPr1]
  have hMw0 : 0 < Mw := by
    have h1 := Params.Mwed_ge hP hL
    have h2 : 0 < exp ((89 / 2) * log (log (C.P.N : ℝ)) ^ 2) / 4 := by positivity
    simp only [hMwdef]; linarith only [h1, h2]
  have hMp0 : 0 < Mp := hMpos
  have hdd0 : 0 < dd := hddpos
  have hZZ : 0 < Mw ^ D.r * Mp := by positivity
  have hKp : 0 < Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2) := by positivity
  have hK0 : 0 < Kx := by linarith only [hK2]
  set e32 : ℝ := exp (-32 * C.P.llN ^ 2) with he32
  set e33 : ℝ := exp (-33 * C.P.llN ^ 2) with he33
  have he32p : 0 < e32 := exp_pos _
  have he33p : 0 < e33 := exp_pos _
  have h65 : exp (-65 * C.P.llN ^ 2) = e32 * e33 := by
    rw [he32, he33, ← exp_add]; congr 1; ring
  have h24 : 24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL ≤ 3 * (e32 * e33) := by
    calc 24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL
        = 3 * (8 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL) := by ring
      _ ≤ 3 * exp (-65 * C.P.llN ^ 2) := by gcongr
      _ = 3 * (e32 * e33) := by rw [h65]
  have hnd' : C.P.d = D.r + 1 + C.boxN D := hnd
  have hd_eq : a ^ C.P.d = a ^ D.r * a * a ^ C.boxN D := by
    rw [hnd', pow_add, pow_succ]
  have hadle : a2 * a ^ C.P.d ≤ E ^ D.r * E ^ 2 * a ^ C.boxN D := by
    rw [hd_eq]
    have h1 : a ^ D.r ≤ E ^ D.r := pow_le_pow_left₀ ha0 haE _
    have h2 : a ^ D.r * a ≤ E ^ D.r * E := mul_le_mul h1 haE ha0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a ^ C.boxN D)
    have h4 := mul_le_mul ha2E h3 (by positivity) hE0
    calc a2 * (a ^ D.r * a * a ^ C.boxN D) ≤ E * (E ^ D.r * E * a ^ C.boxN D) := h4
      _ = _ := by ring
  have hGLR' : GLv ≤ 2 ^ (D.r + 2) * (Pr * a2) := hGLR
  have hmain : 24 * Kx * W * a ^ C.P.d * eL * (dd * GLv) ≤
      mO * (e32 * e33) * a ^ C.boxN D * W := by
    refine le_of_mul_le_mul_right ?_ hZZ
    calc 24 * Kx * W * a ^ C.P.d * eL * (dd * GLv) * (Mw ^ D.r * Mp)
        = 24 * Kx * W * a ^ C.P.d * eL * GLv * (Mw ^ D.r * Mp * dd) := by ring
      _ ≤ 24 * Kx * W * a ^ C.P.d * eL * (2 ^ (D.r + 2) * (Pr * a2)) * (Mw ^ D.r * Mp * dd) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGLR' (by positivity))
            (by positivity)
      _ = (24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL) * (W * a ^ C.P.d * Pr * a2) := by
          ring
      _ ≤ (3 * (e32 * e33)) * (W * a ^ C.P.d * Pr * a2) :=
          mul_le_mul_of_nonneg_right h24 (by positivity)
      _ = 3 * (e32 * e33) * W * Pr * (a2 * a ^ C.P.d) := by ring
      _ ≤ 3 * (e32 * e33) * W * Pr * (E ^ D.r * E ^ 2 * a ^ C.boxN D) :=
          mul_le_mul_of_nonneg_left hadle (by positivity)
      _ = (3 * (Pr * E ^ D.r) * E ^ 2) * ((e32 * e33) * a ^ C.boxN D * W) := by ring
      _ ≤ (mO * (Mw ^ D.r * Mp)) * ((e32 * e33) * a ^ C.boxN D * W) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = mO * (e32 * e33) * a ^ C.boxN D * W * (Mw ^ D.r * Mp) := by ring
  have hmO0 : 0 ≤ mO := Nat.cast_nonneg _
  have hW0le : e33 * W / (dd * GLv) ≤ W0 := hpar6
  have hstepb : 24 * Kx * W * a ^ C.P.d * eL ≤ mO * (e32 * W0 * a ^ C.boxN D) := by
    have h1 : 24 * Kx * W * a ^ C.P.d * eL ≤ mO * (e32 * e33) * a ^ C.boxN D * W / (dd * GLv) :=
      (le_div_iff₀ (mul_pos hdd0 (by linarith only [hG1]))).2 hmain
    refine h1.trans ?_
    have h2 : mO * (e32 * e33) * a ^ C.boxN D * W / (dd * GLv) =
        mO * (e32 * a ^ C.boxN D * (e33 * W / (dd * GLv))) := by
      field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hW0le (by positivity : (0 : ℝ) ≤ e32 * a ^ C.boxN D)
    have h4 := mul_le_mul_of_nonneg_left h3 hmO0
    nlinarith only [h4]
  have hMa : (C.P.M : ℝ) * a ^ C.P.d * (1 + 2 / Kx) ≤ 24 * Kx * W * a ^ C.P.d := by
    have h1 : 1 + 2 / Kx ≤ 2 := by
      have : 2 / Kx ≤ 1 := by rw [div_le_one hK0]; exact hK2
      linarith only [this]
    have h2 : (C.P.M : ℝ) * (1 + 2 / Kx) ≤ 24 * Kx * W := by
      have hM0 : (0 : ℝ) ≤ C.P.M := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left h1 hM0, hM12]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha0 C.P.d)
    nlinarith only [h3]
  have hfin := mul_le_mul_of_nonneg_right hMa heLp.le
  have hRm' : mO * (e32 * W0 * a ^ C.boxN D) ≤ mO * (2 * (C.boxRmin D w₁ w₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left hRm hmO0
  nlinarith only [hfin, hstepb, hRm']


theorem M_pow_le_lam_mul_boxRmin : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * L13 P.N (-1 / 5) ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) := by
  refine (M_pow_mul_le_lam_mul_boxRmin.and M_pow_le_lam_mul_boxRmin_numeric).mono ?_
  rintro P hP ⟨hgen, hL, hnum⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hadm
  subst hCP
  have hMp : (0 : ℝ) < (Mpair C.P.N : ℝ) := by
    unfold Mpair; exact_mod_cast Nat.ceil_pos.2 (exp_pos _)
  refine hgen C rfl D A hset w₁ hw₁ w₂ hw₂ (Mpair C.P.N) (L13 C.P.N (-1 / 5)) hMp (exp_pos _) ?_
    fun r hr => ?_
  · have h1 := hadm.2.1
    have e : w₂.2 * w₁.1 - w₁.2 * w₂.1 = w₂.2 * w₁.1 - w₂.1 * w₁.2 := by ring
    rw [e, div_le_iff₀ hMp] at h1
    exact h1
  · have h := hnum r hr
    have e1 : exp (65 * C.P.llN ^ 2) * exp (-65 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add]; norm_num
    have e2 : exp (Lambda13 (C.P.N : ℝ) / 5) * L13 C.P.N (-1 / 5) = 1 := by
      unfold L13
      rw [← exp_add]
      have : Lambda13 (C.P.N : ℝ) / 5 + -1 / 5 * Lambda13 (C.P.N : ℝ) = 0 := by ring
      rw [this, exp_zero]
    have hL0 : 0 < L13 C.P.N (-1 / 5) := exp_pos _
    calc 8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * L13 C.P.N (-1 / 5)
        = (8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * exp (65 * C.P.llN ^ 2)) *
            L13 C.P.N (-1 / 5) * exp (-65 * C.P.llN ^ 2) := by
          calc _ = 8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
                (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * L13 C.P.N (-1 / 5) *
                (exp (65 * C.P.llN ^ 2) * exp (-65 * C.P.llN ^ 2)) := by rw [e1, mul_one]
            _ = _ := by ring
      _ ≤ exp (Lambda13 (C.P.N : ℝ) / 5) * L13 C.P.N (-1 / 5) * exp (-65 * C.P.llN ^ 2) := by
          gcongr
      _ = exp (-65 * C.P.llN ^ 2) := by rw [e2]; ring

/-- **The AP data at a point of the slice** (PDF p. 36): for `c̃ ∈ U_s ∩ B̃_mid`,
`z₀ = f_{c̃}(a₁)/q` (resp. `f_{c̃}(a₁)`) is positive and within `e^{−29(ln ln N)²}` of `X_s(a₁)`
(Lemma 4.2(1)); if `q ∣ z₀` and `q ∣ m_AP` then every `w̃(z₀ + m_AP z)` vanishes (`q > y_{s,a₁}`);
otherwise `g_AP = gcd(z₀, m_AP) ≤ L_N(1/3, 4.02) ≤ min(B, y_{s,a₁}^{3/10})`, `ω(m_AP) ≤ 2 ln N`,
`m_AP ≤ Q_AP`, no divisor of `m_AP` lies in `F_bad` (`m_AP` has no divisor in `S_bad` for
AP-admissible pairs), and `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]` for `R ∈ [R_min, R_n]`
(Lemma 3.6(4)(i) and `|b₂a₁ − a₂b₁| ≥ E_q²/M_pair`). The hypotheses of Lemma 3.5(4)(a). -/
theorem ap_window_hyps_of_mem_sl_Bmid (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 →
    ∀ eL : ℝ, 0 < eL →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * eL ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) → ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        0 < C.Z0c D w₁ s c ∧
        |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
          exp (-29 * P.llN ^ 2) * C.Xs D w₁ s ∧
        ((D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
          wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0) ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
          ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
            APHyp P (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat
              (C.mAPs D w₁ w₂ s) ∧ C.mAPs D w₁ w₂ s ≤ QAP (C.tn D w₁ s).2 (C.tn D w₁ s).1 ∧
            ((∀ f ∈ P.Sbad, ¬ f ∣ Params.mAP D.anc w₁ w₂) →
              ∀ f ∈ Fbad P.N (C.tn D w₁ s).2 (C.tn D w₁ s).1, ¬ f ∣ C.mAPs D w₁ w₂ s) ∧
            APAsymp.X0 (C.Z0c D w₁ s c).toNat R (C.mAPs D w₁ w₂ s) * eL ≤
              APAsymp.H (C.mAPs D w₁ w₂ s) R ∧
            APAsymp.H (C.mAPs D w₁ w₂ s) R ≤
              APAsymp.X0 (C.Z0c D w₁ s c).toNat R (C.mAPs D w₁ w₂ s) * exp (-29 * P.llN ^ 2)) := by
  classical
  have H := f_bounds_of_mem_Bq.and (lam_bounds.and ((latBoxPrim_card_ν_tn_bounds hC).and
    ((gcd_Z0c_mAPs_le hC).and (lam_mul_boxRn_le_M_pow.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))))))
  refine H.mono ?_
  rintro P hP ⟨hfb, hls, hnu, hgcd, hup, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hcr0 eL heLp hlow' s c hc
  subst hCP
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  have hcBt : c ∈ C.Bt := by
    cases s
    · exact (Finset.mem_filter.1 (show c ∈ C.sliceO D from hcS)).1
    · exact (Finset.mem_filter.1 (show c ∈ C.sliceS D from hcS)).1
  obtain ⟨hlampos, hlamle, hqlam⟩ := hls C rfl D A hset w₁ hw₁ w₂ hw₂ hcr0
  obtain ⟨-, -, hnu3⟩ := hnu C rfl D A hset
  have hup' := hup C rfl D A hset w₁ hw₁ w₂ hw₂
  have hset' := hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  have hqpos : 0 < D.q := hqp.pos
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqpos
  obtain ⟨hFlo, hFhi⟩ := hfb C rfl hHyp c hcBt D.q hBq1 hqQ w₁ (hBqA w₁ hw₁)
  obtain ⟨hadm1, hXpos, hlogX, hyc, hy100⟩ := hnu3 w₁ (hmem w₁ hw₁) s
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hK0 : (0 : ℝ) < C.P.Kξ := by linarith only [hK2]
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  have ha0 : (0 : ℝ) < (w₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < w₁.1)
  obtain ⟨hMlo, -, -⟩ := Params.M_log hP hL
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hMpos : (0 : ℝ) < C.P.M := by
    rcases Nat.eq_zero_or_pos C.P.M with h | h
    · rw [h] at hMlo; simp at hMlo; linarith only [hMlo, hm8]
    · exact_mod_cast h
  have hMa0 : (0 : ℝ) < (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d := mul_pos hMpos (pow_pos ha0 _)
  have h1K : 1 / (C.P.Kξ : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
  have hFpos : (0 : ℝ) < (C.f c w₁.1 w₁.2 : ℝ) := by
    nlinarith only [hFlo, hMa0, h1K, mul_nonneg hMa0.le (sub_nonneg.2 h1K)]
  -- `Q_n`
  obtain ⟨Qn, hFQ, hlamQ, hQn, hXQ⟩ : ∃ Qn : ℕ, (Qn : ℤ) * C.Z0c D w₁ s c = C.f c w₁.1 w₁.2 ∧
      (Qn : ℤ) * C.lamS D w₁ w₂ s = C.lam D w₁ w₂ ∧ (Qn = D.q ∨ Qn = 1) ∧
      C.Xs D w₁ s * (Qn : ℝ) = (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d := by
    cases s
    · exact ⟨1, by simp [PolyCtx.Z0c], by simp [PolyCtx.lamS], Or.inr rfl, by simp [PolyCtx.Xs]⟩
    · refine ⟨D.q, ?_, ?_, Or.inl rfl, ?_⟩
      · have := C.sl_dvd D hcS (hmem w₁ hw₁)
        simp only [PolyCtx.Z0c, ite_true]
        exact Int.mul_ediv_cancel' this
      · simp only [PolyCtx.lamS, ite_true]
        exact Int.mul_ediv_cancel' hqlam
      · simp only [PolyCtx.Xs, ite_true]
        field_simp
  have hQpos : (0 : ℝ) < Qn := by
    rcases hQn with h | h <;> rw [h] <;> [exact_mod_cast hqpos; norm_num]
  have hQq : (Qn : ℝ) ≤ D.q := by
    rcases hQn with h | h
    · exact le_of_eq (by rw [h])
    · rw [h]; exact_mod_cast hq1
  have hZR : (C.Z0c D w₁ s c : ℝ) * Qn = (C.f c w₁.1 w₁.2 : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hFQ
    simp only [Int.cast_mul, Int.cast_natCast] at this
    linarith only [this]
  -- (1) positivity
  have hZpos : 0 < C.Z0c D w₁ s c := by
    have : (0 : ℝ) < (C.Z0c D w₁ s c : ℝ) := by
      by_contra h
      push Not at h
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hQpos.le, hZR, hFpos]
    exact_mod_cast this
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) = (C.Z0c D w₁ s c : ℝ) := by
    exact_mod_cast hz0Z
  -- (2) closeness
  have h2K : 2 / (C.P.Kξ : ℝ) ≤ exp (-29 * C.P.llN ^ 2) := by
    rw [div_le_iff₀ hK0]
    have h1 : exp (-29 * C.P.llN ^ 2) * exp (29.9 * C.P.llN ^ 2) = exp (0.9 * C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ exp (0.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (0.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hKge (exp_pos (-29 * C.P.llN ^ 2)).le]
  have hclose : |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
      exp (-29 * C.P.llN ^ 2) * C.Xs D w₁ s := by
    rw [hz0R]
    have hXs0 : 0 < C.Xs D w₁ s := hXpos
    have hFd : |(C.f c w₁.1 w₁.2 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
        2 / C.P.Kξ * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := by
      rw [abs_le]
      have e1 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) =
          C.P.M * (w₁.1 : ℝ) ^ C.P.d - 1 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
      have e2 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 + 2 / C.P.Kξ) =
          C.P.M * (w₁.1 : ℝ) ^ C.P.d + 2 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
      have h0 : 0 ≤ 1 / (C.P.Kξ : ℝ) := by positivity
      constructor <;> nlinarith only [hFlo, hFhi, e1, e2, mul_le_mul_of_nonneg_right
        (show 1 / (C.P.Kξ : ℝ) ≤ 2 / C.P.Kξ by
          rw [div_le_div_iff_of_pos_right hK0]; norm_num) hMa0.le]
    have key : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn ≤
        exp (-29 * C.P.llN ^ 2) * C.Xs D w₁ s * Qn := by
      have e : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn =
          |(C.f c w₁.1 w₁.2 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| := by
        have e1 : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn =
            |((C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s) * Qn| := by
          rw [abs_mul, abs_of_pos hQpos]
        rw [e1]
        congr 1
        rw [sub_mul, hZR, hXQ]
      rw [e]
      calc _ ≤ 2 / C.P.Kξ * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := hFd
        _ = 2 / C.P.Kξ * (C.Xs D w₁ s * Qn) := by rw [hXQ]
        _ ≤ exp (-29 * C.P.llN ^ 2) * (C.Xs D w₁ s * Qn) :=
            mul_le_mul_of_nonneg_right h2K (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right key hQpos
  -- relation of `m` and `m_O`
  have hmQ : (C.mAPs D w₁ w₂ s : ℝ) * Qn = ((C.lam D w₁ w₂).natAbs : ℝ) := by
    have h1 : ((C.lam D w₁ w₂).natAbs : ℕ) = Qn * C.mAPs D w₁ w₂ s := by
      rw [← hlamQ, Int.natAbs_mul, Int.natAbs_natCast]; rfl
    rw [h1]; push_cast; ring
  have hmQN : ((C.lam D w₁ w₂).natAbs : ℕ) = Qn * C.mAPs D w₁ w₂ s := by
    rw [← hlamQ, Int.natAbs_mul, Int.natAbs_natCast]; rfl
  have hm0 : 0 < C.mAPs D w₁ w₂ s := by
    rcases Nat.eq_zero_or_pos (C.mAPs D w₁ w₂ s) with h | h
    · rw [h] at hmQN; simp at hmQN; omega
    · exact h
  have hmle : (C.mAPs D w₁ w₂ s : ℝ) ≤ exp (1.6 * Lambda23 (C.P.N : ℝ)) := by
    have : (C.mAPs D w₁ w₂ s : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := by
      rw [← hmQ]
      have : (1 : ℝ) ≤ Qn := by
        rcases hQn with h | h
        · rw [h]; exact hq1
        · simp [h]
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) (C.mAPs D w₁ w₂ s),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.mAPs D w₁ w₂ s)) (sub_nonneg.2 this)]
    exact this.trans hlamle
  have hj : D.j < C.P.J := hNH'.1
  refine ⟨hZpos, hclose, ?_, ?_⟩
  · -- (3) vanishing
    intro hqz hqm z
    have hycap := Params.ycap_le hP hL hj
    have hyq : (C.tn D w₁ s).2 < D.q := lt_of_le_of_lt (hyc.trans hycap) hqb.1
    have hu10 : 10 ≤ (C.tn D w₁ s).1 := by
      have := le_trans (le_max_left (10 : ℝ) _) hadm1.2.2.1
      exact_mod_cast this
    refine wt_zero_of_prime_dvd hy100 hu10 hqp hyq ?_
    exact dvd_add hqz (dvd_mul_of_dvd_left hqm z)
  · intro hbad R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    have hgc := hgcd C rfl D A hset' w₁ hw₁ w₂ hw₂ hcr0 s c hcS hZpos hbad
    have hZposR : (0 : ℝ) < (C.Z0c D w₁ s c : ℝ) := by exact_mod_cast hZpos
    have he200 : exp (-29 * C.P.llN ^ 2) ≤ 1 / 200 := by
      rw [show -29 * C.P.llN ^ 2 = -(29 * C.P.llN ^ 2) by ring, exp_neg]
      have h2 : 200 ≤ exp (29 * C.P.llN ^ 2) := by
        nlinarith only [add_one_le_exp (29 * C.P.llN ^ 2), hll]
      calc (exp (29 * C.P.llN ^ 2))⁻¹ ≤ (200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 200 := by norm_num
    have hXs0 : 0 < C.Xs D w₁ s := hXpos
    have hz_half : C.Xs D w₁ s / 2 ≤ (C.Z0c D w₁ s c : ℝ) := by
      have h1 := (abs_le.1 hclose).1
      rw [hz0R] at h1
      nlinarith only [h1, mul_le_mul_of_nonneg_right he200 hXs0.le, hXs0]
    have hlogdiff : |log ((C.Z0c D w₁ s c : ℝ)) - log (C.Xs D w₁ s)| ≤ 1 / 100 := by
      have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < C.Xs D w₁ s / 2) hz_half
        (by linarith only [hXs0] : C.Xs D w₁ s / 2 ≤ C.Xs D w₁ s)
      refine h1.trans ?_
      rw [hz0R] at hclose
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < C.Xs D w₁ s / 2)]
      nlinarith only [hclose, mul_le_mul_of_nonneg_right he200 hXs0.le, hXs0]
    have hlog1 : |4 * ((C.tn D w₁ s).1 : ℝ) * (log ((C.tn D w₁ s).2 : ℝ) - κ0) -
        log ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ))| ≤ 1 := by
      rw [hz0R]
      have h1 := abs_le.1 hlogX
      have h2 := abs_le.1 hlogdiff
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    -- `Q_AP`, size, Fbad, window
    have hz13 : 13.1 * Lambda23 (C.P.N : ℝ) ≤ log ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) := by
      rw [hz0R]
      refine Params.log_Z_ge hP hL hBq1 hqQ (hBqA w₁ hw₁) ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d ≤ 2 * (C.f c w₁.1 w₁.2 : ℝ) := by
        have e : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) =
            C.P.M * (w₁.1 : ℝ) ^ C.P.d - 1 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
        nlinarith only [mul_le_mul_of_nonneg_right h1K hMa0.le, hFlo, e]
      have h2 : (C.f c w₁.1 w₁.2 : ℝ) ≤ (C.Z0c D w₁ s c : ℝ) * D.q := by
        rw [← hZR]; exact mul_le_mul_of_nonneg_left hQq hZposR.le
      nlinarith only [h1, h2]
    have hQAP := Params.m_le_QAP hP hL hadm1 hlog1 hz13 hm0 hmle
    have hNpos : (0 : ℝ) < C.P.N := by
      have h1 := hL.logN
      rcases Nat.eq_zero_or_pos C.P.N with h | h
      · rw [h] at h1; simp at h1; norm_num at h1
      · exact_mod_cast h
    have hmN : C.mAPs D w₁ w₂ s ≤ C.P.N := by
      obtain ⟨e1, -⟩ := hL.scales
      have hU := hL.U
      have h1 : (C.mAPs D w₁ w₂ s : ℝ) ≤ C.P.N := by
        refine hmle.trans ?_
        calc exp (1.6 * Lambda23 (C.P.N : ℝ)) ≤ exp (log (C.P.N : ℝ)) :=
              exp_le_exp.2 (by rw [e1]; nlinarith only [hU, hm8])
          _ = _ := exp_log hNpos
      exact_mod_cast h1
    have hom := omega_le_two_log hm0 hmN
    -- Fbad
    have hFb : (∀ f ∈ C.P.Sbad, ¬ f ∣ Params.mAP D.anc w₁ w₂) →
        ∀ f ∈ Fbad C.P.N (C.tn D w₁ s).2 (C.tn D w₁ s).1, ¬ f ∣ C.mAPs D w₁ w₂ s := by
      intro hSb f hf hfm
      have hypos : 0 < (C.tn D w₁ s).2 := lt_of_lt_of_le (by positivity) hy100
      obtain ⟨k, ℓ, hℓ, hk2, hkJ, hyg⟩ : ∃ k ℓ, ℓ ≤ C.P.Lgrid ∧ 2 ≤ k ∧ k ≤ C.P.J ∧
          (C.tn D w₁ s).2 = C.P.ygrid k ℓ := by
        cases s
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := Params.tuned_spec (P := C.P)
            (X := (C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d) (k := min (D.j + 2) C.P.J) hypos
          exact ⟨_, ℓ, h1, h2, h3, h4⟩
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := Params.tuned_spec (P := C.P)
            (X := (C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d / D.q) (k := min (D.j + 2) C.P.J) hypos
          exact ⟨_, ℓ, h1, h2, h3, h4⟩
      have hsub := Params.fbad_subset_Sbad hk2 hkJ hℓ hadm1.2.2.2.1 hyg hadm1
      -- `m ∣ m_AP`
      obtain ⟨crZ, hcr⟩ : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
        have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
          (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
        have h1 := hlatw w₁ hw₁
        have h2 := hlatw w₂ hw₂
        have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
            w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hmAP : Params.mAP D.anc w₁ w₂ = (C.lam D w₁ w₂).natAbs := by
        have hcr' : w₂.2 * w₁.1 - w₁.2 * w₂.1 = D.q * crZ := by linarith only [hcr]
        have hcr2 : (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = D.q * crZ.natAbs := by
          rw [hcr', Int.natAbs_mul, Int.natAbs_natCast]
        have hmA : Params.mAP D.anc w₁ w₂ = 3 * D.q * (∏ t : Fin D.r, D.anc.Δ t w₁) *
            ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := rfl
        have hlamN2 : (C.lam D w₁ w₂).natAbs =
            3 * (∏ t : Fin D.r, D.anc.Δ t w₁) * (D.q * crZ.natAbs) := by
          unfold PolyCtx.lam
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_prod, hcr, Int.natAbs_mul,
            Int.natAbs_natCast]
          rfl
        rw [hmA, hcr2, Nat.mul_div_cancel_left _ hqpos, hlamN2]
        ring
      have hdvd : C.mAPs D w₁ w₂ s ∣ Params.mAP D.anc w₁ w₂ := by
        rw [hmAP, hmQN]; exact Dvd.intro_left _ rfl
      exact hSb f (hsub hf) (dvd_trans hfm hdvd)
    refine ⟨⟨hadm1, hom, hgc.trans (min_le_right _ _), hlog1.trans (by norm_num)⟩, hQAP, hFb,
      ?_, ?_⟩
    · -- lower window bound
      show (((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) - (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)) *
        eL ≤ 2 * (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)
      rw [hz0R]
      refine le_of_mul_le_mul_right ?_ hQpos
      have hL0 : 0 < eL := heLp
      have hmO0 : (0 : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have e1 : ((C.Z0c D w₁ s c : ℝ) - (C.mAPs D w₁ w₂ s : ℝ) * R) * eL * Qn =
          ((C.f c w₁.1 w₁.2 : ℝ) - ((C.lam D w₁ w₂).natAbs : ℝ) * R) * eL := by
        calc _ = ((C.Z0c D w₁ s c : ℝ) * Qn - ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R) *
              eL := by ring
          _ = _ := by rw [hZR, hmQ]
      have e2 : 2 * (C.mAPs D w₁ w₂ s : ℝ) * R * Qn = 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R := by
        calc _ = 2 * ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R := by ring
          _ = _ := by rw [hmQ]
      rw [e1, e2]
      have h1 : (C.f c w₁.1 w₁.2 : ℝ) * eL ≤
          2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) :=
        (mul_le_mul_of_nonneg_right hFhi hL0.le).trans hlow'
      have h2 : (C.boxRmin D w₁ w₂ : ℝ) ≤ R := by exact_mod_cast hR1
      have h3 : 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) ≤
          2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith only [h1, h3, mul_nonneg (mul_nonneg hmO0 hR0) hL0.le]
    · -- upper window bound
      show 2 * (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ) ≤
        (((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) - (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)) *
          exp (-29 * C.P.llN ^ 2)
      rw [hz0R]
      refine le_of_mul_le_mul_right ?_ hQpos
      have hmO0 : (0 : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have e1 : ((C.Z0c D w₁ s c : ℝ) - (C.mAPs D w₁ w₂ s : ℝ) * R) *
          exp (-29 * C.P.llN ^ 2) * Qn =
          ((C.f c w₁.1 w₁.2 : ℝ) - ((C.lam D w₁ w₂).natAbs : ℝ) * R) * exp (-29 * C.P.llN ^ 2) := by
        calc _ = ((C.Z0c D w₁ s c : ℝ) * Qn - ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R) *
              exp (-29 * C.P.llN ^ 2) := by ring
          _ = _ := by rw [hZR, hmQ]
      have e2 : 2 * (C.mAPs D w₁ w₂ s : ℝ) * R * Qn = 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R := by
        calc _ = 2 * ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R := by ring
          _ = _ := by rw [hmQ]
      rw [e1, e2]
      have h2 : (R : ℝ) ≤ (C.boxRn D w₁ w₂ : ℝ) := by exact_mod_cast hR2
      have h3 : 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * R ≤
          exp (-29 * C.P.llN ^ 2) * (C.f c w₁.1 w₁.2 : ℝ) := by
        have :=
            mul_le_mul_of_nonneg_left h2
            (by positivity : (0 : ℝ) ≤ 3 * ((C.lam D w₁ w₂).natAbs : ℝ))
        calc 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * R ≤ 3 * ((C.lam D w₁ w₂).natAbs : ℝ) *
            (C.boxRn D w₁ w₂ : ℝ) := this
          _ ≤ _ := hup'
          _ ≤ _ := mul_le_mul_of_nonneg_left hFlo (exp_pos _).le
      have h4 : exp (-29 * C.P.llN ^ 2) ≤ 1 := by linarith only [he200]
      nlinarith only [h3, mul_nonneg (sub_nonneg.2 h4) (mul_nonneg hmO0 hR0)]

/-- **The AP data at a point of the slice, AP-admissible pairs** (PDF p. 36):
`ap_window_hyps_of_mem_sl_Bmid` with
`e_L = L_N(1/3, −1/5)` (`M_pow_le_lam_mul_boxRmin`) and the `S_bad` hypothesis from admissibility.
-/
theorem ap_hyps_of_mem_sl_Bmid (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ → ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        0 < C.Z0c D w₁ s c ∧
        |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
          exp (-29 * P.llN ^ 2) * C.Xs D w₁ s ∧
        ((D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
          wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0) ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
          ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
            APAsympHyp P (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat R
              (C.mAPs D w₁ w₂ s)) := by
  refine ((ap_window_hyps_of_mem_sl_Bmid hC).and (M_pow_le_lam_mul_boxRmin.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨hgen, hlow, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hadm s c hc
  subst hCP
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hset.2.2.1.2.2.1
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨h1, h2, h3, h4⟩ := hgen C rfl D A hset w₁ hw₁ w₂ hw₂ (hadm.cross_ne hE1)
    (L13 C.P.N (-1 / 5)) (exp_pos _) (hlow C rfl D A hset w₁ hw₁ w₂ hw₂ hadm) s c hc
  refine ⟨h1, h2, h3, fun hbad R hR => ?_⟩
  obtain ⟨a, b, c', d, e⟩ := h4 hbad R hR
  exact ⟨a, b, c' hadm.2.2, d, e⟩

/-! #### The one-parameter shift of `exists_Z0_q_dvd_Z0c_le` (PDF pp. 36–37)

The shift is `m · v₀`, where `F_{v₀}(X, Y) = P_anc(X, Y) (−Y)^{n+1}` (`n + 1 = d − r`): it vanishes
at the ancestors, so it preserves `U_O`, and a multiple `q v₀` (or `v₀` itself when
`q ∣ P_anc(r_q, 1)`) preserves `U_S`. -/

/-- `P_anc(a, b) = ∏_t (b*_t a − a*_t b)`. -/
def NodeData.Panc (D : NodeData) (a b : ℤ) : ℤ :=
  ∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)

/-- A count of an arithmetic progression modulo a prime: `#{m ∈ [−W, W] : q ∣ z + mK} ≤ 2W/q + 1`
when `q ∤ K`. -/
theorem count_dvd_le {q : ℕ} (hq : q.Prime) {K : ℤ} (hK : ¬ (q : ℤ) ∣ K) (z : ℤ) (W : ℕ) :
    ((((Finset.Icc (-(W : ℤ)) W).filter fun m => (q : ℤ) ∣ z + m * K).card : ℕ) : ℝ) ≤
      2 * (W : ℝ) / q + 1 := by
  classical
  set S := (Finset.Icc (-(W : ℤ)) W).filter fun m => (q : ℤ) ∣ z + m * K with hS
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set m₀ := S.min' hne with hm₀def
  have hm₀ : m₀ ∈ S := S.min'_mem hne
  have hsub : S ⊆ (Finset.range (2 * W / q + 1)).image (fun k : ℕ => m₀ + (q : ℤ) * (k : ℤ)) := by
    intro m hm
    have hle : m₀ ≤ m := S.min'_le m hm
    obtain ⟨hmI, hmd⟩ := Finset.mem_filter.1 hm
    obtain ⟨hm0I, hm0d⟩ := Finset.mem_filter.1 hm₀
    have hd : (q : ℤ) ∣ (m - m₀) * K := by
      have : (m - m₀) * K = (z + m * K) - (z + m₀ * K) := by ring
      rw [this]; exact dvd_sub hmd hm0d
    have hd2 : (q : ℤ) ∣ m - m₀ := (hpq.dvd_or_dvd hd).resolve_right hK
    obtain ⟨k, hk⟩ := hd2
    have hk0 : 0 ≤ k := by
      by_contra h
      push Not at h
      nlinarith
    rw [Finset.mem_Icc] at hmI hm0I
    have hqk : (q : ℤ) * k ≤ 2 * W := by linarith [hmI.2, hm0I.1]
    refine Finset.mem_image.2 ⟨k.toNat, Finset.mem_range.2 ?_, ?_⟩
    · have h1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      have h2 : k.toNat * q ≤ 2 * W := by
        have : ((k.toNat * q : ℕ) : ℤ) ≤ ((2 * W : ℕ) : ℤ) := by
          push_cast; rw [h1]; linarith
        exact_mod_cast this
      have := (Nat.le_div_iff_mul_le hq.pos).2 h2
      omega
    · rw [Int.toNat_of_nonneg hk0]; linarith
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have h1 : ((2 * W / q : ℕ) : ℝ) ≤ ((2 * W : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
  have h2 : ((S.card : ℕ) : ℝ) ≤ ((2 * W / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at h1 h2 ⊢
  linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- The base vector `v₀`: the coefficients of `P_anc(X, 1)(−1)^{n+1}`, i.e. `boxδ` for the
"partner" `(1, 0)` and `x = e₀`. -/
noncomputable def v0 (D : NodeData) : C.Vec :=
  C.boxδ D (1, 0) (C.boxN D) (Pi.single 0 1)

theorem Fhom_smul (m : ℤ) (δ : C.Vec) (a b : ℤ) : C.Fhom (m • δ) a b = m * C.Fhom δ a b := by
  unfold Fhom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Fhom_v0 (D : NodeData) (hn : C.d = D.r + 1 + C.boxN D) (m a b : ℤ) (hb : b ≠ 0) :
    C.Fhom (m • C.v0 D) a b = m * (D.Panc a b * (-b) ^ (C.boxN D + 1)) := by
  rw [C.Fhom_smul, v0, C.Fhom_boxδ D (1, 0) (C.boxN D) hn _ a b hb]
  have key : ∑ k : Fin (C.boxN D + 1), (Pi.single 0 1 : Fin (C.boxN D + 1) → ℤ) k *
      (a ^ (k : ℕ) * (-b) ^ (C.boxN D - (k : ℕ))) = (-b) ^ C.boxN D := by
    rw [Fintype.sum_eq_single 0 (fun k hk => by rw [Pi.single_eq_of_ne hk, zero_mul])]
    simp
  rw [key]
  simp only [NodeData.Panc, zero_mul, one_mul, zero_sub]
  ring

theorem linf_smul_v0 (D : NodeData) (m : ℤ) :
    C.linf (m • C.v0 D) ≤ m.natAbs * D.GL1 (1, 0) C.d := by
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  have hx : ∀ k, |(Pi.single 0 1 : Fin (C.boxN D + 1) → ℤ) k| ≤ ((1 : ℕ) : ℤ) := by
    intro k
    rw [Pi.single_apply]
    split_ifs <;> simp
  have h := bx_GH_abs_le D (1, 0) (C.boxN D) 1 C.d (Pi.single 0 1) hx (i : ℕ)
    (Nat.lt_succ_iff.1 i.2)
  have h2 : (((C.v0 D i).natAbs : ℕ) : ℤ) ≤ ((D.GL1 (1, 0) C.d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    have : C.v0 D i = (D.Ghat (1, 0) * NodeData.Hhat (C.boxN D) (Pi.single 0 1)).coeff (i : ℕ) :=
      rfl
    rw [this]
    simpa using h
  have h3 : (C.v0 D i).natAbs ≤ D.GL1 (1, 0) C.d := by exact_mod_cast h2
  simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ h3

/-- Membership of `m v₀` in `L_s`. -/
theorem smul_v0_mem (D : NodeData) (hn : C.d = D.r + 1 + C.boxN D)
    (hanc : ∀ t, (D.astar t).2 ≠ 0) {s : Bool} (m : ℤ)
    (hS : s = true → (D.q : ℤ) ∣ m * D.Panc D.rq 1) : m • C.v0 D ∈ C.Ls D s := by
  refine (C.mem_Ls).2 ⟨fun t => ?_, fun hs => ?_⟩
  · rw [C.Fhom_v0 D hn m _ _ (hanc t)]
    have : D.Panc (D.astar t).1 (D.astar t).2 = 0 := by
      unfold NodeData.Panc
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
    rw [this]; ring
  · rw [C.Fhom_v0 D hn m _ _ one_ne_zero]
    have h := hS hs
    have : m * (D.Panc (D.rq : ℤ) 1 * (-1) ^ (C.boxN D + 1)) =
        (m * D.Panc D.rq 1) * (-1) ^ (C.boxN D + 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h _

theorem Z0c_shift_S (D : NodeData) (w : ℤ × ℤ) (c δ : C.Vec) (K : ℤ) (hq0 : (D.q : ℤ) ≠ 0)
    (hF : (D.q : ℤ) * K = 3 * C.Fhom δ w.1 w.2) (hc : (D.q : ℤ) ∣ C.f c w.1 w.2) :
    C.Z0c D w true (c + δ) = C.Z0c D w true c + K := by
  unfold Z0c
  rw [ite_eq_left rfl, ite_eq_left rfl]
  obtain ⟨z, hz⟩ := hc
  rw [C.bx_f_add, ← hF, hz, ← mul_add, Int.mul_ediv_cancel_left _ hq0,
    Int.mul_ediv_cancel_left _ hq0]

theorem Z0c_shift_O (D : NodeData) (w : ℤ × ℤ) (c δ : C.Vec) (K : ℤ)
    (hF : K = 3 * C.Fhom δ w.1 w.2) :
    C.Z0c D w false (c + δ) = C.Z0c D w false c + K := by
  unfold Z0c
  rw [ite_eq_right (by simp), ite_eq_right (by simp), C.bx_f_add, hF]

/-- `W₀′ = ⌊e^{−32(ln ln N)²} W / ((d+1) Λ₀ q (1 + ‖P_anc‖₁))⌋`. -/
noncomputable def badW0 (D : NodeData) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
    (((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ)))⌋₊

theorem not_dvd_three (hP : C.P.Spec) (hL : LargeN C.P.N) {q : ℕ} (hBq : C.P.B < q) :
    ¬ q ∣ 3 := by
  intro h
  have h1 := Nat.le_of_dvd (by norm_num) h
  have h2 := Params.B_ge hP hL
  have h4 : (4 : ℕ) ≤ 2 ^ 100 := by norm_num
  omega

end PolyCtx

/-- **Arithmetic of the one-parameter shift** (PDF p. 36): `W₀′ ≥ L_N(2/3, 6.8)`, so
`1/(2W₀′+1)`, `1/q ≤ L_N(1/3,−5)/2`, `ε_lip ≤ 1/16`; and `E_q < q` (Lemma 2.8). -/
theorem badW0_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A →
      1 ≤ C.badW0 D ∧ 2 ≤ L13 P.N (-5) * (2 * (C.badW0 D : ℝ) + 1) ∧
      2 ≤ L13 P.N (-5) * (D.q : ℝ) ∧
      ((P.d : ℝ) + 1) * P.Λ0 * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) / P.W ≤ 1 / 16 ∧
      8 * (D.q * C.badW0 D * D.GL1 (1, 0) C.d) ≤ P.W ∧ (P.Efun D.q : ℤ) < D.q := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, -⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  have hW := Params.W_ge hP hL
  obtain ⟨hBl, -, hB0⟩ := Params.B_log hP hL
  have hEle := Params.E_le hP hL hBq1 hqQ
  have hΛh := abs_le.1 hP.Λ13h_near
  have hU := hL.U
  have hl := hL.lam
  have hll : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hL.lamloglog
  have hll0 : (105 : ℝ) ≤ C.P.llN := hL.loglog
  set Lb := Lambda23 (C.P.N : ℝ) with hLbdef
  set Lm := Lambda13 (C.P.N : ℝ) with hLmdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hLmLb : 10 ^ 6 * Lm ≤ Lb := by rw [e2]; nlinarith
  have hLb0 : 0 ≤ Lb := by linarith
  have hll32 : 32 * C.P.llN ^ 2 ≤ 0.001 * Lb := by
    have : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith
    nlinarith
  -- `1 + ‖P_anc‖₁`
  have hbox := (C.ev_anc_facts hP hL hNH').2.2
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hGL := D.GL1_le (1, 0) C.d (by omega)
  have h10 : (|((1, 0) : ℤ × ℤ).2| + |((1, 0) : ℤ × ℤ).1|) = 1 := by norm_num
  rw [h10, mul_one] at hGL
  have hprodZ : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) ≤
      ∏ t : Fin D.r, 2 * (D.astar t).1 :=
    Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 0) (by norm_num) (fun i => i.elim0)
    (fun i => i.elim0)
  have hheq : (∏ s : Fin (D.r + 0), 2 * (Fin.append D.astar (fun i : Fin 0 => i.elim0) s).1 : ℤ) =
      ∏ t : Fin D.r, 2 * (D.astar t).1 := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left]
  rw [hheq] at hprodev
  have hGLint : ((D.GL1 (1, 0) C.d : ℕ) : ℤ) ≤ 1 + ∏ t : Fin D.r, 2 * (D.astar t).1 := by
    linarith
  have hGLr : (D.GL1 (1, 0) C.d : ℝ) ≤ 1 + L23 C.P.N 0.75 := by
    have h1 : (((D.GL1 (1, 0) C.d : ℕ) : ℤ) : ℝ) ≤
        1 + (((∏ t : Fin D.r, 2 * (D.astar t).1 : ℤ)) : ℝ) := by
      exact_mod_cast hGLint
    have h2 : (((D.GL1 (1, 0) C.d : ℕ) : ℤ) : ℝ) = ((D.GL1 (1, 0) C.d : ℕ) : ℝ) := by simp
    linarith
  have hexp1 : (1 : ℝ) ≤ exp (0.75 * Lb) := one_le_exp (by linarith)
  have hG2 : (D.GL1 (1, 0) C.d : ℝ) ≤ 2 * exp (0.75 * Lb) := by
    have : L23 C.P.N 0.75 = exp (0.75 * Lb) := rfl
    linarith
  have hG1 : (1 : ℝ) ≤ (D.GL1 (1, 0) C.d : ℝ) := by
    have : 1 ≤ D.GL1 (1, 0) C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  -- `Λ₀`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith [hΛh.1]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith
    exact_mod_cast this
  have hΛ0le : (C.P.Λ0 : ℝ) ≤ 33 * Lm := by
    have h0q : (0 : ℚ) ≤ 32 * C.P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((C.P.Λ13h : ℚ) : ℝ) := by linarith [hΛh.1]
      have h4 : (0 : ℚ) ≤ C.P.Λ13h := by exact_mod_cast h3
      linarith
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (C.P.Λ0 : ℝ) ≤ 32 * ((C.P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith [hΛh.2]
  -- `q`
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqp.one_lt.le
  have hqle : (D.q : ℝ) ≤ exp (0.3344 * Lb) := by
    have hlq : log (D.q : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
    calc (D.q : ℝ) = exp (log (D.q : ℝ)) := (exp_log hq0).symm
      _ ≤ exp (0.3344 * Lb) := exp_le_exp.2 (by linarith)
  have hBq : (C.P.B : ℝ) < D.q := by exact_mod_cast hBq1
  have hBge : exp (18 * Lm - 20) ≤ (C.P.B : ℝ) := by
    calc exp (18 * Lm - 20) ≤ exp (log (C.P.B : ℝ)) := exp_le_exp.2 hBl
      _ = _ := exp_log hB0
  -- the denominator
  set den := ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ)) with hden
  have hden0 : 0 < den := by
    rw [hden]
    exact mul_pos (mul_pos (by positivity) (by linarith)) (mul_pos hq0 (by linarith))
  have h66 : 66 * Lb ≤ exp (0.01 * Lb) := by
    have := mul_le_exp_aux (A := 6600) (t := 0.01 * Lb) (by norm_num) (by linarith)
    linarith
  have hdenle : den ≤ exp (1.1 * Lb) := by
    have h1 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 33 * Lb := by
      have e : ((C.P.d : ℝ) + 1) ≤ U := by linarith
      calc ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ U * (33 * Lm) :=
            mul_le_mul e hΛ0le (by positivity) (by linarith)
        _ = 33 * Lb := by rw [e2]; ring
    have h2 : (D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ) ≤ exp (0.3344 * Lb) * (2 * exp (0.75 * Lb)) :=
      mul_le_mul hqle hG2 (by linarith) (exp_pos _).le
    calc den ≤ (33 * Lb) * (exp (0.3344 * Lb) * (2 * exp (0.75 * Lb))) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = (66 * Lb) * (exp (0.3344 * Lb) * exp (0.75 * Lb)) := by ring
      _ ≤ exp (0.01 * Lb) * (exp (0.3344 * Lb) * exp (0.75 * Lb)) :=
          mul_le_mul_of_nonneg_right h66 (by positivity)
      _ = exp (1.0944 * Lb) := by rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ exp (1.1 * Lb) := exp_le_exp.2 (by linarith)
  have hnumge : exp (7.994 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have hs : exp (-0.001 * Lb) ≤ exp (-32 * C.P.llN ^ 2) := exp_le_exp.2 (by linarith)
    calc exp (7.994 * Lb) = exp (-0.001 * Lb) * exp (7.995 * Lb) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hs hW (exp_pos _).le (exp_pos _).le
  have hx : exp (6.894 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den := by
    rw [le_div_iff₀ hden0]
    calc exp (6.894 * Lb) * den ≤ exp (6.894 * Lb) * exp (1.1 * Lb) :=
          mul_le_mul_of_nonneg_left hdenle (exp_pos _).le
      _ = exp (7.994 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := hnumge
  have hW0 : exp (6.8 * Lb) ≤ (C.badW0 D : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den)
    have h2 : exp (6.8 * Lb) + 1 ≤ exp (6.894 * Lb) := by
      have e1 : exp (6.894 * Lb) = exp (6.8 * Lb) * exp (0.094 * Lb) := by
        rw [← exp_add]; congr 1; ring
      have e2' : 2 ≤ exp (0.094 * Lb) := by
        have := add_one_le_exp (0.094 * Lb); linarith
      have e3 : 1 ≤ exp (6.8 * Lb) := one_le_exp (by linarith)
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2' (exp_pos (6.8 * Lb)).le
      linarith only [this, e3]
    have : (C.badW0 D : ℝ) = (⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den⌋₊ : ℕ) := rfl
    rw [this]
    linarith
  have hfl : (C.badW0 D : ℝ) * den ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.badW0 D : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den :=
      Nat.floor_le (div_nonneg (by positivity) hden0.le)
    rwa [le_div_iff₀ hden0] at h1
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have h16 : exp (-32 * C.P.llN ^ 2) ≤ 1 / 16 := by
    have h1 := add_one_le_exp (32 * C.P.llN ^ 2)
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add]; simp
    have h3 : (16 : ℝ) ≤ exp (32 * C.P.llN ^ 2) := by nlinarith only [h1, hll0]
    have h4 := exp_pos (-32 * C.P.llN ^ 2)
    nlinarith only [h2, h3, h4, mul_nonneg (sub_nonneg.2 h3) h4.le]
  have hcast : ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) =
      (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) := by push_cast; ring
  have hprod : ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) =
      (C.badW0 D : ℝ) * den := by rw [hcast, hden]; ring
  have hexpLm : exp (-5 * Lm) * exp (6.8 * Lb) ≥ 1 := by
    rw [← exp_add]; exact one_le_exp (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ C.badW0 D := le_trans (one_le_exp (by linarith)) hW0
    exact_mod_cast this
  · have hL5 : L13 C.P.N (-5) = exp (-5 * Lm) := rfl
    rw [hL5]
    have := mul_le_mul_of_nonneg_left hW0 (exp_pos (-5 * Lm)).le
    nlinarith only [this, hexpLm, exp_pos (-5 * Lm)]
  · have hL5 : L13 C.P.N (-5) = exp (-5 * Lm) := rfl
    rw [hL5]
    have h1 : exp (18 * Lm - 20) ≤ (D.q : ℝ) := le_trans hBge hBq.le
    have h2 : exp (-5 * Lm) * exp (18 * Lm - 20) = exp (13 * Lm - 20) := by
      rw [← exp_add]; congr 1; ring
    have h3 : 2 ≤ exp (13 * Lm - 20) := by
      have := add_one_le_exp (13 * Lm - 20); linarith
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-5 * Lm)).le
    linarith
  · rw [hprod, div_le_iff₀ hWpos]
    nlinarith only [hfl, mul_le_mul_of_nonneg_right h16 hWpos.le]
  · have h1 : (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) ≤ (C.badW0 D : ℝ) * den := by
      have hd1' : (1 : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
        have h0d : (0 : ℝ) ≤ C.P.d := by positivity
        nlinarith only [hΛ0one, h0d, mul_nonneg h0d (by linarith only [hΛ0one] : (0 : ℝ) ≤ C.P.Λ0)]
      have h0 : (0 : ℝ) ≤ (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) := by positivity
      have : (C.badW0 D : ℝ) * den =
          ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ)) := by
        rw [hden]; ring
      rw [this]
      nlinarith only [mul_le_mul_of_nonneg_right hd1' h0, h0]
    have h2 : (8 : ℝ) * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) ≤ C.P.W := by
      rw [hcast]
      have : exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) ≤ 1 / 16 * C.P.W :=
        mul_le_mul_of_nonneg_right h16 hWpos.le
      linarith
    exact_mod_cast h2
  · have hL69 : (2 : ℝ) ≤ L13 C.P.N 6.9 := by
      have : L13 C.P.N 6.9 = exp (6.9 * Lm) := rfl
      rw [this]
      have := add_one_le_exp (6.9 * Lm); linarith
    have h1 : (C.P.Efun D.q : ℝ) ≤ D.q / 2 := by
      refine hEle.trans ?_
      exact div_le_div_of_nonneg_left hq0.le (by norm_num) hL69
    have h2 : (C.P.Efun D.q : ℝ) < D.q := by linarith
    exact_mod_cast h2

open Classical in
/-- **`P₀(q² ∣ f(a₁) | U_S)` and `P₀(q ∣ f(a₁) | U_O)` are small** (PDF pp. 36–37): outside a
set `E_q ⊆ A_clean` of size `≤ 1` (the `a` with `q² ∣ Δ_{t₀}(a)`), shifting `f_{c̃}` by
`3 q^{1−s} P_anc(X,Y) w₀ Y^{d−r}` (`|w₀| ≤ W₀′`, preserves `U_s`, `ε_lip ≤ 1/16`), Lemma
4.2(3)(a),(4) give `P₀(q ∣ z₀) ≤ e^{1/16}(B^{-1}·… + L_N(1/3,−5)) ≤ 3 L_N(1/3,−5)`. -/
theorem exists_Z0_q_dvd_Z0c_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A \ Eq, ∀ s : Bool,
      C.Z0 ((C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ≤
        3 * L13 P.N (-5) * C.Z0 (C.sl D s) := by
  classical
  refine (E0_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and (badW0_bounds.and
    box_shift_numeric))).mono ?_
  rintro P hP ⟨hmix, htail, hbp, hL, -, -, -, -, -⟩ C hCP D A hset
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hW1, hWL, hqL, hlipb, h8, hEq⟩ := hbp C rfl D A hset'
  have hpq : Prime (D.q : ℤ) := Nat.prime_iff_prime_int.1 hqp
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hq0' : (0 : ℤ) < D.q := by exact_mod_cast hqp.pos
  have hq3 : ¬ (D.q : ℤ) ∣ 3 := by
    intro h
    exact C.not_dvd_three hP hL hBq (by exact_mod_cast h)
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.1 ≤ C.P.Efun D.q ∧
      4 * w.2 ≤ C.P.Efun D.q ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hB : w ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 h.1).1).1
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB
    have hE1 := C.ev_Efun_pos hP hL hBq hqQ
    exact ⟨by omega, by omega, b2, b4, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  have hbq : ∀ w ∈ A, ¬ (D.q : ℤ) ∣ w.2 := by
    intro w hw h
    obtain ⟨-, hb1, -, hb4, -⟩ := hcoord w hw
    have := Int.le_of_dvd (by omega) h
    omega
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  -- `q ∣ Δ_t(a)` depends only on the lattice
  have hΔq : ∀ w ∈ A, ∀ t, ((D.q : ℤ) ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 ↔
      (D.q : ℤ) ∣ (D.astar t).2 * D.rq - (D.astar t).1) := by
    intro w hw t
    have e : (D.astar t).2 * w.1 - (D.astar t).1 * w.2 =
        (D.astar t).2 * (w.1 - (D.rq : ℤ) * w.2) + w.2 *
            ((D.astar t).2 * D.rq - (D.astar t).1) := by
      ring
    rw [e]
    constructor
    · intro h
      have h2 : (D.q : ℤ) ∣ w.2 * ((D.astar t).2 * D.rq - (D.astar t).1) := by
        have := dvd_sub h (dvd_mul_of_dvd_right (hlatw w hw) ((D.astar t).2))
        simpa using this
      exact (hpq.dvd_or_dvd h2).resolve_left (hbq w hw)
    · intro h
      exact dvd_add (dvd_mul_of_dvd_right (hlatw w hw) _) (dvd_mul_of_dvd_right h _)
  -- at most one ancestor index with `q ∣ Δ_t(a)`
  have huniq : ∀ w ∈ A, ∀ t t' : Fin D.r,
      (D.q : ℤ) ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 →
      (D.q : ℤ) ∣ (D.astar t').2 * w.1 - (D.astar t').1 * w.2 → t = t' := by
    intro w hw t t' h h'
    by_contra hne
    have hg := (hcoord w hw).2.2.2.2
    have d1 : D.q ∣ D.anc.Δ t w := Int.natCast_dvd.1 h
    have d2 : D.q ∣ D.anc.Δ t' w := Int.natCast_dvd.1 h'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnq (D.anc.dvd_Ranc_aux hg hlt hqp d1 d2)
    · exact hnq (D.anc.dvd_Ranc_aux hg hlt hqp d2 d1)
  -- the exceptional set `E_q`
  refine ⟨A.filter fun w => ∃ t : Fin D.r,
      (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2, Finset.filter_subset _ _, ?_, ?_⟩
  · refine Finset.card_le_one.2 fun w hw w' hw' => ?_
    obtain ⟨hwA, t, ht⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', t', ht'⟩ := Finset.mem_filter.1 hw'
    have hq2 : (D.q : ℤ) ∣ (D.q : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
    have h1 : (D.q : ℤ) ∣ (D.astar t).2 * w'.1 - (D.astar t).1 * w'.2 :=
      (hΔq w' hwA' t).2 ((hΔq w hwA t).1 (dvd_trans hq2 ht))
    have htt := huniq w' hwA' t t' h1 (dvd_trans hq2 ht')
    subst htt
    set X := (D.astar t).2 * w.1 - (D.astar t).1 * w.2 with hX
    set X' := (D.astar t).2 * w'.1 - (D.astar t).1 * w'.2 with hX'
    set Dd := w.1 * w'.2 - w'.1 * w.2 with hDd
    have ea : (D.astar t).1 * Dd = w'.1 * X - w.1 * X' := by rw [hX, hX', hDd]; ring
    have eb : (D.astar t).2 * Dd = w'.2 * X - w.2 * X' := by rw [hX, hX', hDd]; ring
    have da : (D.q : ℤ) ^ 2 ∣ (D.astar t).1 * Dd := by
      rw [ea]; exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right ht' _)
    have db : (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * Dd := by
      rw [eb]; exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right ht' _)
    have hcopt : IsCoprime (D.astar t).1 (D.astar t).2 :=
      Int.isCoprime_iff_gcd_eq_one.2 (hall t).2.2.2.1
    obtain ⟨u, v, huv⟩ := hcopt
    have dD : (D.q : ℤ) ^ 2 ∣ Dd := by
      have : Dd = u * ((D.astar t).1 * Dd) + v * ((D.astar t).2 * Dd) := by
        linear_combination (-Dd) * huv
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)
    obtain ⟨a1, b1, a1E, b1E, g1⟩ := hcoord w hwA
    obtain ⟨a2, b2, a2E, b2E, g2⟩ := hcoord w' hwA'
    have hE0 : (0 : ℤ) ≤ C.P.Efun D.q := by positivity
    have hEE : (C.P.Efun D.q : ℤ) * C.P.Efun D.q < (D.q : ℤ) ^ 2 := by
      have := hEq
      nlinarith only [this, hE0]
    have p1 : 4 * (w.1 * w'.2) ≤ (C.P.Efun D.q : ℤ) * C.P.Efun D.q := by
      nlinarith only [mul_nonneg (sub_nonneg.2 a1E) (by linarith only [b2] : (0 : ℤ) ≤ 4 * w'.2),
        mul_nonneg (sub_nonneg.2 b2E) hE0]
    have p2 : 4 * (w'.1 * w.2) ≤ (C.P.Efun D.q : ℤ) * C.P.Efun D.q := by
      nlinarith only [mul_nonneg (sub_nonneg.2 a2E) (by linarith only [b1] : (0 : ℤ) ≤ 4 * w.2),
        mul_nonneg (sub_nonneg.2 b1E) hE0]
    have p3 : 0 ≤ w.1 * w'.2 := mul_nonneg (by omega) (by omega)
    have p4 : 0 ≤ w'.1 * w.2 := mul_nonneg (by omega) (by omega)
    have habs : |Dd| < (D.q : ℤ) ^ 2 := by
      rw [abs_lt]; constructor <;> rw [hDd] <;> linarith only [p1, p2, p3, p4, hEE]
    have hD0 : Dd = 0 := Int.eq_zero_of_abs_lt_dvd dD habs
    have heq : w.1 * w'.2 = w'.1 * w.2 := by rw [hDd] at hD0; linarith only [hD0]
    have hc1 : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 g1
    have hc2 : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 g2
    have k1 : w.1 ∣ w'.1 := hc1.dvd_of_dvd_mul_right ⟨w'.2, by rw [← heq]⟩
    have k2 : w'.1 ∣ w.1 := hc2.dvd_of_dvd_mul_right ⟨w.2, by rw [heq]⟩
    have ha : w.1 = w'.1 := Int.dvd_antisymm (by omega) (by omega) k1 k2
    have hb : w.2 = w'.2 := by
      rw [← ha] at heq
      have : w.1 * (w'.2 - w.2) = 0 := by linarith only [heq]
      rcases mul_eq_zero.1 this with h | h
      · omega
      · linarith only [h]
    exact Prod.ext ha hb
  · intro w hw s
    obtain ⟨hwA, hwE⟩ := Finset.mem_sdiff.1 hw
    have hwE' : ∀ t, ¬ (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 :=
      fun t h => hwE (Finset.mem_filter.2 ⟨hwA, t, h⟩)
    have hb0 : w.2 ≠ 0 := by have := (hcoord w hwA).2.1; omega
    have hbpow : ¬ (D.q : ℤ) ∣ (-w.2) ^ (C.boxN D + 1) := by
      intro h
      exact hbq w hwA ((dvd_neg).1 (hpq.dvd_of_dvd_pow h))
    have hZnn : 0 ≤ 3 * L13 C.P.N (-5) * C.Z0 (C.sl D s) :=
      mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) (C.Z0_nonneg _)
    -- the generic one-parameter shift argument
    have core : ∀ μ K₁ : ℤ, μ.natAbs ≤ D.q → (∀ m : ℤ, (μ * m) • C.v0 D ∈ C.Ls D s) →
        ¬ (D.q : ℤ) ∣ K₁ →
        (∀ c ∈ C.sl D s, ∀ m : ℤ,
          C.Z0c D w s (c + (μ * m) • C.v0 D) = C.Z0c D w s c + m * K₁) →
        C.Z0 ((C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ≤
          3 * L13 C.P.N (-5) * C.Z0 (C.sl D s) := by
      intro μ K₁ hμ hLs hK hrel
      obtain ⟨hZpos, -, htlinf⟩ := htail C rfl D A hset' s
      have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
        cases s
        · rw [PolyCtx.sl_false]; exact hneO
        · rw [PolyCtx.sl_true]; exact hneS
      obtain ⟨cstar, hcstar⟩ := hne
      have hcsS : cstar ∈ C.sl D s := (Finset.mem_inter.1 hcstar).1
      have hsleq := C.sl_eq_filter D hqp (C.not_dvd_three hP hL hBq) s hcsS
      have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
      have htl' : C.Z0 (((C.Bt.filter fun c => c - cstar ∈ C.Ls D s)).filter
          fun c => 8 * C.linf c > 5 * C.P.W) ≤
          L13 C.P.N (-5) * C.Z0 (C.Bt.filter fun c => c - cstar ∈ C.Ls D s) := by
        rw [← hsleq]; exact htlinf
      set W' := C.badW0 D with hW'
      set G := D.GL1 (1, 0) C.d with hG
      have hG1 : 1 ≤ G := by rw [hG]; unfold NodeData.GL1; omega
      have hsupp : ∀ x ∈ boxZ 0 W',
          (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) x ∈ C.Ls D s ∧
            C.linf ((fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) x) ≤ D.q * W' * G := by
        intro x hx
        refine ⟨hLs (x 0), ?_⟩
        have hx0 : |x 0| ≤ (W' : ℤ) := abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx 0))
        have hx0' : (x 0).natAbs ≤ W' := by
          have : (((x 0).natAbs : ℕ) : ℤ) ≤ (W' : ℤ) := by rw [Int.natCast_natAbs]; exact hx0
          exact_mod_cast this
        calc C.linf ((μ * x 0) • C.v0 D) ≤ (μ * x 0).natAbs * G := C.linf_smul_v0 D _
          _ ≤ D.q * W' * G := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul hμ hx0'
      have hΔ1 : 1 ≤ D.q * W' * G := Nat.mul_pos (Nat.mul_pos hqp.pos hW1) hG1
      have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * W' * G : ℕ) : ℝ) / C.P.W ≤ 1 / 2 := by
        linarith only [hlipb]
      set S := (C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c with hSdef
      set Φ : C.Vec → ℝ := fun c => if c ∈ S then 1 else 0 with hΦdef
      have hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x
        simp only [hΦdef]
        split_ifs <;> norm_num
      have key := hmix C rfl hHyp cstar (C.Ls D s) (L13 C.P.N (-5)) (D.q * W' * G) 0 W'
        (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) hε5 htl' hsupp hΔ1 h8 hlip Φ hΦ
      rw [← hsleq] at key
      obtain ⟨hlo, -⟩ := key
      set X : ℝ := 1 / (D.q : ℝ) + 1 / (2 * (W' : ℝ) + 1) with hXdef
      have hqR : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
      have hWR : (0 : ℝ) < 2 * (W' : ℝ) + 1 := by positivity
      -- the pointwise bound on the box average
      have hpt : ∀ c ∈ C.sl D s, C.boxAvg 0 W' (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D)
          Φ c ≤ X := by
        intro c hc
        unfold PolyCtx.boxAvg
        beta_reduce
        have hp1 : (2 * (W' : ℝ) + 1) ^ (0 + 1) = 2 * (W' : ℝ) + 1 := by norm_num
        rw [hp1, div_le_iff₀ hWR]
        have h1 : ∑ x ∈ boxZ 0 W', Φ (c + (μ * x 0) • C.v0 D) ≤
            ∑ x ∈ boxZ 0 W',
              (fun m : ℤ => if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) (x 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [hΦdef]
          by_cases h1 : c + (μ * x 0) • C.v0 D ∈ S
          · have h2 : (D.q : ℤ) ∣ C.Z0c D w s c + x 0 * K₁ := by
              have := (Finset.mem_filter.1 h1).2
              rwa [hrel c hc (x 0)] at this
            rw [ite_eq_left h1, ite_eq_left h2]
          · rw [ite_eq_right h1]
            split_ifs <;> norm_num
        have h2 : ∑ x ∈ boxZ 0 W',
              (fun m : ℤ => if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) (x 0) =
            ∑ m ∈ Finset.Icc (-(W' : ℤ)) W',
              (if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) := by
          unfold boxZ LinearFormSum.box
          refine Finset.sum_nbij' (fun x => x 0) (fun m => fun _ => m) ?_ ?_ ?_ ?_ ?_
          · intro x hx
            exact Fintype.mem_piFinset.1 hx 0
          · intro m hm
            exact Fintype.mem_piFinset.2 fun _ => hm
          · intro x _
            funext k
            have hk : k = 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_zero]; omega)
            rw [hk]
          · intro m _
            rfl
          · intro x _
            rfl
        have h3 : ∑ m ∈ Finset.Icc (-(W' : ℤ)) W',
              (if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) =
            ((((Finset.Icc (-(W' : ℤ)) W').filter fun m =>
              (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁).card : ℕ) : ℝ) := by
          rw [Finset.sum_boole]
        have h4 := count_dvd_le hqp hK (C.Z0c D w s c) W'
        have h5 : X * (2 * (W' : ℝ) + 1) = (2 * (W' : ℝ) + 1) / D.q + 1 := by
          rw [hXdef]; field_simp
        have h6 : 2 * (W' : ℝ) / D.q ≤ (2 * (W' : ℝ) + 1) / D.q :=
          div_le_div_of_nonneg_right (by linarith only []) hqR.le
        rw [h5]
        linarith only [h1, h2, h3, h4, h6]
      have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
      have hUB : C.E0 (C.sl D s) (C.boxAvg 0 W'
          (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) Φ) ≤ X := by
        have := C.E0_mono (U := C.sl D s) (ψ := fun _ => X) hpt
        rwa [C.E0_const hZ] at this
      have hEΦ : C.E0 (C.sl D s) Φ = C.Z0 S / C.Z0 (C.sl D s) := by
        rw [hΦdef, C.E0_ind]
        unfold PolyCtx.P0
        rw [Finset.inter_eq_right.2 (show S ⊆ C.sl D s from Finset.filter_subset _ _)]
      -- numerics
      set ε := ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * W' * G : ℕ) : ℝ) / C.P.W with hεdef
      have hε0 : 0 ≤ ε := by
        rw [hεdef]
        have hW0 : (0 : ℝ) ≤ C.P.W := Nat.cast_nonneg _
        positivity
      have hX : X ≤ L13 C.P.N (-5) := by
        rw [hXdef]
        have e1 : 1 / (D.q : ℝ) ≤ L13 C.P.N (-5) / 2 := by
          rw [div_le_div_iff₀ hqR (by norm_num)]; linarith only [hqL]
        have e2 : 1 / (2 * (W' : ℝ) + 1) ≤ L13 C.P.N (-5) / 2 := by
          rw [div_le_div_iff₀ hWR (by norm_num)]; linarith only [hWL]
        linarith only [e1, e2]
      have hE0 : 0 ≤ C.E0 (C.sl D s) Φ := C.E0_nonneg fun c _ => (hΦ c).1
      have hexp : exp ε ≤ 9 / 8 := by
        have := exp_le_one_add_two hε0 (by linarith only [hlip])
        linarith only [this, hlipb]
      have hlo' : exp (-ε) * C.E0 (C.sl D s) Φ ≤ 2 * L13 C.P.N (-5) := by
        linarith only [hlo, hUB, hX, hε5]
      have hEbound : C.E0 (C.sl D s) Φ ≤ 3 * L13 C.P.N (-5) := by
        have h1 : C.E0 (C.sl D s) Φ = exp ε * (exp (-ε) * C.E0 (C.sl D s) Φ) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        rw [h1]
        calc exp ε * (exp (-ε) * C.E0 (C.sl D s) Φ) ≤ 9 / 8 * (2 * L13 C.P.N (-5)) :=
              mul_le_mul hexp hlo' (mul_nonneg (exp_pos _).le hE0) (by norm_num)
          _ ≤ 3 * L13 C.P.N (-5) := by linarith only [hε5]
      rw [hEΦ, div_le_iff₀ hZpos] at hEbound
      exact hEbound
    -- the three cases
    by_cases hPa : (D.q : ℤ) ∣ D.Panc w.1 w.2
    · obtain ⟨t₀, -, ht₀⟩ := (hpq.dvd_finsetProd_iff (S := Finset.univ)
        (fun t : Fin D.r => (D.astar t).2 * w.1 - (D.astar t).1 * w.2)).1 hPa
      cases s
      · -- `U_O`: `q ∣ f(a)` is impossible
        have hempty : (C.sl D false).filter (fun c => (D.q : ℤ) ∣ C.Z0c D w false c) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun c hc hdvd => ?_
          have hdvd' : (D.q : ℤ) ∣ C.f c w.1 w.2 := by
            unfold PolyCtx.Z0c at hdvd
            rwa [ite_eq_right (by simp)] at hdvd
          have hcop : IsCoprime w.1 w.2 :=
            Int.isCoprime_iff_gcd_eq_one.2 (hcoord w hwA).2.2.2.2
          have h1 := C.f_dvd_anc c hcop hdvd' ht₀
          rw [C.sl_false] at hc
          have hyO := (Finset.mem_filter.1 hc).2 t₀
          rw [hyO] at h1
          exact (hall t₀).2.2.2.2.2.2.2.2.2 (Int.natCast_dvd_natCast.1 h1)
        have hZe : C.Z0 ∅ = 0 := by unfold PolyCtx.Z0; simp
        rw [hempty, hZe]
        exact hZnn
      · -- `U_S`, `q ∣ P_anc(a)`: shift by `v₀` itself
        have hrest : ¬ (D.q : ℤ) ∣ ∏ t ∈ Finset.univ.erase t₀,
            ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) := by
          intro h
          obtain ⟨t, ht, hdt⟩ := (hpq.dvd_finsetProd_iff (S := Finset.univ.erase t₀)
            (fun t : Fin D.r => (D.astar t).2 * w.1 - (D.astar t).1 * w.2)).1 h
          exact (Finset.ne_of_mem_erase ht) (huniq w hwA t t₀ hdt ht₀)
        have hsplit : D.Panc w.1 w.2 = ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
            ∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) := by
          unfold NodeData.Panc
          exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)).symm
        set κ := D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1) with hκ
        have hqκ : (D.q : ℤ) ∣ κ := dvd_mul_of_dvd_left hPa _
        obtain ⟨κ'', hκ''⟩ := hqκ
        have hK : ¬ (D.q : ℤ) ∣ 3 * κ'' := by
          intro h
          have h1 : (D.q : ℤ) ∣ κ'' := (hpq.dvd_or_dvd h).resolve_left hq3
          have h2 : (D.q : ℤ) ^ 2 ∣ κ := by
            rw [hκ'', pow_two]; exact mul_dvd_mul_left _ h1
          have h3 : (D.q : ℤ) ^ 2 ∣ ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
              ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                (-w.2) ^ (C.boxN D + 1)) := by
            have : κ = ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
                ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                  (-w.2) ^ (C.boxN D + 1)) := by rw [hκ, hsplit]; ring
            rw [← this]; exact h2
          have hcopR : IsCoprime ((D.q : ℤ) ^ 2)
              ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                (-w.2) ^ (C.boxN D + 1)) := by
            refine IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpq).2 ?_)
            intro h
            rcases hpq.dvd_or_dvd h with h | h
            · exact hrest h
            · exact hbpow h
          exact hwE' t₀ (hcopR.dvd_of_dvd_mul_right h3)
        have hPrq : (D.q : ℤ) ∣ D.Panc D.rq 1 := by
          have h1 : (D.q : ℤ) ∣ (D.astar t₀).2 * D.rq - (D.astar t₀).1 * 1 := by
            rw [mul_one]; exact (hΔq w hwA t₀).1 ht₀
          unfold NodeData.Panc
          exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ t₀))
        have eκ : (D.q : ℤ) * κ'' = D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1) := hκ''.symm.trans hκ
        refine core 1 (3 * κ'') (by rw [Int.natAbs_one]; exact hqp.one_lt.le)
          (fun m => C.smul_v0_mem D hn hanc _ fun _ => dvd_mul_of_dvd_right hPrq _) hK ?_
        intro c hc m
        refine C.Z0c_shift_S D w c _ (m * (3 * κ'')) hq0 ?_ (C.sl_dvd D hc (hmem w hwA).1)
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        linear_combination (3 * m) * eκ
    · have hK : ¬ (D.q : ℤ) ∣ 3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)) := by
        intro h
        rcases hpq.dvd_or_dvd h with h | h
        · exact hq3 h
        · rcases hpq.dvd_or_dvd h with h | h
          · exact hPa h
          · exact hbpow h
      cases s
      · -- `U_O`, `q ∤ P_anc(a)`: shift by `v₀`
        refine core 1 (3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)))
          (by rw [Int.natAbs_one]; exact hqp.one_lt.le)
          (fun m => C.smul_v0_mem D hn hanc _ fun h => absurd h (by simp)) hK ?_
        intro c _ m
        refine C.Z0c_shift_O D w c _ _ ?_
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        ring
      · -- `U_S`, `q ∤ P_anc(a)`: shift by `q v₀`
        refine core (D.q : ℤ) (3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)))
          (by simp) (fun m => C.smul_v0_mem D hn hanc _ fun _ =>
            dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hK ?_
        intro c hc m
        refine C.Z0c_shift_S D w c _ _ hq0 ?_ (C.sl_dvd D hc (hmem w hwA).1)
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        ring

theorem bx_Q_alg {W Y R e x : ℝ} (hW : 0 < W) (hY : 0 < Y) (hR : R ≤ e * (W * Y))
    (h1 : 1 ≤ e * (W * Y)) (hex : 100 * e ≤ x) :
    1 / (2 * W * Y) * (2 * R + 1) ≤ x / 10 ∧ R / (W * Y) ≤ x / 10 := by
  have hT : 0 < W * Y := mul_pos hW hY
  have he : 0 ≤ e := by
    by_contra h
    push Not at h
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right hex hT.le
  constructor
  · rw [show 2 * W * Y = 2 * (W * Y) by ring, one_div_mul_eq_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ hT]
    nlinarith

open Classical in
/-- **L4.4(1) shift, legitimacy** (PDF p. 36): the box shift of `a₂` preserves the slice
`U_s`, has `‖δ(x)‖_∞ ≤ Δ`, `ε_lip ≤ e^{−32(ln ln N)²}`, and fixes `f(a₂)`. This part of
`boxAvg_gs_bounds_of_APAdmissible` does not use AP-admissibility. -/
theorem boxδ_mem_Ls_fixes_f : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ s : Bool,
      (∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
        C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ ∧
          ∀ c, C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2) ∧
      1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ P.W ∧
      ((P.d : ℝ) + 1) * P.Λ0 * C.boxΔ D w₂ / P.W ≤ exp (-32 * P.llN ^ 2) := by
  refine (box_shift_numeric.and boxW0_bounds).mono ?_
  rintro P hP ⟨⟨hL, h27, h32, -, -, h7⟩, hbp⟩ C hCP D A hset w₂ hw₂ s
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hmem : w₂ ∈ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hcl hw₂
  have hlat : (D.q : ℤ) ∣ w₂.1 - (D.rq : ℤ) * w₂.2 :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).2
  have hB2 : w₂ ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).1
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₂ hw₂ w₂ hw₂
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  obtain ⟨hD1, hD2, hD3⟩ := C.box_Delta hP hL hsmall D w₂ hW0
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hcoord2 : w₂.2 ≠ 0 := by
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB2
    omega
  refine ⟨fun x hx => ?_, hD1, hD2, hD3⟩
  obtain ⟨h1, h2, h3⟩ := C.box_legit D w₂ s (C.boxN D) (C.boxW0 D w₂) hn hanc hcoord2
    (fun _ => hlat) x hx
  exact ⟨h1, h2, h3⟩

/-- **L4.4(1) shift, one point and an AP-admissible partner** (PDF p. 36, redesigned:
the shift is by `δ(x) = 3 P_anc(X,Y)(b₂X − a₂Y) ∑ x_s X^s(−Y)^{n−s}`, `x ∼ Unif([−W₀,W₀]^{n+1})`,
and Proposition 2.4 turns the box sum into the windows of Lemma 3.5(4)(a)). The conclusion has
three parts: the shift is legitimate (`δ(x) ∈ L_s` preserves the slice, `‖δ(x)‖_∞ ≤ Δ`,
`ε_lip ≤ e^{−32(ln ln N)²}`, and `f(a₂)` is fixed); and for every `c̃ ∈ U_s ∩ B̃_mid` the box
average of `g_s(f(a₁))` is `≤ (1+2x)ν_s(a₁)`, and `≥ (1−2x)ν_s(a₁)` unless `q ∣ z₀`. -/
theorem boxAvg_gs_bounds_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      ∀ s : Bool,
      (∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
        C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ ∧
          ∀ c, C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2) ∧
      1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ P.W ∧
      ((P.d : ℝ) + 1) * P.Λ0 * C.boxΔ D w₂ / P.W ≤ exp (-32 * P.llN ^ 2) ∧
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
          (1 + 2 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c) →
          (1 - 2 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s ≤
            C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
              (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c) := by
  classical
  refine (box_shift_numeric.and (boxW0_bounds.and ((ap_hyps_of_mem_sl_Bmid hC).and
    ((abs_avgW_sub_νs_le hC).and (gU_gV_mem_Icc.and (latBoxPrim_card_ν_tn_bounds hC)))))).mono ?_
  rintro P hP ⟨⟨hL, h27, h32, -, -, h7⟩, hbp, hap, hav, hgUV, hnu⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
    hadm s
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hB : w ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 h.1).1).1
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB
    exact ⟨by omega, by omega, by omega, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  obtain ⟨hD1, hD2, hD3⟩ := C.box_Delta hP hL hsmall D w₂ hW0
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w₁ hw₁
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  refine ⟨?_, hD1, hD2, hD3, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := C.box_legit D w₂ s (C.boxN D) (C.boxW0 D w₂) hn hanc (by omega)
      (fun _ => hlatw w₂ hw₂) x hx
    exact ⟨h1, h2, h3⟩
  · intro c hc
    obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
    obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w₁ hw₁ w₂ hw₂ hadm s c hc
    have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
    have hCb1 : (1 : ℤ) ≤ max |w₁.1| |w₁.2| :=
      le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
    have hCb1r : (1 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
    set Cb : ℝ := ((max |w₁.1| |w₁.2| : ℤ) : ℝ) with hCb
    set W₀ : ℕ := C.boxW0 D w₂ with hW₀
    have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
    have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
    have hYpos : 0 < Cb ^ C.boxN D := by linarith
    have hWpos : (0 : ℝ) < W₀ := by linarith
    have hCb0 : 0 ≤ Cb := by linarith
    have hRminle : (C.boxRmin D w₁ w₂ : ℝ) ≤
        exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
      have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
        positivity)
      calc (C.boxRmin D w₁ w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
        _ = _ := by ring
    have hone : 1 ≤ exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
      have h1 : exp (32 * C.P.llN ^ 2) ≤ (W₀ : ℝ) * Cb ^ C.boxN D := by
        calc exp (32 * C.P.llN ^ 2) ≤ W₀ := hpar1
          _ = (W₀ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (W₀ : ℝ) * Cb ^ C.boxN D := mul_le_mul_of_nonneg_left hCbn hWpos.le
      have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
        rw [← exp_add, show (-32 * C.P.llN ^ 2 + 32 * C.P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
      calc (1 : ℝ) = exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    obtain ⟨hQ, hs⟩ := bx_Q_alg (x :=
        exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone (by linarith only [h32])
    have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w₁ s := by
      have := (hnu C rfl D A hset').2.1 w₁ (hmem w₁ hw₁).1
      cases s
      · exact this.2
      · exact this.1
    have hεP : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * Cb / W₀ ≤
        exp (-27 * C.P.llN ^ 2) * C.νs D w₁ s / 40 := by
      have h1 := hpar3
      have h2 := mul_le_mul_of_nonneg_left hν97 (exp_pos (-27 * C.P.llN ^ 2)).le
      linarith
    have hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1 := by
      have hgg := hgUV C rfl D A hset' w₁ hw₁
      intro m
      cases s
      · exact hgg.2 m
      · exact hgg.1 m
    have hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2 := by
      intro hs'
      subst hs'
      exact C.sl_dvd D hcS (hmem w₁ hw₁).1
    have hql : (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
      unfold PolyCtx.lam
      refine dvd_mul_of_dvd_right ?_ _
      have h1 := hlatw w₁ hw₁
      have h2 := hlatw w₂ hw₂
      have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
          w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    exact C.bx_pt D w₁ w₂ s c (Rn := C.boxRn D w₁ w₂) (Rmin := C.boxRmin D w₁ w₂)
      (x := exp (-27 * C.P.llN ^ 2)) (ν := C.νs D w₁ s) (Cb := Cb)
      hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb hq0 hqf hql hg
      rfl (exp_pos _).le h27 hZpos hzero
      (fun hnb R hR => hav C rfl D A hset' w₁ hw₁ s _ R _ (hAP hnb R hR) hclose) hQ hs hεP

/-! ### From the box average to the `P₀` expectations -/

/-- Assembly of the upper bound with an additive error (`E ≤ (1+4x)a + 3ε`). -/
theorem bx_asm_up_add_error {E M a x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (ha0 : 0 ≤ a)
    (hε0 : 0 ≤ ε) (hel0 : 0 ≤ el) (hel : el ≤ x / 100) (hE0 : 0 ≤ E)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ (1 + 2 * x) * a + ε) :
    E ≤ (1 + 4 * x) * a + 3 * ε := by
  have h1 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
  have hR : (1 - el) * E ≤ (1 + 2 * x) * a + 2 * ε := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hel' : el ≤ 1 / 2 := by linarith
  have hR0 : 0 ≤ (1 + 2 * x) * a + 2 * ε := by positivity
  have hE : E ≤ ((1 + 2 * x) * a + 2 * ε) * (1 + 2 * el) := by
    have h2 : 0 < 1 - el := by linarith
    have : E ≤ ((1 + 2 * x) * a + 2 * ε) / (1 - el) := by
      rw [le_div_iff₀ h2]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ h2]
    nlinarith [mul_nonneg hR0 (mul_nonneg hel0 (sub_nonneg.2 hel'))]
  have hxa : 0 ≤ x * a := mul_nonneg hx0 ha0
  nlinarith [mul_le_mul_of_nonneg_right hel ha0, mul_le_mul_of_nonneg_right hel hxa,
    mul_le_mul_of_nonneg_right hel hε0, mul_le_mul_of_nonneg_right hx hxa,
    mul_le_mul_of_nonneg_right hx hε0, mul_nonneg hx0 hxa]

theorem exp_neg_loglog_le {P : Params} (h32 : 100 * exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2)) :
    exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 := by linarith

namespace PolyCtx

variable (C : PolyCtx)

theorem Z0_union_le (A B : Finset C.Vec) : C.Z0 (A ∪ B) ≤ C.Z0 A + C.Z0 B := by
  classical
  unfold PolyCtx.Z0
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := C.GLap)
  have h2 : 0 ≤ ∑ c ∈ A ∩ B, C.GLap c := Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  linarith

theorem boxAvg_mem (n W₀ : ℕ) (δ : (Fin (n + 1) → ℤ) → C.Vec) {Φ : C.Vec → ℝ}
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    C.boxAvg n W₀ δ Φ c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold PolyCtx.boxAvg
  have hpos : (0 : ℝ) < (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hΦ _).1) hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc ∑ x ∈ boxZ n W₀, Φ (c + δ x) ≤ ∑ _x ∈ boxZ n W₀, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (hΦ _).2
    _ = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_boxZ_real]

/-- `Z₀(U) ≠ 0`-type facts and the elementary subset estimates for the exceptional sets. -/
theorem P0_sub_le {U : Finset C.Vec} (hZ : 0 < C.Z0 U) {G S : Finset C.Vec} {ε : ℝ}
    (hS : C.Z0 S ≤ ε * C.Z0 U) (hsub : U ∩ (C.Bt \ G) ⊆ S) : C.P0 U (C.Bt \ G) ≤ ε := by
  unfold PolyCtx.P0
  rw [div_le_iff₀ hZ]
  exact (C.Z0_mono hsub).trans hS

end PolyCtx

open Classical in
/-- **The box mixture on the slice** (Lemma 4.2(4) with the tail of Lemma 4.2(3)(a)): for every
`[0,1]`-valued `Φ`, `E_{U_s}[box average of Φ]` is within `e^{±ε_lip}` and the additive error
`L_N(1/3,−5)` of `E_{U_s}[Φ]`, `ε_lip ≤ e^{−32(ln ln N)²}`. -/
theorem exists_E0_sl_boxAvg_bounds : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ s : Bool,
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        ∃ el : ℝ, 0 ≤ el ∧ el ≤ exp (-32 * P.llN ^ 2) ∧
          exp (-el) * C.E0 (C.sl D s) Φ - L13 P.N (-5) ≤
            C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) Φ) ∧
          C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) Φ) ≤
            exp el * C.E0 (C.sl D s) Φ + L13 P.N (-5) := by
  refine (boxδ_mem_Ls_fixes_f.and (E0_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and
    box_shift_numeric))).mono ?_
  rintro P hP ⟨hsh, hmix, htail, hL, h27, h32, -, -, -⟩ C hCP D A hset w₂ hw₂ s Φ hΦ
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hleg, hD1, hD2, hD3⟩ := hsh C rfl D A hset' w₂ hw₂ s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  obtain ⟨cstar, hcstar⟩ := hne
  have hcsS : cstar ∈ C.sl D s := (Finset.mem_inter.1 hcstar).1
  have hsleq := C.sl_eq_filter D hqp (C.not_dvd_three hP hL hBq) s hcsS
  have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have htl' : C.Z0 (((C.Bt.filter fun c => c - cstar ∈ C.Ls D s)).filter
      fun c => 8 * C.linf c > 5 * C.P.W) ≤
      L13 C.P.N (-5) * C.Z0 (C.Bt.filter fun c => c - cstar ∈ C.Ls D s) := by
    rw [← hsleq]; exact htlinf
  have hsupp : ∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
      C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ :=
    fun x hx => ⟨(hleg x hx).1, (hleg x hx).2.1⟩
  have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W ≤ 1 / 2 := by
    have h1 := hD3
    have h2 : exp (-32 * C.P.llN ^ 2) ≤ 1 / 100 := by
      have := exp_pos (-32 * C.P.llN ^ 2)
      linarith
    linarith
  have key := hmix C rfl hHyp cstar (C.Ls D s) (L13 C.P.N (-5)) (C.boxΔ D w₂) (C.boxN D)
    (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hε5 htl' hsupp hD1 hD2 hlip Φ hΦ
  rw [← hsleq] at key
  exact ⟨((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W, by positivity, hD3, key.1, key.2⟩

open Classical in
/-- One-sided first moment: upper bound for every `a ∈ A_clean`, lower bound outside `E_q`. -/
theorem exists_E0_gs_bounds (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A, ∀ s : Bool,
      C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.νs D w s ∧
      (w ∉ Eq → (1 - 3 * exp (-27 * P.llN ^ 2)) * C.νs D w s ≤
        C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2))) := by
  refine ((boxAvg_gs_bounds_of_APAdmissible hC).and (exists_E0_sl_boxAvg_bounds.and
      (Z0_sl_pos_and_tails_le.and
    (exists_Z0_q_dvd_Z0c_le.and (box_shift_numeric.and (gU_gV_mem_Icc.and
      (latBoxPrim_card_ν_tn_bounds hC))))))).mono ?_
  rintro P hP ⟨hsh, hsm, htail, hbad, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV, hnu⟩ C hCP D A hset
  subst hCP
  obtain ⟨Eq, hEqA, hEqc, hbd⟩ := hbad C rfl D A hset
  refine ⟨Eq, hEqA, hEqc, fun w hw s => ?_⟩
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  obtain ⟨w₂, hw₂, hadm⟩ := hcl.2.2.2.1 w hw
  obtain ⟨-, -, -, -, hpt⟩ := hsh C rfl D A hset' w hw w₂ hw₂ hadm s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg := hgUV C rfl D A hset' w hw
  have hΦ : ∀ c, C.gs D w s (C.f c w.1 w.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c
    cases s
    · exact hgg.2 _
    · exact hgg.1 _
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ
  have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w s := by
    have := (hnu C rfl D A hset').2.1 w (by
      have h1 := hcl.1 hw
      unfold Params.A0clean at h1
      have h2 := (Finset.mem_filter.1 h1).1
      unfold Params.Aalg at h2
      exact (Finset.mem_filter.1 h2).1)
    cases s
    · exact this.2
    · exact this.1
  have hν0 := C.νs_nonneg D w s
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε5ν : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 := by
    have := mul_le_mul_of_nonneg_left hν97 hx0
    linarith
  have hε5x : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) / 1000 := by linarith
  have hel' : el ≤ exp (-27 * C.P.llN ^ 2) / 100 := by
    have := exp_neg_loglog_le h32
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  set Mx := C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
    (fun c => C.gs D w s (C.f c w.1 w.2))) with hMx
  have hAmem := C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ
  have hE0 : 0 ≤ C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hΦ c).1
  constructor
  · -- upper bound
    have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w s (C.f c w.1 w.2)) c ≤
        (fun _ => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s) c := by
      intro c hc hcB
      have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
      exact (hpt c hcm).1
    have hgl := C.E0_good_le C.Bmid hUB hAB (fun c => (hAmem c).2)
      (fun _ => mul_nonneg (by positivity) hν0)
    rw [C.E0_const hZ] at hgl
    have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
      refine C.P0_sub_le hZpos htmid ?_
      intro c hc
      obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
      exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
    exact bx_asm_up (x := exp (-27 * C.P.llN ^ 2)) hx0 h27 hν0 hε50 hε5ν hel0 hel' hE0 hm1
      (by linarith)
  · -- lower bound
    intro hwE
    have hbw := hbd w (Finset.mem_sdiff.2 ⟨hw, hwE⟩) s
    set G : Finset C.Vec := C.Bmid.filter fun c => ¬ (D.q : ℤ) ∣ C.Z0c D w s c with hG
    have hk0 : 0 ≤ (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s :=
      mul_nonneg (by linarith) hν0
    have hgg2 := C.E0_good_ge G hUB hZ (fun c => (hAmem c).1) (by
      intro c hc hcG
      obtain ⟨hcB, hnd⟩ := Finset.mem_filter.1 hcG
      exact (hpt c (Finset.mem_inter.2 ⟨hc, hcB⟩)).2 hnd)
    have hP0 : C.P0 (C.sl D s) (C.Bt \ G) ≤ 4 * L13 C.P.N (-5) := by
      refine C.P0_sub_le hZpos (S := (C.sl D s \ C.Bmid) ∪
        (C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ?_ ?_
      · refine (C.Z0_union_le _ _).trans ?_
        linarith
      · intro c hc
        obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
        obtain ⟨hcBt, hcG⟩ := Finset.mem_sdiff.1 hcB
        by_cases hmid : c ∈ C.Bmid
        · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcU, ?_⟩)
          by_contra hnd
          exact hcG (Finset.mem_filter.2 ⟨hmid, hnd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcU, hmid⟩)
    have hM : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s -
        exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 ≤ Mx := by
      have h1 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s *
          (1 - C.P0 (C.sl D s) (C.Bt \ G)) ≤ Mx := hgg2
      have h2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G) ≤
          C.νs D w s * (4 * L13 C.P.N (-5)) := by
        have hP0nn : 0 ≤ C.P0 (C.sl D s) (C.Bt \ G) := by
          unfold PolyCtx.P0; exact div_nonneg (C.Z0_nonneg _) hZpos.le
        calc (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G)
            ≤ C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G) := by
              apply mul_le_mul_of_nonneg_right _ hP0nn
              nlinarith
          _ ≤ C.νs D w s * (4 * L13 C.P.N (-5)) := mul_le_mul_of_nonneg_left hP0 hν0
      have h3 : C.νs D w s * (4 * L13 C.P.N (-5)) ≤
          exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 := by
        have := mul_le_mul_of_nonneg_left hε5x hν0
        nlinarith [mul_nonneg hx0 hν0]
      nlinarith
    exact bx_asm_lo (x := exp (-27 * C.P.llN ^ 2)) hx0 h27 hν0 (by positivity) le_rfl hel0 hel'
      hE0 (by linarith) hM

open Classical in
/-- **L4.4(1) shift, AP-admissible pair** (PDF p. 36): for an AP-admissible pair
`(a₁, a₂)` the shift fixes `f(a₂)`, so `U_{a₁}(c̃ + δ)U_{a₂}(c̃ + δ) = U_{a₁}(c̃ + δ)U_{a₂}(c̃)`,
and the pointwise bound for `a₁` (`boxAvg_gs_bounds_of_APAdmissible`) with Lemma 4.2(4) gives
`E_{U_s}[·_{a₁}·_{a₂}] ≤ (1 + 4e^{−27(ln ln N)²}) ν_s(a₁) E_{U_s}[·_{a₂}] + 3L_N(1/3,−5)`
(the additive error is `3L_N(1/3,−5)`: `e^{ε_lip}(L_N(1/3,−5) + L_N(1/3,−5))`; the paper's
`2L_N(1/3,−5)` is the same up to the factor `e^{ε_lip}`, absorbed in the constant). -/
theorem E0_gs_mul_le_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      ∀ s : Bool,
        C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) ≤
          (1 + 4 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s *
            C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) := by
  refine ((boxAvg_gs_bounds_of_APAdmissible hC).and (exists_E0_sl_boxAvg_bounds.and
      (Z0_sl_pos_and_tails_le.and
    (box_shift_numeric.and gU_gV_mem_Icc)))).mono ?_
  rintro P hP ⟨hsh, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
    hadm s
  subst hCP
  have hset' := hset
  obtain ⟨hleg, -, -, -, hpt⟩ := hsh C rfl D A hset' w₁ hw₁ w₂ hw₂ hadm s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg1 := hgUV C rfl D A hset' w₁ hw₁
  have hgg2 := hgUV C rfl D A hset' w₂ hw₂
  have hΦ1 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg1.2 _
    · exact hgg1.1 _
  have hΦ2 : ∀ c, C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg2.2 _
    · exact hgg2.1 _
  have hΦ12 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈
      Set.Icc (0 : ℝ) 1 := fun c => Icc01_mul (hΦ1 c) (hΦ2 c)
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ12
  have hν0 := C.νs_nonneg D w₁ s
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hel' : el ≤ exp (-27 * C.P.llN ^ 2) / 100 := by
    have := exp_neg_loglog_le h32
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hE0 : 0 ≤ C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hΦ12 c).1
  -- factor out the fixed value `g₂(f(a₂))`
  have hfac : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) * C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2)) c := by
    intro c
    unfold PolyCtx.boxAvg
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2) *
        C.gs D w₂ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2) =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) *
        C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2)
    rw [(hleg x hx).2.2 c]
    ring
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤
      (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := by
    intro c hc hcB
    have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
    rw [hfac c]
    have h := (hpt c hcm).1
    have h2 := (hΦ2 c).1
    nlinarith [mul_le_mul_of_nonneg_left h h2]
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ12 c).2
  have hB0 : ∀ c, 0 ≤ (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := fun c => by
    have h := (hΦ2 c).1
    exact mul_nonneg (mul_nonneg (by positivity) hν0) h
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1 hB0
  have hBE : C.E0 (C.sl D s) (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) =
      (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
        C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_const_mul _ _ _
  rw [hBE] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have ha0 : 0 ≤ C.νs D w₁ s * C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    mul_nonneg hν0 (C.E0_nonneg fun c _ => (hΦ2 c).1)
  have := bx_asm_up_add_error (x := exp (-27 * C.P.llN ^ 2)) (a := C.νs D w₁ s *
    C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2))) hx0 h27 ha0 hε50 hel0 hel' hE0 hm1
    (by nlinarith [hgl, hP0])
  nlinarith [this]

/-- **L4.4(1) `P₀` part (first moment, upper, `U_S` side)** (PDF p. 36): shift by
`3P_anc(X,Y)(b₂X − a₂Y)∑ w_s X^s(−Y)^{n−s}` for an AP-admissible partner `a₂`, Proposition 2.4,
Lemma 3.5(4)(a),(3), Lemma 4.2(3)(a),(4): `E_{U_S}[U_a] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a)`. -/
theorem E0_sliceS_gU_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν1 D w := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset w hw
  obtain ⟨Eq, -, -, hb⟩ := h C hCP D A hset
  exact (hb w hw true).1

/-- **L4.4(1) `P₀` part (first moment, upper, `U_O` side)**: as above for `V_a` on `U_O`
(PDF p. 36, "and identically for `V` on `U_{ι'}`"). -/
theorem E0_sliceO_gV_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν2 D w := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset w hw
  obtain ⟨Eq, -, -, hb⟩ := h C hCP D A hset
  exact (hb w hw false).1

/-- **L4.4(1) `P₀` part (first moment, lower)** (PDF pp. 36–37): there is `E_q ⊆ A_clean`,
`|E_q| ≤ 1`, such that for `a ∈ A_clean \ E_q`, `P₀(q² ∣ f(a) | U_S) ≤ 3L_N(1/3,−5)` and
`P₀(q ∣ f(a) | U_O) ≤ 3L_N(1/3,−5) ≤ L_N(1/3,−4)ν_s(a) ≪ e^{−27(ln ln N)²}ν_s(a)`, whence
`E_{U_S}[U_a] ≥ (1 − 3e^{−27(ln ln N)²})ν₁(a)` and likewise
`E_{U_O}[V_a] ≥ (1 − 3e^{−27(ln ln N)²})ν₂(a)` (the paper's `1 + O(e^{−27(ln ln N)²})`; the
constant `3` is ours). -/
theorem exists_E0_gU_gV_ge (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A \ Eq,
      (1 - 3 * exp (-27 * P.llN ^ 2)) * C.ν1 D w ≤
        C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ∧
      (1 - 3 * exp (-27 * P.llN ^ 2)) * C.ν2 D w ≤
        C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset
  obtain ⟨Eq, hEqA, hEqc, hb⟩ := h C hCP D A hset
  refine ⟨Eq, hEqA, hEqc, fun w hw => ?_⟩
  obtain ⟨hwA, hwE⟩ := Finset.mem_sdiff.1 hw
  exact ⟨(hb w hwA true).2 hwE, (hb w hwA false).2 hwE⟩

/-- **L4.4(1) `P₀` part (AP-admissible pairs, one side at a time)** (PDF p. 36): for an
AP-admissible pair `(a₁, a₂)` (`m₁`, `m₂` have no divisor in `S_bad`),
`E_{U_S}[U_{a₁}U_{a₂}] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a₁)E_{U_S}[U_{a₂}] + 3L_N(1/3,−5)` and the same
for `V` on `U_O` with `ν₂(a₁)`. -/
theorem E0_gU_gV_mul_le_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν1 D w₁ *
          C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) ∧
      C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν2 D w₁ *
          C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) := by
  refine (E0_gs_mul_le_of_APAdmissible hC).mono ?_
  intro P hP h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm
  exact ⟨h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm true, h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm false⟩

/-- `E2` of a `[0,1]`-valued function is in `[0,1]`. -/
theorem PolyCtx.E2_mem_Icc01 (C : PolyCtx) {U U' : Finset C.Vec} {Φ : C.Vec → C.Vec → ℝ}
    (h : ∀ c c', Φ c c' ∈ Set.Icc (0 : ℝ) 1) : C.E2 U U' Φ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [C.E2_eq_E0]
  exact C.E0_mem_Icc fun c => C.E0_mem_Icc fun c' => h c c'

/-- `ε = L_N(1/3,−5) ≤ 1/100`. -/
theorem L13_neg_five_le_hundredth : EvParams fun P => L13 P.N (-5) ≤ 1 / 100 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_le_L13 100 (δ := 5) (by norm_num)] with N h P hPN _
  subst hPN
  have h1 : L13 (P.N : ℝ) (-5) * L13 (P.N : ℝ) 5 = 1 := by
    rw [L13_mul]; unfold L13; norm_num
  have hp : 0 < L13 (P.N : ℝ) (-5) := exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- Pure algebra for the close-pair bound on `P₀`: two probabilities `S, O ≤ 1` with
`S ≤ a + 3ε`, `O ≤ b + 3ε` satisfy `S·O ≤ ab + 15ε` (no bound on `a, b` is needed). -/
theorem close_prod_alg {S O a b ε : ℝ} (hS0 : 0 ≤ S) (hO0 : 0 ≤ O) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hS1 : S ≤ 1) (hO1 : O ≤ 1)
    (hS : S ≤ a + 3 * ε) (hO : O ≤ b + 3 * ε) : S * O ≤ a * b + 15 * ε := by
  by_cases h1 : 1 ≤ a
  · have e1 : S * O ≤ O := by nlinarith only [mul_le_mul_of_nonneg_right hS1 hO0]
    nlinarith only [e1, hO, mul_nonneg (sub_nonneg.2 h1) hb, hε0]
  by_cases h2 : 1 ≤ b
  · have e1 : S * O ≤ S := by nlinarith only [mul_le_mul_of_nonneg_left hO1 hS0]
    nlinarith only [e1, hS, mul_nonneg ha (sub_nonneg.2 h2), hε0]
  push Not at h1 h2
  have e1 : S * O ≤ (a + 3 * ε) * (b + 3 * ε) := mul_le_mul hS hO hO0 (by linarith only [ha, hε0])
  have e2 : ε * ε ≤ ε := mul_le_of_le_one_left hε0 hε1
  have e3 : ε * a ≤ ε := mul_le_of_le_one_right hε0 h1.le
  have e4 : ε * b ≤ ε := mul_le_of_le_one_right hε0 h2.le
  nlinarith only [e1, e2, e3, e4]

/-- Pure algebra for the Lap transfer of the close-pair bound. `P = E_Lap[X₁X₂]`,
`e0 = E₀[X₂]`, `eL = E_Lap[X₂]`, `K = L_N(1/3,0.08)ν₁ν₂(a₁)`. -/
theorem close_lap_alg {P e0 eL K ε : ℝ} (hK : 0 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (he0 : 0 ≤ e0) (heL0 : 0 ≤ eL) (heL1 : eL ≤ 1) (hPe : P ≤ eL)
    (hP : P ≤ (1 + 6 * ε) * (K * e0 + 15 * ε) + 15 * ε)
    (he : (1 - 6 * ε) * e0 ≤ eL + 15 * ε) : P ≤ K * eL + 100 * ε := by
  by_cases hK1 : 1 ≤ K
  · nlinarith only [mul_le_mul_of_nonneg_right hK1 heL0, hPe, hε0]
  push Not at hK1
  have ht0 : 0 ≤ K * e0 := mul_nonneg hK he0
  have ha : (1 - 6 * ε) * (K * e0) ≤ K * eL + 15 * ε := by
    have := mul_le_mul_of_nonneg_left he hK
    have h15 : K * (15 * ε) ≤ 15 * ε := mul_le_of_le_one_left (by positivity) hK1.le
    nlinarith only [this, h15]
  have hKe : K * eL ≤ 1 := by
    nlinarith only [mul_le_mul hK1.le heL1 heL0 (by norm_num : (0 : ℝ) ≤ 1)]
  have hb : K * e0 ≤ 2 := by
    nlinarith only [ha, hKe, hε, hε0, mul_le_mul_of_nonneg_right hε ht0, ht0]
  have hc : K * e0 ≤ K * eL + 27 * ε := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left hb hε0]
  have hεε : ε * ε ≤ ε / 100 := by nlinarith only [mul_le_mul_of_nonneg_left hε hε0]
  nlinarith only [hP, hc, hεε, mul_le_mul_of_nonneg_left hb hε0, hε0]

/-- Pure algebra for the Lap transfer of the `E_sk` bound. `P = E_Lap`, `e0 = E₀`,
`K = L_N(1/3,−0.80)ν₁ν₂`. The hypothesis `he0` allows an additive `6ε` on the `P₀` bound;
`E2_Esk_Xa_le_P0` gives `e0 ≤ K`, which implies it. -/
theorem esk_lap_alg_add {P e0 K ε : ℝ} (_hK : 0 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hP1 : P ≤ 1) (hP : P ≤ (1 + 6 * ε) * e0 + 15 * ε) (he0 : e0 ≤ K + 6 * ε) :
    P ≤ K + 30 * ε := by
  by_cases hK1 : 1 ≤ K
  · linarith only [hP1, hK1, hε0]
  push Not at hK1
  have hεε : ε * ε ≤ ε / 100 := by nlinarith only [mul_le_mul_of_nonneg_left hε hε0]
  have h1 := mul_le_mul_of_nonneg_left he0 (by linarith only [hε0] : (0 : ℝ) ≤ 1 + 6 * ε)
  have h2 : ε * K ≤ ε := mul_le_of_le_one_right hε0 hK1.le
  nlinarith only [hP, h1, h2, hεε, hε0]

/-- Assembly of the upper bound `E ≤ K a + 3ε` from the mixture and the pointwise bound. -/
theorem close_asm_alg {E M a Kp K ε el : ℝ} (hel : el ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (ha0 : 0 ≤ a) (hK : exp el * Kp ≤ K)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ Kp * a + ε) : E ≤ K * a + 3 * ε := by
  have h1 : E ≤ exp el * (M + ε) := by
    have h2 : exp (-el) * E ≤ M + ε := by linarith
    have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
    calc E = exp el * (exp (-el) * E) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ exp el * (M + ε) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hexp : exp el ≤ 3 / 2 := by
    have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
    have h4 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos el).le
    nlinarith [exp_pos el]
  have h5 : exp el * (M + ε) ≤ exp el * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h6 : exp el * (Kp * a) ≤ K * a := by
    have := mul_le_mul_of_nonneg_right hK ha0
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hexp hε0]

namespace PolyCtx

/-- The tuned parameters at an algebraic node satisfy the conclusion of Lemma 2.8(4)
(`TunedGood`): `u₀ ≥ max(10, Υ/30)`, `Y_k^{0.999} ≤ y ≤ Y_k = y(j)`, `B^{0.99} ≤ y`,
`4u₀ ≤ 0.96Υ`, `(8u₀ ln y)^{u₀} ≤ L_N(1/3, 0.25)`. -/
theorem tn_good (C : PolyCtx) {D : NodeData} {w : ℤ × ℤ} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hNH : C.NodeHyp D) (hw : w ∈ C.P.Bq D.q) (s : Bool) :
    max (10 : ℝ) (Ups (C.P.N : ℝ) / 30) ≤ ((C.tn D w s).1 : ℝ) ∧
    ((C.tn D w s).1 : ℝ) ≤ C.P.ucap ∧
    (C.P.ycap D.j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ ((C.tn D w s).2 : ℝ) ∧
    ((C.tn D w s).2 : ℝ) ≤ C.P.ycap D.j ∧
    (C.P.B : ℝ) ^ (0.99 : ℝ) ≤ ((C.tn D w s).2 : ℝ) ∧
    4 * ((C.tn D w s).1 : ℝ) ≤ 0.96 * Ups (C.P.N : ℝ) ∧
    (8 * ((C.tn D w s).1 : ℝ) * log ((C.tn D w s).2 : ℝ)) ^ (C.tn D w s).1 ≤
      L13 C.P.N 0.25 := by
  obtain ⟨hj, -, hqb, -⟩ := hNH
  have h := Params.alg_case hP hL hj hqb hw
  cases s
  · obtain ⟨-, h2⟩ := h
    unfold Params.TunedGood at h2
    obtain ⟨a1, a2, a3, a4, a5, -, a7, -, a9⟩ := h2
    simp only [PolyCtx.tn, PolyCtx.tuned2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨a1, Nat.cast_le.2 a2, a3, Nat.cast_le.2 a4, a5, a7, a9⟩
  · obtain ⟨h1, -⟩ := h
    unfold Params.TunedGood at h1
    obtain ⟨a1, a2, a3, a4, a5, -, a7, -, a9⟩ := h1
    simp only [PolyCtx.tn, PolyCtx.tuned1, ↓reduceIte]
    exact ⟨a1, Nat.cast_le.2 a2, a3, Nat.cast_le.2 a4, a5, a7, a9⟩

end PolyCtx

/-! ### One-sided pointwise bound for the box average (close pairs) -/

/-- **Pointwise upper bound for the box average, abstract form.** As `bx_pt_abs`, but only an
upper bound `avgW ≤ hi` on the windows `R ∈ [R_min, R_n]` is assumed, and the conclusion is
`≤ hi(1 + η' + ρ') + η'` (`box_window` with `lo = 0`). -/
theorem bx_pt_abs_up (y u n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Fz : ℤ → ℝ)
    {hi Cb ρ' η' : ℝ} (hFz : ∀ z, Fz z = (wt y u (Z + lS * z) : ℝ))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, wt y u (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn, avgW y u Z.toNat mA R ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ hi * (1 + η' + ρ') + η' := by
  classical
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = (wt y u ((Z.toNat : ℤ) + (mA : ℤ) * t) : ℝ) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R = avgW y u Z.toNat mA R := by
    intro R
    have hsum : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, Fz z = ∑ t ∈ Finset.Icc (-(R : ℤ)) R, G t := by
      by_cases h : 0 ≤ lS
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFz, hG, hmA, abs_of_nonneg h, hZnat]
      · push Not at h
        rw [← bx_sum_neg R G]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e : Z + lS * z = Z + -lS * -z := by ring
        rw [hFz, hG, hmA, abs_of_neg h, hZnat, e]
    unfold winAvg avgW
    rw [hsum]
    simp only [hG]
  have hrhs : 0 ≤ hi * (1 + η' + ρ') + η' := by positivity
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]; simp
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]; simp
    have hs0 : (∑ v ∈ boxZ n W₀,
        Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero' _
    rw [hs0, zero_div]
    exact hrhs
  · have hav' := hav hbad
    have hRb : IntegerFactorization.boxRn n a b W₀ = Rn := hRn.symm
    have hbw := box_window n a b W₀ hn1 ha hb hab hW Rmin (hRb ▸ hRmin) Fz hFz01
      0 hi le_rfl (fun R h1 h2 => by
        have h := hav' R (Finset.mem_Icc.2 ⟨h1, hRb ▸ h2⟩)
        rw [hwin]
        exact ⟨by rw [← hwin R]; exact winAvg_nonneg (fun z => (hFz01 z).1) R, h⟩)
    have hη' : boxEta n a b W₀ = 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by
      unfold boxEta; rw [hCb]
    have hρ' : boxRho n a b W₀ Rmin = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by
      unfold boxRho; rw [hCb]; ring
    have hE : (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) = boxEf n W₀ (fun w => Fz (boxS n a b w)) := rfl
    rw [hE]
    refine hbw.1.trans ?_
    rw [hη', hρ']
    have h1 : hi * (1 + 9 * (n : ℝ) * (n + 1) * Cb / W₀ +
        1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1)) ≤ hi * (1 + η' + ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) hhi
    linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- One-sided version of `bx_pt`: only `avgW ≤ hi` on `[R_min, R_n]` is needed. -/
theorem bx_pt_up (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec)
    {n W₀ Rmin Rn : ℕ} {hi Cb ρ' η' : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂)
    (hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1)
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
      hi * (1 + η' + ρ') + η' := by
  classical
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have hFz01 : ∀ z : ℤ, (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1
      (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * z)
    rwa [C.gs_shift_eq D w₁ w₂ s c z hq0 hqf hql] at this
  have key := bx_pt_abs_up (C.tn D w₁ s).2 (C.tn D w₁ s).1 n W₀ Rmin Rn w₁.1 w₁.2
    (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s) (C.mAPs D w₁ w₂ s) (D.q : ℤ)
    (fun z => (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ))
    (fun z => rfl) hFz01 hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hhi hρ hη hzero hav hQ hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀,
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ)))) : ℝ)) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact C.gs_shift_eq D w₁ w₂ s c _ hq0 hqf hql
  rw [hbox]
  exact key

end PolyCtx

/-! ### Numerics of the close pairs -/

/-- The parameter `u′ = ⌈0.52 Λ_{2/3}(N)/ln(y/2)⌉ + 3` of Lemma 3.5(4)(b) for close pairs
(PDF p. 37). -/
noncomputable def closeU (N : ℝ) (y : ℕ) : ℕ := ⌈0.52 * Lambda23 N / log ((y : ℝ) / 2)⌉₊ + 3

/-- Real-number core of the last bound of `close_num`:
`80√u₀(u′+1)(3(u′+1) ln y)^{u′} ≤ e^{0.034Λ}` when `u′ ≤ 0.031Υ`, `u₀ ≤ Υ`, `ln y ≤ 0.3344Λ_{2/3}`
(`lN = ln N = Υ Λ_{2/3}`, `Λ = Υ ln ln N`). -/
theorem close_S_alg {Λ U M ly lN : ℝ} {u₀ u' : ℕ} (hΛ9 : (10 : ℝ) ^ 9 ≤ Λ) (hU : (10 : ℝ) ^ 6 ≤ U)
    (hll : 105 ≤ log lN) (hLm : Λ = U * log lN) (e1 : lN = U * M) (e2 : M = U * Λ)
    (hlN0 : 0 < lN) (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * U) (_hu10 : (10 : ℝ) ≤ u₀)
    (hu'U : (u' : ℝ) ≤ 0.031 * U) (hly0 : 0 ≤ ly) (hlyM : ly ≤ 0.3344 * M) :
    80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) * (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ exp (0.034 * Λ) := by
  have hM0 : 0 ≤ M := by rw [e2]; exact mul_nonneg (by linarith only [hU]) (by linarith only [hΛ9])
  have hT : 3 * ((u' : ℝ) + 1) * ly ≤ lN := by
    rw [e1]
    have h1 : ((u' : ℝ) + 1) ≤ 0.032 * U := by linarith only [hu'U, hU]
    have h2 : 3 * ((u' : ℝ) + 1) * ly ≤ 3 * (0.032 * U) * (0.3344 * M) :=
      mul_le_mul (by linarith only [h1]) hlyM hly0 (by positivity)
    have h3 : 0 ≤ U * M := mul_nonneg (by linarith only [hU]) hM0
    linarith only [h2, h3]
  have hT0 : 0 ≤ 3 * ((u' : ℝ) + 1) * ly := by positivity
  have hpow : (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ exp (0.031 * Λ) := by
    calc (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ lN ^ u' := pow_le_pow_left₀ hT0 hT _
      _ = exp ((u' : ℝ) * log lN) := by
          calc lN ^ u' = (exp (log lN)) ^ u' := by rw [Real.exp_log hlN0]
            _ = _ := by rw [← Real.exp_nat_mul]
      _ ≤ exp (0.031 * Λ) := by
          refine exp_le_exp.2 ?_
          rw [hLm]
          have h0 : 0 ≤ log lN := by linarith only [hll]
          have h1 := mul_le_mul_of_nonneg_right hu'U h0
          linarith only [h1]
  have hsq : sqrt (u₀ : ℝ) ≤ U := by
    refine Real.sqrt_le_iff.2 ⟨by linarith only [hU], ?_⟩
    have h0 : (u₀ : ℝ) ≤ U := by linarith only [hu4, hU]
    have h1 : U ≤ U * U := le_mul_of_one_le_right (by linarith only [hU]) (by linarith only [hU])
    rw [sq]; linarith only [h0, h1]
  have hΛU : U ≤ Λ := by
    rw [hLm]; exact le_mul_of_one_le_right (by linarith only [hU]) (by linarith only [hll])
  have hc : 80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) ≤ exp (0.003 * Λ) := by
    have h1 : 10000 * (0.0015 * Λ) ≤ exp (0.0015 * Λ) :=
      mul_le_exp_aux (by norm_num) (by linarith only [hΛ9])
    have h2 : exp (0.003 * Λ) = exp (0.0015 * Λ) * exp (0.0015 * Λ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) ≤ 80 * Λ * Λ := by
      have h4 : sqrt (u₀ : ℝ) ≤ Λ := hsq.trans hΛU
      have h5 : ((u' : ℝ) + 1) ≤ Λ := by linarith only [hu'U, hU, hΛU]
      have := mul_le_mul h4 h5 (by positivity) (by linarith only [hU, hΛU])
      linarith only [this]
    rw [h2]
    have h5 := mul_le_mul h1 h1 (by positivity) (by positivity)
    have hΛΛ : 0 ≤ Λ * Λ := mul_self_nonneg Λ
    linarith only [h3, h5, hΛΛ]
  have : exp (0.034 * Λ) = exp (0.003 * Λ) * exp (0.031 * Λ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  exact mul_le_mul hc hpow (pow_nonneg hT0 _) (by positivity)

/-- **Numerics of the close pairs** (PDF p. 37): for `y = y_{s,a₁}`, `u₀ = u_{s,a₁}` (tuned
parameters at a node with `q ∈ I_j`) and `u′ = closeU`, one has `u′ ≤ 2u₀`,
`(y/2)^{u′+1} ≥ q B e^{0.52Λ_{2/3}}` (from `(y/2)³ ≥ qB`, `ln q ≤ (16/9 + 10⁻³) ln y(j)`) and
`80√u₀ (u′+1)(3(u′+1) ln y)^{u′} ≤ L_N(1/3, 0.034)` (from `u′ ≤ 0.031Υ`). -/
theorem close_num {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) {y u₀ : ℕ} (hu10 : (10 : ℝ) ≤ u₀) (hu0 : Ups (P.N : ℝ) / 30 ≤ u₀)
    (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * Ups (P.N : ℝ))
    (hy1 : (P.ycap j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y) (hy2 : (y : ℝ) ≤ P.ycap j)
    (hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) :
    closeU (P.N : ℝ) y ≤ 2 * u₀ ∧
    (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ (closeU (P.N : ℝ) y + 1) ∧
    80 * sqrt (u₀ : ℝ) * ((closeU (P.N : ℝ) y : ℝ) + 1) *
      (3 * ((closeU (P.N : ℝ) y : ℝ) + 1) * log (y : ℝ)) ^ closeU (P.N : ℝ) y ≤
        L13 P.N 0.034 := by
  have hΛ := hL.lam
  have hU := hL.U
  have hlam2 := hL.lamloglog
  have hll := hL.loglog
  obtain ⟨e1, e2⟩ := hL.scales
  have hLm := Lm_eq_Ups_ll hL.one_lt_log
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨hYk17, hYk, -⟩ := Params.Yk_facts hP hL (k := min (j + 2) P.J)
  have hYk17' : 17 * Lambda13 (P.N : ℝ) ≤ log (P.ycap j : ℝ) := hYk17
  have hYk' : log (P.ycap j : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := hYk
  clear hYk17 hYk
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hlogy1 : 0.99 * log (P.B : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hB0 _) hy3
    rwa [Real.log_rpow hB0] at this
  have hycap : (0 : ℝ) < P.ycap j := lt_of_lt_of_le hy0 hy2
  have hlyc : 0.999 * log (P.ycap j : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hycap _) hy1
    rw [Real.log_rpow hycap] at this; linarith
  have hly_yc : log (y : ℝ) ≤ log (P.ycap j : ℝ) := log_le_log hy0 hy2
  have hratio := Params.log_ratio hP hL hj hq
  have hlyc0 : 0 < log (P.ycap j : ℝ) := by linarith
  rw [div_le_iff₀ hlyc0] at hratio
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hq
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hBy : log (P.B : ℝ) ≤ log (P.ycap j : ℝ) :=
    log_le_log hB0 (by exact_mod_cast Params.B_le_ycap hP hL j)
  have hl2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlogy_div : log ((y : ℝ) / 2) = log (y : ℝ) - log 2 := Real.log_div hy0.ne' (by norm_num)
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith [hL.one_lt_log]
  unfold closeU L13
  generalize Lambda13 (P.N : ℝ) = Λ at *
  generalize Lambda23 (P.N : ℝ) = M at *
  generalize Ups (P.N : ℝ) = U at *
  have hΛ9 : (10 : ℝ) ^ 9 ≤ Λ := by nlinarith
  have hly : 17 * Λ ≤ log (y : ℝ) := by linarith
  have hL2 : 16.9 * Λ ≤ log ((y : ℝ) / 2) := by rw [hlogy_div]; linarith
  have hL2pos : 0 < log ((y : ℝ) / 2) := by linarith
  -- the parameter `u′`
  have hM0 : 0 ≤ M := by rw [e2]; positivity
  have hx0 : 0 ≤ 0.52 * M / log ((y : ℝ) / 2) := by positivity
  have hxle : 0.52 * M / log ((y : ℝ) / 2) ≤ 0.0308 * U := by
    rw [div_le_iff₀ hL2pos, e2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ U by linarith) (sub_nonneg.2 hL2)]
  have hx5 : 0.52 * M ≤ (0.52 * M / log ((y : ℝ) / 2)) * log ((y : ℝ) / 2) := by
    rw [div_mul_cancel₀ _ hL2pos.ne']
  generalize hxdef : 0.52 * M / log ((y : ℝ) / 2) = x at *
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = ⌈x⌉₊ + 3 := ⟨_, rfl⟩
  rw [← hu']
  have hu'1 : (u' : ℝ) ≤ x + 4 := by
    rw [hu']
    have := Nat.ceil_lt_add_one hx0
    push_cast; linarith
  have hu'2 : x + 3 ≤ (u' : ℝ) := by
    rw [hu']
    have := Nat.le_ceil x
    push_cast; linarith
  have hu'U : (u' : ℝ) ≤ 0.031 * U := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (u' : ℝ) ≤ 2 * (u₀ : ℝ) := by linarith
    exact_mod_cast this
  · -- `(y/2)^{u'+1} ≥ q B e^{0.52 Λ_{2/3}}`
    have h3 : log (q : ℝ) + log (P.B : ℝ) ≤ 3 * log ((y : ℝ) / 2) := by
      rw [hlogy_div]; linarith
    have h4 : log (q : ℝ) + log (P.B : ℝ) + 0.52 * M ≤ ((u' : ℝ) + 1) * log ((y : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right hu'2 hL2pos.le
      linarith
    have e : ((y : ℝ) / 2) ^ (u' + 1) = exp (((u' + 1 : ℕ) : ℝ) * log ((y : ℝ) / 2)) := by
      calc ((y : ℝ) / 2) ^ (u' + 1) = (exp (log ((y : ℝ) / 2))) ^ (u' + 1) := by
            rw [Real.exp_log (by positivity)]
        _ = _ := by rw [← Real.exp_nat_mul]
    have e2' : (q : ℝ) * P.B * exp (0.52 * M) =
        exp (log (q : ℝ) + log (P.B : ℝ) + 0.52 * M) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hq0, Real.exp_log hB0]
    rw [e, e2']
    exact exp_le_exp.2 (by push_cast; linarith)
  · -- `80√u₀(u'+1)(3(u'+1) ln y)^{u'} ≤ L(1/3, 0.034)`
    have hlyM : log (y : ℝ) ≤ 0.3344 * M := by linarith
    exact close_S_alg hΛ9 hU hll hLm e1 e2 hlogN0 hu4 hu10 hu'U (by linarith) hlyM

/-! ### Sizes for the close pairs -/

theorem nat_mul_pow_916_le (r : ℕ) : (r : ℝ) * (9 / 16 : ℝ) ^ r ≤ 0.64 := by
  have key : ∀ r : ℕ, 2 ≤ r → (r : ℝ) * (9 / 16 : ℝ) ^ r ≤ 81 / 128 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hp : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ k := by positivity
      have : ((k + 1 : ℕ) : ℝ) * (9 / 16 : ℝ) ^ (k + 1) ≤ (k : ℝ) * (9 / 16 : ℝ) ^ k := by
        rw [pow_succ]; push_cast
        nlinarith [mul_nonneg hp (show (0 : ℝ) ≤ 16 * k - 9 * (k + 1) by linarith)]
      linarith
  rcases Nat.lt_or_ge r 2 with h | h
  · interval_cases r <;> norm_num
  · have := key r h; linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- `2r ≤ j` at a node. -/
theorem ev_two_r_le_j {D : NodeData} (hD : C.NodeHyp D) : 2 * D.r ≤ D.j := by
  have hlow : ∀ k : ℕ, ∀ hk : k < D.r, 2 * k ≤ D.jj ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := C.ev_jj_chain hD ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      omega
  rcases Nat.eq_zero_or_pos D.r with h | h
  · omega
  · have h1 := hlow (D.r - 1) (by omega)
    have h2 := C.ev_jj_lt_j hD ⟨D.r - 1, by omega⟩
    omega

/-- `∏_t Δ_t(a) ≤ L_N(2/3, 0.51)` for `a` a point of `B_q` (PDF p. 37: `ln m₁ ≤ 0.51Λ_{2/3}`;
`ln Δ_t ≤ ln(2E_{p_t}) + ln(2E_q)`, `∑_t ln(2E_{p_t}) ≤ ⅞ ln Q₀ + 0.01Λ_{2/3}` and
`ln(2E_q) ≤ ½ℓ̂_Q (9/16)^r + 2Λ_{1/3} + 5` with `r (9/16)^r ≤ 0.64`). -/
theorem prodΔ_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hD : C.NodeHyp D)
    {w : ℤ × ℤ} (hw : w ∈ C.P.Bq D.q) :
    ((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ) : ℝ) ≤
      exp (0.51 * Lambda23 (C.P.N : ℝ)) := by
  classical
  have hD' := hD
  obtain ⟨hj, hqp, hqb, -, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hD'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw
  have hEpos : ∀ i : Fin D.r, (0 : ℝ) < C.P.Efun (D.p i) := fun i => by
    have := hEq8 i
    exact_mod_cast (by omega : 0 < C.P.Efun (D.p i))
  -- the chain
  set p' : ℕ → ℕ := fun t => if h : t < D.r then D.p ⟨t, h⟩ else 0 with hp'
  set j' : ℕ → ℕ := fun t => if h : t < D.r then D.jj ⟨t, h⟩ else 0 with hj'
  have hb : ∀ t < D.r, j' t < C.P.J ∧ C.P.InBucket (j' t) (p' t) := by
    intro t ht
    simp only [hp', hj', dite_eq_left ht]
    exact ⟨(hall ⟨t, ht⟩).1, (hall ⟨t, ht⟩).2.1⟩
  have hs : ∀ t, t + 1 < D.r → j' t + 2 ≤ j' (t + 1) := by
    intro t ht
    have ht0 : t < D.r := by omega
    simp only [hj', dite_eq_left ht, dite_eq_left ht0]
    exact hstep ⟨t, ht0⟩ ⟨t + 1, ht⟩ rfl
  obtain ⟨hrJ, hJll, -, hsum, hsum2⟩ := hch D.r p' j' hb hs  -- Lemma 2.8(3), chain clause
  have hrll : (D.r : ℝ) ≤ 0.65 * log (log (C.P.N : ℝ)) := by
    have : (D.r : ℝ) ≤ (((C.P.J + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hrJ
    linarith
  -- each `Δ_t ≤ a*_t a`
  have hΔ : (∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2|) ≤
      ∏ t : Fin D.r, ((D.astar t).1 * w.1) :=
    Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
      exact Delta_le (by omega) (by omega) (by omega) (by omega))
  have hΔr : (((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ)) : ℝ) ≤
      ((∏ t : Fin D.r, ((D.astar t).1 * w.1) : ℤ) : ℝ) := by exact_mod_cast hΔ
  have hA : (((∏ t : Fin D.r, ((D.astar t).1 * w.1) : ℤ)) : ℝ) ≤
      (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) * (2 * (C.P.Efun D.q : ℝ)) ^ D.r := by
    push_cast
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul ?_ ?_ ?_ ?_
    · refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · obtain ⟨b1, -, -, -⟩ := hbox i
        have : (0 : ℤ) ≤ (D.astar i).1 := by omega
        exact_mod_cast this
      · have h := (hbox i).2.1
        have : (((D.astar i).1 : ℤ) : ℝ) ≤ C.P.Efun (D.p i) := by exact_mod_cast h
        linarith
    · refine pow_le_pow_left₀ (by exact_mod_cast (by omega : (0 : ℤ) ≤ w.1)) ?_ _
      have : (w.1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast c2
      have h1 : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
      linarith
    · exact pow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ w.1)) _
    · exact Finset.prod_nonneg fun i _ => by have := hEpos i; linarith
  have hB : (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) =
      exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [exp_log (by have := hEpos i; linarith)]
  have hS : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) =
      ∑ t ∈ Finset.range D.r, log (2 * (C.P.Efun (p' t) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => log (2 * (C.P.Efun (p' t) : ℝ))) D.r]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hp']
  have hE1r : (0 : ℝ) < 2 * (C.P.Efun D.q : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
    linarith
  have hEq : (2 * (C.P.Efun D.q : ℝ)) ^ D.r = exp ((D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ))) := by
    calc (2 * (C.P.Efun D.q : ℝ)) ^ D.r = (exp (log (2 * (C.P.Efun D.q : ℝ)))) ^ D.r := by
          rw [exp_log hE1r]
      _ = _ := by rw [← Real.exp_nat_mul]
  have hct := Params.chain_term hP hL (t := D.r) (j := D.j) (p := D.q) hj
    (C.ev_two_r_le_j hD') hqb
  have hr916 := nat_mul_pow_916_le D.r
  -- numerics
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hQn1, hQn2⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨-, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hUll := hL.Uloglog
  have hll := hL.loglog
  have hΛ : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]; nlinarith
  have hℓQ0 : 0 ≤ (C.P.ℓQ : ℝ) := by
    have := Params.crude hP hL
    nlinarith [this.1]
  have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
  -- `r (ℓ̂_Q/2 (9/16)^r + 2Λ + 5)`
  have hqterm : (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤
      0.64 * (C.P.ℓQ / 2) + (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) := by
    have h1 : (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤
        (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r + (2 * Lambda13 (C.P.N : ℝ) + 5)) :=
      mul_le_mul_of_nonneg_left hct hr0
    have h2 : (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r) ≤ 0.64 * (C.P.ℓQ / 2) := by
      have : (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r) =
          ((D.r : ℝ) * (9 / 16 : ℝ) ^ D.r) * (C.P.ℓQ / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr916 (by positivity)
    have h3 : (D.r : ℝ) * (2 * Lambda13 (C.P.N : ℝ) + 5) ≤
        (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) :=
      mul_le_mul_of_nonneg_right hrll (by linarith)
    nlinarith [h1, h2, h3]
  have htot : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
      (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤ 0.51 * Lambda23 (C.P.N : ℝ) := by
    rw [hS]
    have h4 : (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) ≤
        0.01 * Lambda23 (C.P.N : ℝ) := by
      have hm : 200 * log (log (C.P.N : ℝ)) * Lambda13 (C.P.N : ℝ) ≤
          Ups (C.P.N : ℝ) * Lambda13 (C.P.N : ℝ) :=
        mul_le_mul_of_nonneg_right hUll (by linarith)
      rw [e2]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ log (log (C.P.N : ℝ)) by linarith)
        (show (0 : ℝ) ≤ Lambda13 (C.P.N : ℝ) by linarith)]
    nlinarith
  calc ((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ) : ℝ)
      ≤ _ := hΔr.trans hA
    _ = exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
          (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ))) := by
        rw [hB, hEq, exp_add]
    _ ≤ _ := exp_le_exp.2 htot

/-- `E_q² ≤ q L_N(1/3, 4.1)` (Lemma 2.8: `ln E_q ≤ ½ ln q + 2Λ_{1/3} + 2`). -/
theorem Efun_sq_le (hP : C.P.Spec) (hL : LargeN C.P.N) {q : ℕ} (hBq : C.P.B < q)
    (hqQ : q ≤ C.P.Q0) : (C.P.Efun q : ℝ) ^ 2 ≤ (q : ℝ) * L13 C.P.N 4.1 := by
  obtain ⟨-, h2, h3⟩ := Params.E_log hP hL hBq hqQ
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hE0 : (0 : ℝ) < C.P.Efun q := by linarith
  have h5 : (C.P.Efun q : ℝ) ^ 2 = exp (2 * log (C.P.Efun q : ℝ)) := by
    calc (C.P.Efun q : ℝ) ^ 2 = (exp (log (C.P.Efun q : ℝ))) ^ 2 := by rw [exp_log hE0]
      _ = _ := by
        rw [← Real.exp_nat_mul]; norm_num
  have hl := hL.lam
  calc (C.P.Efun q : ℝ) ^ 2 = exp (2 * log (C.P.Efun q : ℝ)) := h5
    _ ≤ exp (log (q : ℝ) + 4.1 * Lambda13 (C.P.N : ℝ)) :=
        exp_le_exp.2 (by linarith)
    _ = _ := by rw [exp_add, exp_log hq0]; rfl

end PolyCtx

/-- Two coprime positive pairs with vanishing cross product coincide. -/
theorem pair_eq_of_cross_zero {a b a' b' : ℤ} (h1 : 0 < a) (h1' : 0 < a')
    (hg : Int.gcd a b = 1) (hg' : Int.gcd a' b' = 1) (h : b' * a - a' * b = 0) :
    (a, b) = (a', b') := by
  have hcop1 : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hcop2 : IsCoprime a' b' := Int.isCoprime_iff_gcd_eq_one.2 hg'
  have hd1 : a ∣ a' := by
    have : a ∣ a' * b := ⟨b', by linarith⟩
    exact hcop1.dvd_of_dvd_mul_right this
  have hd2 : a' ∣ a := by
    have : a' ∣ a * b' := ⟨b, by linarith⟩
    exact hcop2.dvd_of_dvd_mul_right this
  have hae : a = a' := Int.dvd_antisymm h1.le h1'.le hd1 hd2
  have hbe : b = b' := by
    have : a' * b = a' * b' := by
      have h' := h
      rw [hae] at h'
      linarith
    exact mul_left_cancel₀ h1'.ne' this
  rw [hae, hbe]

/-! ### The close-pair pointwise bound -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `0 < m_AP ≤ |Λ|` when `q ∣ Λ ≠ 0`. -/
theorem mAPs_facts (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (hq : 0 < D.q)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) (h0 : 0 < (C.lam D w₁ w₂).natAbs) :
    0 < C.mAPs D w₁ w₂ s ∧ C.mAPs D w₁ w₂ s ≤ (C.lam D w₁ w₂).natAbs := by
  cases s
  · simp only [PolyCtx.mAPs, PolyCtx.lamS]
    exact ⟨h0, le_rfl⟩
  · simp only [PolyCtx.mAPs, PolyCtx.lamS, ite_true]
    obtain ⟨k, hk⟩ := hql
    have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have hk' : C.lam D w₁ w₂ / D.q = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hq0
    have hn : (C.lam D w₁ w₂).natAbs = D.q * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hk']
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by rw [hn]; exact Nat.le_mul_of_pos_left _ hq⟩
    rw [hn, h] at h0
    simp at h0

/-- `|Λ| = 3 ∏_t |Δ_t(a₁)| · |b₂a₁ − a₂b₁|`. -/
theorem lam_natAbs_real (D : NodeData) (w₁ w₂ : ℤ × ℤ) :
    ((C.lam D w₁ w₂).natAbs : ℝ) = 3 *
      ((∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| : ℤ) : ℝ) *
        ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
  have h : ((C.lam D w₁ w₂).natAbs : ℤ) = 3 *
      (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) *
        ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    unfold PolyCtx.lam
    rw [abs_mul, abs_mul, Finset.abs_prod]
    norm_num
  have := congrArg (fun z : ℤ => (z : ℝ)) h
  simpa using this

end PolyCtx

/-- The numeric hypothesis of `M_pow_mul_le_lam_mul_boxRmin` for `M_q = L_N(1/3, 4.1)`,
`e_L = L_N(1/3, −4.3)`
(from `M_pow_le_lam_mul_boxRmin_numeric`, `M_pair ≥ L_N(1/3, 0.15)`). -/
theorem close_window_num (P : Params) (hL : LargeN P.N)
    (hnum : ∀ r : ℕ, r ≤ (P.J + 1) / 2 →
      8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5)) (r : ℕ)
    (hr : r ≤ (P.J + 1) / 2) :
    8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * L13 P.N 4.1 * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * L13 P.N (-4.3) ≤ exp (-65 * P.llN ^ 2) := by
  have h := hnum r hr
  set X : ℝ := 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2))
    with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (P.Kξ : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (P.Λ0 : ℝ) := Nat.cast_nonneg _
    rw [hX]; positivity
  have hMp : L13 P.N (3 / 20) ≤ (Mpair P.N : ℝ) := by
    unfold Mpair; exact Nat.le_ceil _
  have hl15 : 0 < L13 P.N (3 / 20) := exp_pos _
  have hh : X * (Mpair P.N : ℝ) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) := by
    have e : X * (Mpair P.N : ℝ) = 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) *
        (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2)) := by rw [hX]; ring
    rw [e]; exact h
  have e1 : 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * L13 P.N 4.1 * (((P.d : ℝ) + 1) * P.Λ0) *
      2 ^ (r + 2)) * L13 P.N (-4.3) = X * L13 P.N (-0.2) := by
    have : L13 P.N 4.1 * L13 P.N (-4.3) = L13 P.N (-0.2) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [hX, ← this]; ring
  rw [e1]
  have ha : 0 < exp (65 * P.llN ^ 2) := exp_pos _
  have e2 : exp (-65 * P.llN ^ 2) * exp (65 * P.llN ^ 2) = 1 := by
    rw [← exp_add]; norm_num
  refine le_of_mul_le_mul_right ?_ ha
  rw [e2]
  have h1 : X * L13 P.N (3 / 20) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMp hX0) ha.le) hh
  have h2 : L13 P.N (-0.2) = L13 P.N (3 / 20) * L13 P.N (-0.35) := by
    unfold L13; rw [← exp_add]; congr 1; ring
  have h3 : exp (Lambda13 (P.N : ℝ) / 5) * L13 P.N (-0.35) = L13 P.N (-0.15) := by
    unfold L13; rw [← exp_add]; congr 1; ring
  have h4 : L13 P.N (-0.15) ≤ 1 := by
    unfold L13
    refine Real.exp_le_one_iff.2 ?_
    nlinarith [hL.lam]
  have h5 : 0 < L13 P.N (-0.35) := exp_pos _
  calc X * L13 P.N (-0.2) * exp (65 * P.llN ^ 2)
      = (X * L13 P.N (3 / 20) * exp (65 * P.llN ^ 2)) * L13 P.N (-0.35) := by rw [h2]; ring
    _ ≤ exp (Lambda13 (P.N : ℝ) / 5) * L13 P.N (-0.35) :=
        mul_le_mul_of_nonneg_right h1 h5.le
    _ ≤ 1 := by rw [h3]; exact h4

/-- Pure arithmetic of the cap hypothesis of Lemma 3.5(4)(b) for close pairs:
`z₀ e_L ≤ 3 m R` (from `X₀ e_L ≤ H`), `m ≤ 3 E q L_q`, `27 L_q L_m ≤ B G` give
`6 m z₀/(2 m R) ≤ q B E G`. -/
theorem close_cap_alg {m z0 R eL Lm Lq E q B G : ℝ} (hm0 : 0 < m) (hR : 1 ≤ R) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (_hLq : 0 ≤ Lq) (hLm : 0 ≤ Lm) (heL1 : eL ≤ 1) (_heL0 : 0 < eL)
    (hLL : eL * Lm = 1) (hXe : (z0 - m * R) * eL ≤ 2 * m * R) (hmR : m ≤ 3 * E * (q * Lq))
    (hB : 27 * (Lq * Lm) ≤ B * G) : 6 * m * (z0 / (2 * m * R)) ≤ q * B * (E * G) := by
  have hR0 : 0 < R := by linarith
  have hmR0 : 0 ≤ m * R := mul_nonneg hm0.le hR0.le
  have h1 : z0 * eL ≤ 3 * m * R := by
    have := mul_le_mul_of_nonneg_left heL1 hmR0
    linarith
  have h2 : z0 ≤ 3 * m * R * Lm := by
    have := mul_le_mul_of_nonneg_right h1 hLm
    calc z0 = z0 * eL * Lm := by rw [mul_assoc, hLL, mul_one]
      _ ≤ 3 * m * R * Lm := this
  have e : 6 * m * (z0 / (2 * m * R)) = 3 * z0 / R := by
    field_simp; ring
  rw [e, div_le_iff₀ hR0]
  have h3 : m * Lm ≤ 3 * E * (q * Lq) * Lm := mul_le_mul_of_nonneg_right hmR hLm
  have h4 : q * E * (27 * (Lq * Lm)) ≤ q * E * (B * G) :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hq hE)
  have h5 : 9 * m * Lm ≤ q * E * (27 * (Lq * Lm)) := by linarith
  have h6 : 3 * z0 ≤ R * (9 * m * Lm) := by linarith
  have h7 := mul_le_mul_of_nonneg_left (h5.trans h4) hR0.le
  linarith

/-- **The window bound for close pairs** (PDF p. 37), with the Lemma 3.5(4)(b) hypothesis `h4b`
as an argument: from `X₀ e_L ≤ H`, `H ≤ X₀ e^{-29(ln ln N)²}`,
`m ≤ 3 e^{0.51Λ_{2/3}} q L_N(1/3,4.1)`,
`q B e^{0.52Λ_{2/3}} ≤ (y/2)^{u′+1}` and `ν(z₀) ≤ 2ν`: `avgW ≤ 40 S ν`. -/
theorem close_avg_core {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (h4b : ∀ y₁ u₀ z₀ R mAP u' : ℕ, APHyp P y₁ u₀ z₀ mAP → 1 ≤ u' → u' ≤ 2 * u₀ → 1 ≤ R →
      let H : ℝ := 2 * mAP * R
      6 * mAP * (z₀ / H) ≤ ((y₁ : ℝ) / 2) ^ (u' + 1) → H ≤ z₀ / 2 →
      avgW y₁ u₀ z₀ mAP R ≤
        20 * sqrt u₀ * (u' + 1) * (3 * (u' + 1) * log y₁) ^ u' * nu z₀ y₁ u₀)
    {y u₀ z₀ m R q u' : ℕ} {ν : ℝ}
    (hA4 : APHyp P y u₀ z₀ m) (hm0 : 0 < m) (hR : 1 ≤ R) (hz0 : 0 < z₀)
    (hXe : APAsymp.X0 z₀ R m * L13 P.N (-4.3) ≤ APAsymp.H m R)
    (hHX : APAsymp.H m R ≤ APAsymp.X0 z₀ R m * exp (-29 * P.llN ^ 2))
    (hmR : (m : ℝ) ≤ 3 * exp (0.51 * Lambda23 (P.N : ℝ)) * ((q : ℝ) * L13 P.N 4.1))
    (hu1 : 1 ≤ u') (hnum1 : u' ≤ 2 * u₀)
    (hnum2 : (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ (u' + 1))
    (hnuz : nu (z₀ : ℝ) y u₀ ≤ 2 * ν) (hx : exp (-27 * P.llN ^ 2) ≤ 1 / 100) :
    avgW y u₀ z₀ m R ≤ 40 * (sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) *
      (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u') * ν := by
  obtain ⟨-, h2y, -, -⟩ := Params.Admissible.facts hP hL hA4.1
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hly0 : 0 ≤ log (y : ℝ) := Real.log_nonneg hy1
  have hS0 : 0 ≤ sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) *
      (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' := by positivity
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0r : (0 : ℝ) < m := by exact_mod_cast hm0
  have hz0r : (0 : ℝ) < z₀ := by exact_mod_cast hz0
  have hXe' : ((z₀ : ℝ) - m * R) * L13 P.N (-4.3) ≤ 2 * m * R := by
    unfold APAsymp.X0 APAsymp.H at hXe; exact hXe
  have hHX' : 2 * (m : ℝ) * R ≤ ((z₀ : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    unfold APAsymp.X0 APAsymp.H at hHX; exact hHX
  have heL1 : L13 P.N (-4.3) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hL.lam])
  have heL0 : 0 < L13 P.N (-4.3) := exp_pos _
  have hL43 : L13 P.N (-4.3) * L13 P.N 4.3 = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hBlog : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.B : ℝ) := (Params.B_log hP hL).1
  have hB0 : (0 : ℝ) < P.B := (Params.B_log hP hL).2.2
  have hBge : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ P.B := by
    calc _ ≤ exp (log (P.B : ℝ)) := exp_le_exp.2 hBlog
      _ = _ := exp_log hB0
  have h27' : 27 * (L13 P.N 4.1 * L13 P.N 4.3) ≤
      (P.B : ℝ) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
    have h1 : (27 : ℝ) ≤ exp 4 := by linarith [exp_four_ge]
    have h2 : 1 ≤ exp (0.01 * Lambda23 (P.N : ℝ)) := by
      refine one_le_exp ?_
      have : 0 ≤ Lambda23 (P.N : ℝ) := by
        obtain ⟨-, e2⟩ := hL.scales
        rw [e2]; exact mul_nonneg (by linarith only [hL.U]) (by linarith only [hL.lam])
      positivity
    have e1 : L13 P.N 4.1 * L13 P.N 4.3 = L13 P.N 8.4 := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have hl := hL.lam
    rw [e1]
    calc 27 * L13 P.N 8.4 ≤ exp 4 * L13 P.N 8.4 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (4 + 8.4 * Lambda13 (P.N : ℝ)) := by unfold L13; rw [← exp_add]
      _ ≤ exp (18 * Lambda13 (P.N : ℝ) - 20) := exp_le_exp.2 (by linarith)
      _ ≤ P.B := hBge
      _ = (P.B : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hB0.le
  have hcap : 6 * (m : ℝ) * ((z₀ : ℝ) / (2 * m * R)) ≤ ((y : ℝ) / 2) ^ (u' + 1) := by
    have h := close_cap_alg hm0r hRr (Nat.cast_nonneg _) (exp_pos _).le (exp_pos _).le
      (exp_pos _).le heL1 heL0 hL43 hXe' hmR h27'
    have e2 : exp (0.52 * Lambda23 (P.N : ℝ)) =
        exp (0.51 * Lambda23 (P.N : ℝ)) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [e2] at hnum2
    exact h.trans hnum2
  have hHz : 2 * (m : ℝ) * R ≤ z₀ / 2 := by
    have h29 : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by
      have : exp (-29 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
        exp_le_exp.2 (by have := sq_nonneg P.llN; linarith only [this])
      linarith only [this, hx]
    have hmR0 : 0 ≤ (m : ℝ) * R := mul_nonneg hm0r.le (by linarith only [hRr])
    have hX0 : (z₀ : ℝ) - m * R ≤ z₀ := by linarith only [hmR0]
    have h30 := mul_le_mul_of_nonneg_right hX0 (exp_pos (-29 * P.llN ^ 2)).le
    have h31 := mul_le_mul_of_nonneg_left h29 hz0r.le
    linarith only [hHX', h30, h31]
  have hb := h4b y u₀ z₀ R m u' hA4 hu1 hnum1 hR hcap hHz
  refine hb.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hnuz (show (0 : ℝ) ≤ 20 * (sqrt (u₀ : ℝ) *
    ((u' : ℝ) + 1) * (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u') by positivity)
  linarith only [h1]

/-- Final arithmetic of the close-pair pointwise bound. -/
theorem close_final_alg {x L97 ν Sx K34 K35 hb : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100)
    (hL97 : L97 ≤ 1) (hν97 : L97 ≤ ν) (hν0 : 0 ≤ ν) (hS0 : 0 ≤ Sx)
    (hS80 : 80 * Sx ≤ K34) (hK34 : 1 ≤ K34) (hK35 : 2 * K34 ≤ K35)
    (hup : hb ≤ 40 * Sx * ν * (1 + x * L97 / 40 + x / 10) + x * L97 / 40) :
    hb ≤ K35 * ν := by
  have hη1 : x * L97 / 40 ≤ x * ν / 40 := by
    have := mul_le_mul_of_nonneg_left hν97 hx0
    linarith only [this]
  have hη2 : x * ν / 40 ≤ ν / 4000 := by
    have := mul_le_mul_of_nonneg_right hx1 hν0
    linarith only [this]
  have hη3 : x * L97 / 40 ≤ 1 / 4000 := by
    have := mul_le_mul_of_nonneg_left hL97 hx0
    linarith only [this, hx1]
  have hfac : 1 + x * L97 / 40 + x / 10 ≤ 6 / 5 := by linarith only [hη3, hx1]
  have hSν : 0 ≤ 40 * Sx * ν := by positivity
  have h1 : 40 * Sx * ν * (1 + x * L97 / 40 + x / 10) ≤ 48 * (Sx * ν) := by
    have := mul_le_mul_of_nonneg_left hfac hSν
    linarith only [this]
  have h2 : 48 * (Sx * ν) ≤ (3 / 5) * (K34 * ν) := by
    have := mul_le_mul_of_nonneg_right hS80 hν0
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_right hK35 hν0
  have h4 := mul_le_mul_of_nonneg_right hK34 hν0
  linarith only [hup, h1, h2, h3, h4, hη1, hη2, hν0]

/-- **Close pairs, pointwise** (PDF p. 37): for `c̃ ∈ U_s ∩ B̃_mid` the box average along the
shift of `a₂` of `g_s(f(a₁))` is `≤ L_N(1/3,0.035)ν_s(a₁)`. Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3` on the windows `R ∈ [R_min, R_n]`
(`ap_window_hyps_of_mem_sl_Bmid` with `e_L = L_N(1/3,−4.3)`, `M_pow_mul_le_lam_mul_boxRmin` with
`M_q = L_N(1/3,4.1)` since
`E_q² ≤ q L_N(1/3,4.1) ≤ |b₂a₁−a₂b₁| L_N(1/3,4.1)`), `box_window` with `lo = 0`
(`bx_pt_up`), and the numerics `close_num`, `prodΔ_le` (`ln m ≤ 0.51Λ_{2/3} + ln q + ...`). -/
theorem boxAvg_gs_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂, ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤ L13 P.N 0.035 * C.νs D w₁ s := by
  classical
  refine (((ap_window_hyps_of_mem_sl_Bmid hC).and (M_pow_mul_le_lam_mul_boxRmin.and
    (M_pow_le_lam_mul_boxRmin_numeric.and (box_shift_numeric.and (boxW0_bounds.and
    (gU_gV_mem_Icc.and ((latBoxPrim_card_ν_tn_bounds hC).and
        ((lemma_3_5_4b hC.pnt hC.brunTitchmarsh).and
    ((abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and (exp_neg_llN_sq_small.and
    lam_bounds)))))))))).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨hap, hwl, ⟨-, hnum⟩, ⟨hL, h27, h32, -, -, h7⟩, hbp, hgUV, hnu, h4b, hcont,
    ⟨-, hs2, -⟩, hlsz⟩, -, hch⟩ C hCP D A hset w₂ hw₂ w₁ hw₁ s c hc
  subst hCP
  have hset' := hset
  -- membership in class B
  obtain ⟨hw₁e, hw₁cl⟩ := Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)
  have hw₁A : w₁ ∈ A := (Finset.mem_erase.1 hw₁e).2
  have hw₁ne : w₁ ≠ w₂ := (Finset.mem_erase.1 hw₁e).1
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).1
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints (hBqA w hw)
    exact ⟨by omega, by omega, by omega, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₁ hw₁A w₂ hw₂
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w₁ hw₁A
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  have hqpos : 0 < D.q := hqp.pos
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  -- the cross product
  have hcross0 : w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
    intro h0
    have := pair_eq_of_cross_zero (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2)
      (by omega) (by omega) hab1 hab2 h0
    exact hw₁ne (Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this))
  have hql : (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
    unfold PolyCtx.lam
    refine dvd_mul_of_dvd_right ?_ _
    have h1 := hlatw w₁ hw₁A
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hqcr : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
    have h1 := hlatw w₁ hw₁A
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hqle : (D.q : ℝ) ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
    have h1 : (D.q : ℤ) ≤ |w₂.2 * w₁.1 - w₂.1 * w₁.2| :=
      Int.le_of_dvd (abs_pos.2 hcross0) ((dvd_abs _ _).2 hqcr)
    have h2 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) = |w₂.2 * w₁.1 - w₂.1 * w₁.2| :=
      Int.natCast_natAbs _
    have : (D.q : ℤ) ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by rw [h2]; exact h1
    exact_mod_cast this
  -- the window hypothesis
  have hEsq : (C.P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * L13 C.P.N 4.1 :=
    (C.Efun_sq_le hP hL hBq hqQ).trans
      (mul_le_mul_of_nonneg_right hqle (exp_pos _).le)
  have hlow := hwl C rfl D A hset' w₁ hw₁A w₂ hw₂ (L13 C.P.N 4.1) (L13 C.P.N (-4.3))
    (exp_pos _) (exp_pos _) hEsq (fun r hr' => close_window_num C.P hL hnum r hr')
  obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w₁ hw₁A w₂ hw₂ hcross0
    (L13 C.P.N (-4.3)) (exp_pos _) hlow s c hc
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  obtain ⟨hlam0, -, -⟩ := hlsz C rfl D A hset' w₁ hw₁A w₂ hw₂ hcross0
  obtain ⟨hm0, hmle⟩ := C.mAPs_facts D w₁ w₂ s hqpos hql hlam0
  -- sizes
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hΛ := hL.lam
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hMpair1 : (1 : ℝ) ≤ Mpair C.P.N := by
    unfold Mpair
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (exp_pos _)).ne'
  have hcr1 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
    have h := hw₁cl
    have e : w₂.2 * w₁.1 - w₁.2 * w₂.1 = w₂.2 * w₁.1 - w₂.1 * w₁.2 := by ring
    rw [e] at h
    have hE2 : (0 : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by positivity
    have : (C.P.Efun D.q : ℝ) ^ 2 / Mpair C.P.N ≤ (C.P.Efun D.q : ℝ) ^ 2 :=
      div_le_self hE2 hMpair1
    exact (le_of_lt h).trans this
  have hcr2 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) ≤ (D.q : ℝ) * L13 C.P.N 4.1 :=
    hcr1.trans (C.Efun_sq_le hP hL hBq hqQ)
  have hprod := C.prodΔ_le hP hL hch hNH' (hBqA w₁ hw₁A)
  have hprod0 : 0 ≤ ((∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| : ℤ) : ℝ) := by
    exact_mod_cast Finset.prod_nonneg fun t _ => abs_nonneg _
  have hmR : (C.mAPs D w₁ w₂ s : ℝ) ≤ 3 * exp (0.51 * Lambda23 (C.P.N : ℝ)) *
      ((D.q : ℝ) * L13 C.P.N 4.1) := by
    have h1 : (C.mAPs D w₁ w₂ s : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := by exact_mod_cast hmle
    rw [C.lam_natAbs_real D w₁ w₂] at h1
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hcr2
      (Nat.cast_nonneg _) (by positivity)
  -- the tuned parameters
  obtain ⟨hTu1, hTu2, hTy1, hTy2, hTy3, hTu4, -⟩ := C.tn_good hP hL hNH' (hBqA w₁ hw₁A) s
  have hu10 : (10 : ℝ) ≤ ((C.tn D w₁ s).1 : ℝ) := (le_max_left _ _).trans hTu1
  have hu30 : Ups (C.P.N : ℝ) / 30 ≤ ((C.tn D w₁ s).1 : ℝ) := (le_max_right _ _).trans hTu1
  obtain ⟨hnum1, hnum2, hnum3⟩ := close_num hP hL hj hqb hu10 hu30 hTu4 hTy1 hTy2 hTy3
  set u' := closeU (C.P.N : ℝ) (C.tn D w₁ s).2 with hu'
  set Sx : ℝ := sqrt ((C.tn D w₁ s).1 : ℝ) * ((u' : ℝ) + 1) *
    (3 * ((u' : ℝ) + 1) * log ((C.tn D w₁ s).2 : ℝ)) ^ u' with hSx
  obtain ⟨hadm, hXpos, hlogX, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w₁ (hmem w₁ hw₁A).1 s
  have hS0 : 0 ≤ Sx := by
    have : 0 ≤ log ((C.tn D w₁ s).2 : ℝ) := by
      refine log_nonneg ?_
      have h1 : (2 : ℝ) ^ 100 ≤ ((C.tn D w₁ s).2 : ℝ) := by
        exact_mod_cast hy100
      exact le_trans (by norm_num) h1
    rw [hSx]; positivity
  have hν0 := C.νs_nonneg D w₁ s
  set ν := C.νs D w₁ s with hν
  have hν97 : L13 C.P.N (-0.97) ≤ ν := by
    have := (hnu C rfl D A hset').2.1 w₁ (hmem w₁ hw₁A).1
    cases s
    · exact this.2
    · exact this.1
  -- `ν(z₀) ≤ 2ν`
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) = (C.Z0c D w₁ s c : ℝ) := by
    exact_mod_cast hz0Z
  have hz0pos : (0 : ℝ) < (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) := by
    rw [hz0R]; exact_mod_cast hZpos
  have hnuz : nu ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) (C.tn D w₁ s).2 (C.tn D w₁ s).1 ≤ 2 * ν := by
    have h2 := hcont _ _ hadm _ hXpos (hlogX.trans (by norm_num)) _ hclose
    rw [← C.νs_eq D w₁ s] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : exp (-28 * C.P.llN ^ 2) ≤ 1 := by
      have : exp (-28 * C.P.llN ^ 2) ≤ exp 0 :=
        exp_le_exp.2 (by have := sq_nonneg C.P.llN; linarith only [this])
      simpa using this
    have h5 := mul_le_mul_of_nonneg_right h4 hν0
    have hνdef : ν = C.νs D w₁ s := rfl
    linarith only [h3, h5, hνdef]
  -- box parameters
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hCb1 : (1 : ℤ) ≤ max |w₁.1| |w₁.2| :=
    le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
  have hCb1r : (1 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
  set Cb : ℝ := ((max |w₁.1| |w₁.2| : ℤ) : ℝ) with hCb
  set W₀ : ℕ := C.boxW0 D w₂ with hW₀
  have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
  have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
  have hYpos : 0 < Cb ^ C.boxN D := by linarith only [hCbn]
  have hWpos : (0 : ℝ) < W₀ := by linarith only [hW0r]
  have hRminle : (C.boxRmin D w₁ w₂ : ℝ) ≤
      exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
      positivity)
    calc (C.boxRmin D w₁ w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
      _ = _ := by ring
  have hone : 1 ≤ exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h1 : exp (32 * C.P.llN ^ 2) ≤ (W₀ : ℝ) * Cb ^ C.boxN D := by
      calc exp (32 * C.P.llN ^ 2) ≤ W₀ := hpar1
        _ = (W₀ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (W₀ : ℝ) * Cb ^ C.boxN D := mul_le_mul_of_nonneg_left hCbn hWpos.le
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add, show (-32 * C.P.llN ^ 2 + 32 * C.P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
    calc (1 : ℝ) = exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  have hRmin1 : 1 ≤ C.boxRmin D w₁ w₂ := by
    have h : (1 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
        ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
      have e : exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) =
          exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
            ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by ring
      rw [← e]; exact hone
    unfold PolyCtx.boxRmin
    exact Nat.le_floor (by rw [Nat.cast_one]; exact h)
  have hx1 : exp (-27 * C.P.llN ^ 2) ≤ 1 / 100 := h27
  have hu1 : 1 ≤ u' := by rw [hu']; unfold closeU; omega
  obtain ⟨hQ, -⟩ := bx_Q_alg (x := exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone
    (by linarith only [h32])
  have hεP : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * Cb / W₀ ≤
      exp (-27 * C.P.llN ^ 2) * L13 C.P.N (-0.97) / 40 := by
    have h1 := hpar3
    linarith only [h1, h7]
  have hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1 := by
    have hgg := hgUV C rfl D A hset' w₁ hw₁A
    intro m
    cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2 := by
    intro hs'
    subst hs'
    exact C.sl_dvd D hcS (hmem w₁ hw₁A).1
  -- the window bound
  have hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
        avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R ≤
          40 * Sx * ν := by
    intro hnb R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    obtain ⟨hA4, -, -, hXe, hHX⟩ := hAP hnb R hR
    exact close_avg_core hP hL h4b hA4 hm0 (le_trans hRmin1 hR1)
      (by exact_mod_cast hz0pos) hXe hHX hmR hu1 hnum1 hnum2 hnuz hx1
  -- assemble
  have hΛ0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith only [hΛ]
  have hL97 : L13 C.P.N (-0.97) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hΛ0])
  have hup := C.bx_pt_up D w₁ w₂ s c (Rn := C.boxRn D w₁ w₂) (Rmin := C.boxRmin D w₁ w₂)
    (hi := 40 * Sx * ν) (Cb := Cb) (ρ' := exp (-27 * C.P.llN ^ 2) / 10)
    (η' := exp (-27 * C.P.llN ^ 2) * L13 C.P.N (-0.97) / 40)
    hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb hq0 hqf hql hg
    (mul_nonneg (by linarith only [hS0]) hν0) (by positivity)
    (div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (by norm_num)) hZpos hzero hav hQ hεP
  have hK34 : 1 ≤ L13 C.P.N 0.034 := by
    unfold L13; exact one_le_exp (by linarith only [hΛ0])
  have hK35 : 2 * L13 C.P.N 0.034 ≤ L13 C.P.N 0.035 := by
    have e : L13 C.P.N 0.035 = L13 C.P.N 0.034 * exp (0.001 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ exp (0.001 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.001 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ L13 C.P.N 0.034 by linarith only [hK34])
    linarith only [this]
  have hS80 : 80 * Sx ≤ L13 C.P.N 0.034 := by
    have e : 80 * Sx = 80 * sqrt (((C.tn D w₁ s).1 : ℕ) : ℝ) * ((u' : ℝ) + 1) *
        (3 * ((u' : ℝ) + 1) * log (((C.tn D w₁ s).2 : ℕ) : ℝ)) ^ u' := by
      rw [hSx]; ring
    rw [e]; exact hnum3
  exact close_final_alg hx0 hx1 hL97 hν97 hν0 hS0 hS80 hK34 hK35 hup

/-- **Close pairs, one side** (PDF p. 37): Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3` along the box shift of `a₂` gives, for
`0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`,
`E_{U_s}[·_{a₁}·_{a₂}] ≤ L_N(1/3,0.04) ν_s(a₁) E_{U_s}[·_{a₂}] + 3L_N(1/3,−5)`
(the two sides multiply to the paper's `L_N(1/3,0.08)`). Assembled from the pointwise bound
`boxAvg_gs_le_of_classB` (the box shift of `a₂`, as in `E0_gs_mul_le_of_APAdmissible`).

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). The additive `3L_N(1/3,−5)` is the box-shift
error of `E0_gs_mul_le_of_APAdmissible`, the tail the paper writes as `+2L_N(1/3,−5)` on this
single-side
second moment (PDF p. 36); it is absorbed in the aggregate sum of `lemma_4_4_1`. A purely
multiplicative form would be a strengthening beyond the paper, not a return to it. -/
theorem E0_gs_mul_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂, ∀ s : Bool,
      C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) ≤
        L13 P.N 0.04 * C.νs D w₁ s * C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) +
          3 * L13 P.N (-5) := by
  refine ((boxAvg_gs_le_of_classB hC).and (boxδ_mem_Ls_fixes_f.and (exists_E0_sl_boxAvg_bounds.and
    (Z0_sl_pos_and_tails_le.and (box_shift_numeric.and gU_gV_mem_Icc))))).mono ?_
  rintro P hP ⟨hpt, hleg, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV⟩ C hCP D A hset w₂ hw₂
    w₁ hw₁ s
  subst hCP
  have hset' := hset
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg1 := hgUV C rfl D A hset' w₁ hw₁A
  have hgg2 := hgUV C rfl D A hset' w₂ hw₂
  have hΦ1 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg1.2 _
    · exact hgg1.1 _
  have hΦ2 : ∀ c, C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg2.2 _
    · exact hgg2.1 _
  have hΦ12 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈
      Set.Icc (0 : ℝ) 1 := fun c => Icc01_mul (hΦ1 c) (hΦ2 c)
  obtain ⟨hlegit, -, -, -⟩ := hleg C rfl D A hset' w₂ hw₂ s
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ12
  have hν0 := C.νs_nonneg D w₁ s
  have hel' : el ≤ 1 / 100 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hfac : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) * C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2)) c := by
    intro c
    unfold PolyCtx.boxAvg
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2) *
        C.gs D w₂ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2) =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) *
        C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2)
    rw [(hlegit x hx).2.2 c]
    ring
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤
      (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := by
    intro c hc hcB
    have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
    rw [hfac c]
    have h := hpt C rfl D A hset' w₂ hw₂ w₁ hw₁ s c hcm
    have h2 := (hΦ2 c).1
    nlinarith [mul_le_mul_of_nonneg_left h h2]
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ12 c).2
  have hB0 : ∀ c, 0 ≤ (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := fun c => by
    have h := (hΦ2 c).1
    exact mul_nonneg (mul_nonneg (exp_pos _).le hν0) h
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1 hB0
  have hBE : C.E0 (C.sl D s) (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) =
      L13 C.P.N 0.035 * C.νs D w₁ s *
        C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_const_mul _ _ _
  rw [hBE] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have hLam : 0 < Lambda13 (C.P.N : ℝ) := by have := hL.lam; linarith
  have hK : exp el * L13 C.P.N 0.035 ≤ L13 C.P.N 0.04 := by
    have h1 : exp el ≤ L13 C.P.N 0.005 := by
      unfold L13
      refine exp_le_exp.2 ?_
      have := hL.lam
      nlinarith
    calc exp el * L13 C.P.N 0.035 ≤ L13 C.P.N 0.005 * L13 C.P.N 0.035 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = L13 C.P.N 0.04 := by rw [L13_mul]; norm_num
  have hKν : exp el * (L13 C.P.N 0.035 * C.νs D w₁ s) ≤ L13 C.P.N 0.04 * C.νs D w₁ s := by
    nlinarith [mul_le_mul_of_nonneg_right hK hν0]
  have := close_asm_alg (E := C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)))
    (a := C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)))
    (Kp := L13 C.P.N 0.035 * C.νs D w₁ s) (K := L13 C.P.N 0.04 * C.νs D w₁ s)
    hel' hε50
    (C.E0_nonneg fun c _ => (hΦ2 c).1) hKν hm1
    (by nlinarith [hgl, hP0])
  exact this

/-- **L4.4(1) `P₀` part (close pairs, class (iii))** (PDF p. 37): Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3`, for `0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`:
`E[X_{a₁}X_{a₂}] ≤ L_N(1/3,0.08)ν₁ν₂(a₁)E[X_{a₂}] + 15L_N(1/3,−5)` (from the two one-sided
bounds, `close_prod_alg`).

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). The additive `15L_N(1/3,−5)` is the paper's
single-side box-shift tail (`+2L_N(1/3,−5)`, PDF p. 36) propagated to the two-sided product; it is
absorbed in the aggregate sum of `lemma_4_4_1`. A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. -/
theorem E2_Xa_mul_le_of_classB_P0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂,
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        L13 P.N 0.08 * C.νν D w₁ * C.E2 (C.sliceS D) (C.sliceO D) (C.Xa D w₂) +
          15 * L13 P.N (-5) := by
  refine (((E0_gs_mul_le_of_classB hC).and gU_gV_mem_Icc).and L13_neg_five_le_hundredth).mono ?_
  intro P hP ⟨⟨h, hg⟩, hε⟩ C hCP D A hset w₂ hw₂ w₁ hw₁
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hgU1, hgV1⟩ := hg C hCP D A hset w₁ hw₁A
  obtain ⟨hgU2, hgV2⟩ := hg C hCP D A hset w₂ hw₂
  have hS : C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) ≤
      L13 P.N 0.04 * C.ν1 D w₁ * C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) +
        3 * L13 P.N (-5) :=
    h C hCP D A hset w₂ hw₂ w₁ hw₁ true
  have hO : C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) ≤
      L13 P.N 0.04 * C.ν2 D w₁ * C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) +
        3 * L13 P.N (-5) :=
    h C hCP D A hset w₂ hw₂ w₁ hw₁ false
  have mS := C.E0_mem_Icc (U := C.sliceS D) (φ := fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) *
    C.gU D w₂ (C.f c w₂.1 w₂.2)) fun c => Icc01_mul (hgU1 _) (hgU2 _)
  have mO := C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) *
    C.gV D w₂ (C.f c w₂.1 w₂.2)) fun c => Icc01_mul (hgV1 _) (hgV2 _)
  have a2 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgU2 _).1
  have b2 : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgV2 _).1
  have hL4 : 0 ≤ L13 P.N 0.04 := (exp_pos _).le
  have hε0 : 0 ≤ L13 P.N (-5) := (exp_pos _).le
  have key := close_prod_alg mS.1 mO.1
    (mul_nonneg (mul_nonneg hL4 (C.ν1_nonneg D w₁)) a2)
    (mul_nonneg (mul_nonneg hL4 (C.ν2_nonneg D w₁)) b2) hε0 (by linarith only [hε])
    mS.2 mO.2 hS hO
  rw [C.E2_Xa_mul, C.E2_Xa]
  have : L13 P.N 0.08 = L13 P.N 0.04 * L13 P.N 0.04 := by rw [L13_mul]; norm_num
  unfold PolyCtx.νν
  rw [this]
  linarith only [key, show L13 P.N 0.04 * C.ν1 D w₁ * C.E0 (C.sliceS D)
      (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) *
      (L13 P.N 0.04 * C.ν2 D w₁ * C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2))) =
      L13 P.N 0.04 * L13 P.N 0.04 * (C.ν1 D w₁ * C.ν2 D w₁) *
      (C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) *
        C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2))) by ring]

/-! ### The `E_sk` bound: reduction to the two one-sided shifts -/

/-- **Pointwise upper bound for the box average, general one-variable function.** As
`bx_pt_abs_up`, with `w̃_{y,u}` replaced by an arbitrary `Φ : ℤ → ℝ` (the weight times an event
indicator, as in Lemma 3.6(3)). -/
theorem bx_pt_abs_gen (n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Φ : ℤ → ℝ)
    (Fz : ℤ → ℝ)
    {hi Cb ρ' η' : ℝ} (hFz : ∀ z, Fz z = Φ (Z + lS * z))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, Φ (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn,
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ hi * (1 + η' + ρ') + η' := by
  classical
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R =
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) := by
    intro R
    have hsum : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, Fz z = ∑ t ∈ Finset.Icc (-(R : ℤ)) R, G t := by
      by_cases h : 0 ≤ lS
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFz, hG, hmA, abs_of_nonneg h, hZnat]
      · push Not at h
        rw [← bx_sum_neg R G]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e : Z + lS * z = Z + -lS * -z := by ring
        rw [hFz, hG, hmA, abs_of_neg h, hZnat, e]
    unfold winAvg
    rw [hsum]
    simp only [hG]
  have hrhs : 0 ≤ hi * (1 + η' + ρ') + η' := by positivity
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]
    have hs0 : (∑ v ∈ boxZ n W₀,
        Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero' _
    rw [hs0, zero_div]
    exact hrhs
  · have hav' := hav hbad
    have hRb : IntegerFactorization.boxRn n a b W₀ = Rn := hRn.symm
    have hbw := box_window n a b W₀ hn1 ha hb hab hW Rmin (hRb ▸ hRmin) Fz hFz01
      0 hi le_rfl (fun R h1 h2 => by
        have h := hav' R (Finset.mem_Icc.2 ⟨h1, hRb ▸ h2⟩)
        rw [← hwin R] at h
        exact ⟨winAvg_nonneg (fun z => (hFz01 z).1) R, h⟩)
    have hη' : boxEta n a b W₀ = 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by
      unfold boxEta; rw [hCb]
    have hρ' : boxRho n a b W₀ Rmin = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by
      unfold boxRho; rw [hCb]; ring
    have hE : (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) = boxEf n W₀ (fun w => Fz (boxS n a b w)) := rfl
    rw [hE]
    refine hbw.1.trans ?_
    rw [hη', hρ']
    have h1 : hi * (1 + 9 * (n : ℝ) * (n + 1) * Cb / W₀ +
        1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1)) ≤ hi * (1 + η' + ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) hhi
    linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- General one-sided version of `bx_pt_up`: the one-variable function `ψ` (applied to
`f_{c̃}(a₁)`) agrees along the shift with `Φ(Z₀ + λ_s S)`. -/
theorem bx_pt_gen (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (ψ Φ : ℤ → ℝ)
    {n W₀ Rmin Rn : ℕ} {hi Cb ρ' η' : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hψ : ∀ S : ℤ, ψ (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S))
    (hΦ : ∀ z : ℤ, Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) ∈ Set.Icc (0 : ℝ) 1)
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      Φ (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          Φ (((C.Z0c D w₁ s c).toNat : ℤ) + (C.mAPs D w₁ w₂ s : ℤ) * t) ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => ψ (C.f c' w₁.1 w₁.2)) c ≤
      hi * (1 + η' + ρ') + η' := by
  classical
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have key := bx_pt_abs_gen n W₀ Rmin Rn w₁.1 w₁.2 (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s)
    (C.mAPs D w₁ w₂ s) (D.q : ℤ) Φ (fun z => Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z))
    (fun z => rfl) hΦ hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hhi hρ hη hzero hav hQ hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => ψ (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀, Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show ψ (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact hψ _
  rw [hbox]
  exact key

end PolyCtx

/-- The parameter `u′ = ⌈0.52 Λ_{2/3}(N)/ln(y/2)⌉ + 4` of Lemma 3.6(3) for `E_sk` (PDF p. 37). -/
noncomputable def eskU (N : ℝ) (y : ℕ) : ℕ := ⌈0.52 * Lambda23 N / log ((y : ℝ) / 2)⌉₊ + 4

/-- **Numerics of the `E_sk` bound** (PDF p. 37): for `y = y_{s,a₁}`, `u₀ = u_{s,a₁}` (tuned
parameters at a node with `q ∈ I_j`) and `u′ = eskU = ⌈0.52Λ_{2/3}/ln(y/2)⌉ + 4`, one has
`u′ ≤ 2u₀`, `(y/2)^{u′} ≥ q B e^{0.52Λ_{2/3}}` (from `(y/2)³ ≥ qB`,
`ln q ≤ (16/9 + 10⁻³) ln y(j)`) and `80√u₀ (u′+1)(3(u′+1) ln y)^{u′} ≤ L_N(1/3, 0.034)`
(from `u′ ≤ 0.031Υ`). -/
theorem esk_num {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) {y u₀ : ℕ} (hu10 : (10 : ℝ) ≤ u₀) (hu0 : Ups (P.N : ℝ) / 30 ≤ u₀)
    (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * Ups (P.N : ℝ))
    (hy1 : (P.ycap j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y) (hy2 : (y : ℝ) ≤ P.ycap j)
    (hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) :
    eskU (P.N : ℝ) y ≤ 2 * u₀ ∧
    (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ eskU (P.N : ℝ) y ∧
    80 * sqrt (u₀ : ℝ) * ((eskU (P.N : ℝ) y : ℝ) + 1) *
      (3 * ((eskU (P.N : ℝ) y : ℝ) + 1) * log (y : ℝ)) ^ eskU (P.N : ℝ) y ≤
        L13 P.N 0.034 := by
  have hΛ := hL.lam
  have hU := hL.U
  have hlam2 := hL.lamloglog
  have hll := hL.loglog
  obtain ⟨e1, e2⟩ := hL.scales
  have hLm := Lm_eq_Ups_ll hL.one_lt_log
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨hYk17, hYk, -⟩ := Params.Yk_facts hP hL (k := min (j + 2) P.J)
  have hYk17' : 17 * Lambda13 (P.N : ℝ) ≤ log (P.ycap j : ℝ) := hYk17
  have hYk' : log (P.ycap j : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := hYk
  clear hYk17 hYk
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hlogy1 : 0.99 * log (P.B : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hB0 _) hy3
    rwa [Real.log_rpow hB0] at this
  have hycap : (0 : ℝ) < P.ycap j := lt_of_lt_of_le hy0 hy2
  have hlyc : 0.999 * log (P.ycap j : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hycap _) hy1
    rw [Real.log_rpow hycap] at this; linarith
  have hly_yc : log (y : ℝ) ≤ log (P.ycap j : ℝ) := log_le_log hy0 hy2
  have hratio := Params.log_ratio hP hL hj hq
  have hlyc0 : 0 < log (P.ycap j : ℝ) := by linarith
  rw [div_le_iff₀ hlyc0] at hratio
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hq
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hBy : log (P.B : ℝ) ≤ log (P.ycap j : ℝ) :=
    log_le_log hB0 (by exact_mod_cast Params.B_le_ycap hP hL j)
  have hl2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlogy_div : log ((y : ℝ) / 2) = log (y : ℝ) - log 2 := Real.log_div hy0.ne' (by norm_num)
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith [hL.one_lt_log]
  unfold eskU L13
  generalize Lambda13 (P.N : ℝ) = Λ at *
  generalize Lambda23 (P.N : ℝ) = M at *
  generalize Ups (P.N : ℝ) = U at *
  have hΛ9 : (10 : ℝ) ^ 9 ≤ Λ := by nlinarith
  have hly : 17 * Λ ≤ log (y : ℝ) := by linarith
  have hL2 : 16.9 * Λ ≤ log ((y : ℝ) / 2) := by rw [hlogy_div]; linarith
  have hL2pos : 0 < log ((y : ℝ) / 2) := by linarith
  -- the parameter `u′`
  have hM0 : 0 ≤ M := by rw [e2]; positivity
  have hx0 : 0 ≤ 0.52 * M / log ((y : ℝ) / 2) := by positivity
  have hxle : 0.52 * M / log ((y : ℝ) / 2) ≤ 0.0308 * U := by
    rw [div_le_iff₀ hL2pos, e2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ U by linarith) (sub_nonneg.2 hL2)]
  have hx5 : 0.52 * M ≤ (0.52 * M / log ((y : ℝ) / 2)) * log ((y : ℝ) / 2) := by
    rw [div_mul_cancel₀ _ hL2pos.ne']
  generalize hxdef : 0.52 * M / log ((y : ℝ) / 2) = x at *
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = ⌈x⌉₊ + 4 := ⟨_, rfl⟩
  rw [← hu']
  have hu'1 : (u' : ℝ) ≤ x + 5 := by
    rw [hu']
    have := Nat.ceil_lt_add_one hx0
    push_cast; linarith
  have hu'2 : x + 4 ≤ (u' : ℝ) := by
    rw [hu']
    have := Nat.le_ceil x
    push_cast; linarith
  have hu'U : (u' : ℝ) ≤ 0.031 * U := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (u' : ℝ) ≤ 2 * (u₀ : ℝ) := by linarith
    exact_mod_cast this
  · -- `(y/2)^{u'} ≥ q B e^{0.52 Λ_{2/3}}`
    have h3 : log (q : ℝ) + log (P.B : ℝ) ≤ 3 * log ((y : ℝ) / 2) := by
      rw [hlogy_div]; linarith
    have h4 : log (q : ℝ) + log (P.B : ℝ) + 0.52 * M ≤ (u' : ℝ) * log ((y : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right hu'2 hL2pos.le
      linarith
    have e : ((y : ℝ) / 2) ^ u' = exp ((u' : ℝ) * log ((y : ℝ) / 2)) := by
      calc ((y : ℝ) / 2) ^ u' = (exp (log ((y : ℝ) / 2))) ^ u' := by
            rw [Real.exp_log (by positivity)]
        _ = _ := by rw [← Real.exp_nat_mul]
    have e2' : (q : ℝ) * P.B * exp (0.52 * M) =
        exp (log (q : ℝ) + log (P.B : ℝ) + 0.52 * M) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hq0, Real.exp_log hB0]
    rw [e, e2']
    exact exp_le_exp.2 h4
  · -- `80√u₀(u'+1)(3(u'+1) ln y)^{u'} ≤ L(1/3, 0.034)`
    have hlyM : log (y : ℝ) ≤ 0.3344 * M := by linarith
    exact close_S_alg hΛ9 hU hll hLm e1 e2 hlogN0 hu4 hu10 hu'U (by linarith) hlyM

/-- Numerics of the `E_sk` bound, as `L_N` comparisons (`Λ_{1/3} ≥ 10⁴`, `Λ_{2/3} = Υ Λ_{1/3}`,
`Υ ≥ 10⁶`). -/
theorem esk_numeric : EvParams fun P =>
    L13 P.N (-5) ≤ L13 P.N (-0.89) * L13 P.N (-0.97) ∧ 1000 * L23 P.N (-7) ≤ L13 P.N (-1.86) ∧
    3 * L13 P.N (-0.896) ≤ L13 P.N (-0.89) ∧ 106 / 100 * L13 P.N (-0.89) ≤ L13 P.N (-0.86) ∧
    104 / 100 * L13 P.N (-0.86) ≤ L13 P.N (-0.85) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN _
  subst hPN
  have hΛ := hL.lam
  have hU := hL.U
  obtain ⟨-, e2⟩ := hL.scales
  have hM : (10 : ℝ) ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_le_mul_of_nonneg_right hU (by linarith)
  have hstep : ∀ a b : ℝ, 0 ≤ b - a → 1 + (b - a) * Lambda13 (P.N : ℝ) ≤
      exp (b * Lambda13 (P.N : ℝ)) / exp (a * Lambda13 (P.N : ℝ)) := by
    intro a b hab
    rw [← Real.exp_sub]
    have := Real.add_one_le_exp ((b - a) * Lambda13 (P.N : ℝ))
    rw [show b * Lambda13 (P.N : ℝ) - a * Lambda13 (P.N : ℝ) =
      (b - a) * Lambda13 (P.N : ℝ) by ring]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [L13_mul]; unfold L13
    exact exp_le_exp.2 (by norm_num; nlinarith)
  · have h1 : 1000 * exp (-7 * Lambda23 (P.N : ℝ)) ≤ exp (-1.86 * Lambda13 (P.N : ℝ)) := by
      have h2 : exp (-7 * Lambda23 (P.N : ℝ)) * exp (5 * Lambda13 (P.N : ℝ)) ≤
          exp (-1.86 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      have h3 : (1000 : ℝ) ≤ exp (5 * Lambda13 (P.N : ℝ)) := by
        have := Real.add_one_le_exp (5 * Lambda13 (P.N : ℝ)); linarith
      nlinarith [exp_pos (-7 * Lambda23 (P.N : ℝ))]
    exact h1
  · have h1 : (3 : ℝ) ≤ exp (0.006 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.006 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.89) = L13 P.N (-0.896) * exp (0.006 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.896) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]
  · have h1 : (2 : ℝ) ≤ exp (0.03 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.03 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.86) = L13 P.N (-0.89) * exp (0.03 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.89) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]
  · have h1 : (2 : ℝ) ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.01 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.85) = L13 P.N (-0.86) * exp (0.01 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.86) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]

/-- Assembly of the `E_sk` one-sided bound: `E ≤ K a + 2ε` from the box mixture
`e^{−el} E − ε ≤ M`, `M ≤ K′ a + ε` (`el ≤ 1/100`) and the slack `1.02 K′ a + 0.04 ε ≤ K a`. -/
theorem esk_asm2 {E M a Kp K ε el : ℝ} (hel : el ≤ 1 / 100) (hε0 : 0 ≤ ε)
    (hK : 102 / 100 * Kp * a + 4 / 100 * ε ≤ K * a)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ Kp * a + ε) (hKp : 0 ≤ Kp * a) :
    E ≤ K * a + 2 * ε := by
  have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
  have h1 : E ≤ exp el * (M + ε) := by
    have h2 : exp (-el) * E ≤ M + ε := by linarith
    calc E = exp el * (exp (-el) * E) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ exp el * (M + ε) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hexp : exp el ≤ 102 / 100 := by
    have h4 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos el).le
    nlinarith [exp_pos el]
  have h5 : exp el * (M + ε) ≤ exp el * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h6 : exp el * (Kp * a + 2 * ε) ≤ 102 / 100 * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_right hexp (by linarith)
  nlinarith [h1, h5, h6, hK]

/-- The pointwise numerics of `E_sk`: `2 A ν (1 + η′ + ρ′) + η′ ≤ K ν` when `3A ≤ K`,
`η′ ≤ Kν/100`, `η′, ρ′ ≤ 1/1000`. -/
theorem esk_boxpt_alg {A K ν η ρ : ℝ} (hA : 0 ≤ A) (hν : 0 ≤ ν) (h3 : 3 * A ≤ K)
    (hη0 : 0 ≤ η) (_hρ0 : 0 ≤ ρ) (hη : η ≤ K * ν / 100) (hη1 : η ≤ 1 / 1000)
    (hρ : ρ ≤ 1 / 1000) : 2 * A * ν * (1 + η + ρ) + η ≤ K * ν := by
  have h1 : 2 * A * ν * (1 + η + ρ) ≤ 2 * A * ν * (1002 / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 3 * A * ν ≤ K * ν := mul_le_mul_of_nonneg_right h3 hν
  have h4 : 0 ≤ A * ν := mul_nonneg hA hν
  nlinarith [h1, h2, hη, h4]

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- `m ↦ 1[∃ p ∈ P_bad(a, Y; y_{s,a}), p ∣ m (/q)] · g_s(m)`: the `E_sk` integrand on side `s`
(`m = f_{c̃}(a)`, divided by `q` on the `S` side). -/
noncomputable def badg (D : NodeData) (w : ℤ × ℤ) (s : Bool) (Yf : ℕ) (m : ℤ) : ℝ :=
  if ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2, (p : ℤ) ∣ (if s then m / (D.q : ℤ) else m)
  then C.gs D w s m else 0

theorem badg_mem (D : NodeData) (w : ℤ × ℤ) (s : Bool) (Yf : ℕ)
    (hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1) (m : ℤ) :
    C.badg D w s Yf m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold badg
  by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2,
      (p : ℤ) ∣ (if s then m / (D.q : ℤ) else m)
  · rw [ite_eq_left h]; exact hg m
  · rw [ite_eq_right h]; exact ⟨le_rfl, zero_le_one⟩

open Classical in
theorem badg_shift (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (Yf : ℕ)
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) (S : ℤ) :
    C.badg D w₁ s Yf (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      (fun z : ℤ => if ∃ p ∈ C.P.Pbad w₁.1 w₁.2 Yf (C.tn D w₁ s).2, (p : ℤ) ∣ z then
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 z : ℝ) else 0)
        (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S) := by
  have hg := C.gs_shift_eq D w₁ w₂ s c S hq0 hqf hql
  unfold badg
  rw [hg]
  have hz : (if s then (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) / (D.q : ℤ)
      else C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) = C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S := by
    cases s
    · simp [PolyCtx.Z0c, PolyCtx.lamS]
    · obtain ⟨u, hu⟩ := hqf rfl
      obtain ⟨v, hv⟩ := hql
      simp only [PolyCtx.Z0c, PolyCtx.lamS, ite_true]
      rw [hu, hv]
      have e1 : ((D.q : ℤ) * u + (D.q : ℤ) * v * S) / D.q = u + v * S := by
        rw [show (D.q : ℤ) * u + (D.q : ℤ) * v * S = (D.q : ℤ) * (u + v * S) by ring]
        exact Int.mul_ediv_cancel_left _ hq0
      have e2 : (D.q : ℤ) * u / D.q = u := Int.mul_ediv_cancel_left _ hq0
      have e3 : (D.q : ℤ) * v / D.q = v := Int.mul_ediv_cancel_left _ hq0
      rw [e1, e2, e3]
  rw [hz]

end PolyCtx

open Classical in
/-- **The window bound for `E_sk`** (PDF p. 37): Lemma 3.6(3) (`h363`) applied to the window of
`w̃(z₀ + m_AP t)` with `X₀ e_L ≤ H`, `H ≤ X₀ e^{-29(ln ln N)²}` (`e_L = L_N(1/3,−1/5)`),
`m ≤ 3 e^{0.51Λ_{2/3}} q L_N(1/3,4.1)`, `q B e^{0.52Λ_{2/3}} ≤ (y/2)^{u′}` and `ν(z₀) ≤ 2ν`:
the bad-prime window average is `≤ 2 L_N(1/3,−0.896) ν`. -/
theorem esk_avg_core {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (h363 : (∀ p, p.Prime → p ∣ P.N → P.B < p) →
      ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ), P.Admissible y₁ u₀ →
        1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
        1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
        (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) →
        |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 →
        1 ≤ mAP → 1 ≤ R → (2 * mAP * R : ℝ) ≤ z₀ / 2 →
        1 ≤ u' → u' ≤ 2 * u₀ → 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u' →
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
            (if ∃ p ∈ P.Pbad a b Yforb y₁, (p : ℤ) ∣ z₀ + mAP * t then
              (wt y₁ u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
          (3 * (u' + 1) * log y₁) ^ u' * L13 P.N (-0.93) * nu z₀ y₁ u₀)
    (hN : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {y u₀ z₀ m R q u' Yf : ℕ} {a b : ℤ} {ν : ℝ}
    (hA4 : APHyp P y u₀ z₀ m) (hgB : (Nat.gcd z₀ m : ℝ) ≤ P.B)
    (ha1 : 1 ≤ a) (haN : a ≤ P.N) (hb1 : 1 ≤ b) (hbN : b ≤ P.N) (hab : Int.gcd a b = 1)
    (hsq : sqrt y ≤ max a b) (hY1 : 1 ≤ Yf) (hYN : (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J))
    (hm0 : 0 < m) (hR : 1 ≤ R) (hz0 : 0 < z₀)
    (hXe : APAsymp.X0 z₀ R m * L13 P.N (-1 / 5) ≤ APAsymp.H m R)
    (hHX : APAsymp.H m R ≤ APAsymp.X0 z₀ R m * exp (-29 * P.llN ^ 2))
    (hmR : (m : ℝ) ≤ 3 * exp (0.51 * Lambda23 (P.N : ℝ)) * ((q : ℝ) * L13 P.N 4.1))
    (hu1 : 1 ≤ u') (hnum1 : u' ≤ 2 * u₀)
    (hnum2 : (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hS : (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' ≤ L13 P.N 0.034)
    (hnuz : nu (z₀ : ℝ) y u₀ ≤ 2 * ν) (hx : exp (-27 * P.llN ^ 2) ≤ 1 / 100) :
    1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (if ∃ p ∈ P.Pbad a b Yf y, (p : ℤ) ∣ (z₀ : ℤ) + (m : ℤ) * t then
          (wt y u₀ ((z₀ : ℤ) + (m : ℤ) * t) : ℝ) else 0) ≤ 2 * L13 P.N (-0.896) * ν := by
  obtain ⟨-, h2y, -, -⟩ := Params.Admissible.facts hP hL hA4.1
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hly0 : 0 ≤ log (y : ℝ) := Real.log_nonneg hy1
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0r : (0 : ℝ) < m := by exact_mod_cast hm0
  have hz0r : (0 : ℝ) < z₀ := by exact_mod_cast hz0
  have hXe' : ((z₀ : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * m * R := by
    unfold APAsymp.X0 APAsymp.H at hXe; exact hXe
  have hHX' : 2 * (m : ℝ) * R ≤ ((z₀ : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    unfold APAsymp.X0 APAsymp.H at hHX; exact hHX
  have heL1 : L13 P.N (-1 / 5) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hL.lam])
  have heL0 : 0 < L13 P.N (-1 / 5) := exp_pos _
  have hL5 : L13 P.N (-1 / 5) * L13 P.N (1 / 5) = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hBlog : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.B : ℝ) := (Params.B_log hP hL).1
  have hB0 : (0 : ℝ) < P.B := (Params.B_log hP hL).2.2
  have hBge : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ P.B := by
    calc _ ≤ exp (log (P.B : ℝ)) := exp_le_exp.2 hBlog
      _ = _ := exp_log hB0
  have h27' : 27 * (L13 P.N 4.1 * L13 P.N (1 / 5)) ≤
      (P.B : ℝ) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
    have h1 : (27 : ℝ) ≤ exp 4 := by linarith [exp_four_ge]
    have h2 : 1 ≤ exp (0.01 * Lambda23 (P.N : ℝ)) := by
      refine one_le_exp ?_
      have : 0 ≤ Lambda23 (P.N : ℝ) := by
        obtain ⟨-, e2⟩ := hL.scales
        rw [e2]; exact mul_nonneg (by linarith only [hL.U]) (by linarith only [hL.lam])
      positivity
    have e1 : L13 P.N 4.1 * L13 P.N (1 / 5) = L13 P.N 4.3 := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have hl := hL.lam
    rw [e1]
    calc 27 * L13 P.N 4.3 ≤ exp 4 * L13 P.N 4.3 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (4 + 4.3 * Lambda13 (P.N : ℝ)) := by unfold L13; rw [← exp_add]
      _ ≤ exp (18 * Lambda13 (P.N : ℝ) - 20) := exp_le_exp.2 (by linarith)
      _ ≤ P.B := hBge
      _ = (P.B : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hB0.le
  have hcap : 6 * (m : ℝ) * ((z₀ : ℝ) / (2 * m * R)) ≤ ((y : ℝ) / 2) ^ u' := by
    have h := close_cap_alg hm0r hRr (Nat.cast_nonneg _) (exp_pos _).le (exp_pos _).le
      (exp_pos _).le heL1 heL0 hL5 hXe' hmR h27'
    have e2 : exp (0.52 * Lambda23 (P.N : ℝ)) =
        exp (0.51 * Lambda23 (P.N : ℝ)) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [e2] at hnum2
    exact h.trans hnum2
  have hHz : 2 * (m : ℝ) * R ≤ z₀ / 2 := by
    have h29 : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by
      have : exp (-29 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
        exp_le_exp.2 (by have := sq_nonneg P.llN; linarith only [this])
      linarith only [this, hx]
    have hmR0 : 0 ≤ (m : ℝ) * R := mul_nonneg hm0r.le (by linarith only [hRr])
    have hX0 : (z₀ : ℝ) - m * R ≤ z₀ := by linarith only [hmR0]
    have h30 := mul_le_mul_of_nonneg_right hX0 (exp_pos (-29 * P.llN ^ 2)).le
    have h31 := mul_le_mul_of_nonneg_left h29 hz0r.le
    linarith only [hHX', h30, h31]
  have hb := h363 hN y u₀ a b Yf z₀ R m u' hA4.1 ha1 haN hb1 hbN hab hsq hY1 hYN
    (le_min hgB hA4.2.2.1) hA4.2.2.2 (by omega) hR hHz hu1 hnum1 hcap
  refine hb.trans ?_
  have hL93 : (0 : ℝ) ≤ L13 P.N (-0.93) := (exp_pos _).le
  have h1 : (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' * L13 P.N (-0.93) ≤
      L13 P.N 0.034 * L13 P.N (-0.93) := mul_le_mul_of_nonneg_right hS hL93
  have h2 : L13 P.N 0.034 * L13 P.N (-0.93) = L13 P.N (-0.896) := by
    rw [L13_mul]; norm_num
  rw [h2] at h1
  have h3 := mul_le_mul h1 hnuz (nu_nonneg _ _ _) (exp_pos _).le
  linarith only [h3]

/-- `E_q ≤ N` for `q ∈ (B, Q₀]` (`E_q ≤ q ≤ Q₀ ≤ N`). -/
theorem esk_E_le_N {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) : (P.Efun q : ℤ) ≤ P.N := by
  have h1 := Params.E_le hP hL hBq hqQ
  have h2 : (1 : ℝ) ≤ L13 P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
  have h3 : (q : ℝ) / L13 P.N 6.9 ≤ q := div_le_self (by positivity) h2
  have h4 : (q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans Params.Q0_le_N
  have : (P.Efun q : ℝ) ≤ P.N := by linarith
  exact_mod_cast this

/-- **Coordinates of `a ∈ A_clean`** (PDF p. 37): `a, b ≤ N` (`a ≤ E_q ≤ q ≤ Q₀ ≤ N`) and
`a₁ ≥ ¾E_q > √q > √y(j) ≥ √y_{s,a₁}` (`E_q ≥ ½e^{2Λ̂}√q − 8`, `y(j) ≤ Y_{j+1} < q`), so
`√y_{s,a} ≤ max(a, b)`. -/
theorem coord_le_N_and_sqrt_y_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, w.1 ≤ (P.N : ℤ) ∧ w.2 ≤ (P.N : ℤ) ∧
      ∀ s : Bool, sqrt ((C.tn D w s).2 : ℝ) ≤ max w.1 w.2 := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP D A hset w hw
  subst hCP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hwB
  have hEN := esk_E_le_N hP hL hBq hqQ
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  refine ⟨by omega, by omega, fun s => ?_⟩
  obtain ⟨-, -, -, hTy2, -, -, -⟩ := C.tn_good hP hL hNH' hwB s
  have hyq : (((C.tn D w s).2 : ℕ) : ℝ) ≤ D.q := by
    have h1 : (((C.tn D w s).2 : ℕ) : ℝ) ≤ C.P.ycap D.j := hTy2
    have h2 : C.P.ycap D.j ≤ C.P.Y (D.j + 1) := Params.ycap_le hP hL hj
    have h3 : C.P.Y (D.j + 1) < D.q := hqb.1
    have h4 : (C.P.ycap D.j : ℝ) ≤ D.q := by exact_mod_cast (h2.trans h3.le)
    linarith
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqp.one_lt.le
  have hs1 : (1 : ℝ) ≤ sqrt (D.q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hq1
  obtain ⟨hE, -⟩ := Params.E_two_sided hP hL hBq hqQ
  have hΛ := hP.Λ13h_near
  have hl := hL.lam
  have hexp : (1000 : ℝ) ≤ exp (2 * (C.P.Λ13h : ℝ)) := by
    have := Real.add_one_le_exp (2 * (C.P.Λ13h : ℝ))
    have := abs_le.1 hΛ
    linarith
  have hEq : 500 * sqrt (D.q : ℝ) - 8 ≤ (C.P.Efun D.q : ℝ) := by
    have h5 : 500 * sqrt (D.q : ℝ) ≤ exp (2 * (C.P.Λ13h : ℝ)) / 8 * sqrt (D.q : ℝ) / 2 * 8 := by
      nlinarith
    linarith
  have ha1r : (3 : ℝ) * (C.P.Efun D.q : ℝ) ≤ 4 * (w.1 : ℝ) := by exact_mod_cast a1
  have hsq : sqrt (((C.tn D w s).2 : ℕ) : ℝ) ≤ sqrt (D.q : ℝ) := sqrt_le_sqrt hyq
  have : sqrt (D.q : ℝ) ≤ (w.1 : ℝ) := by nlinarith
  exact (hsq.trans this).trans (by exact_mod_cast le_max_left w.1 w.2)

open Classical in
/-- **`E_sk` pointwise** (PDF p. 37): for `w ∈ A_clean` there is an
AP-admissible partner `w₂ ∈ A_clean` (Lemma 3.6(4)) such that, for every `c̃ ∈ U_s ∩ B̃_mid` and
every forbidden-product `Y_f ≤ N^{J²+2J}`, the box average along the shift of `w₂` of
`1[∃ p ∈ P_bad(a, Y_f; y_{s,a}), p ∣ f(a)(/q)] g_s(f(a))` is `≤ L_N(1/3,−0.89) ν_s(a)`:
Lemma 3.6(3) with `u′ = ⌈0.52Λ_{2/3}/ln(y_{s,a}/2)⌉ + 4` on the windows `R ∈ [R_min, R_n]`
(`ap_pt`, `gcd`, `esk_avg_core`, `esk_num`), `box_window` with `lo = 0` (`bx_pt_gen`). -/
theorem exists_boxAvg_badg_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∃ w₂ ∈ A, ∀ s : Bool, ∀ Yf : ℕ, 1 ≤ Yf →
      (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) → ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤ L13 P.N (-0.89) * C.νs D w s := by
  classical
  refine (((ap_hyps_of_mem_sl_Bmid hC).and <| (gcd_Z0c_mAPs_le hC).and <|
    box_shift_numeric.and <| boxW0_bounds.and <| gU_gV_mem_Icc.and <|
    (latBoxPrim_card_ν_tn_bounds hC).and <| (abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and <|
    (lemma_3_6_3 hC).and <|
    exp_neg_llN_sq_small.and <| lam_bounds.and <| esk_numeric.and <|
    coord_le_N_and_sqrt_y_le).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨hap, hgcd, ⟨hL, h27, h32, -, -, h7⟩, hbp, hgUV, hnu, hcont, h363, ⟨-, hs2, -⟩,
    hlsz, ⟨-, n2, n3, -, -⟩, hcoordN⟩, -, hch⟩ C hCP D A hset w hw
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  obtain ⟨w₂, hw₂, hadm⟩ := hcl.2.2.2.1 w hw
  refine ⟨w₂, hw₂, fun s Yf hY1 hYN c hc => ?_⟩
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).1
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints (hBqA w hw)
    exact ⟨by omega, by omega, by omega, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w hw w₂ hw₂
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w hw
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  obtain ⟨haN, hbN, hsqy⟩ := hcoordN C rfl D A hset' w hw
  have hqpos : 0 < D.q := hqp.pos
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hcross0 : w₂.2 * w.1 - w₂.1 * w.2 ≠ 0 := hadm.cross_ne hE1
  have hqcr : (D.q : ℤ) ∣ w₂.2 * w.1 - w₂.1 * w.2 := by
    have h1 := hlatw w hw
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w.1 - w₂.1 * w.2 =
        w₂.2 * (w.1 - (D.rq : ℤ) * w.2) - w.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hql : (D.q : ℤ) ∣ C.lam D w w₂ := by
    unfold PolyCtx.lam
    exact dvd_mul_of_dvd_right hqcr _
  obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w hw w₂ hw₂ hadm s c hc
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  obtain ⟨hlam0, -, -⟩ := hlsz C rfl D A hset' w hw w₂ hw₂ hcross0
  obtain ⟨hm0, hmle⟩ := C.mAPs_facts D w w₂ s hqpos hql hlam0
  -- sizes
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hΛ := hL.lam
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  -- `|b₂a − a₂b| ≤ E_q² ≤ q L(4.1)`
  have hcr2 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℝ) ≤ (D.q : ℝ) * L13 C.P.N 4.1 := by
    obtain ⟨a1', a2', a3', a4'⟩ := C.ev_box_ints (hBqA w hw)
    obtain ⟨c1', c2', c3', c4'⟩ := C.ev_box_ints (hBqA w₂ hw₂)
    have h1 : |w₂.2 * w.1 - w₂.1 * w.2| ≤ w₂.1 * w.1 :=
      Delta_le (a := w.1) (b := w.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    have h3 : w₂.1 * w.1 ≤ (C.P.Efun D.q : ℤ) * (C.P.Efun D.q : ℤ) :=
      mul_le_mul c2' a2' (by omega) (by omega)
    have h4 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℤ) ≤ (C.P.Efun D.q : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs]; nlinarith only [h1, h3]
    have h5 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
      exact_mod_cast h4
    exact h5.trans (C.Efun_sq_le hP hL hBq hqQ)
  have hprod := C.prodΔ_le hP hL hch hNH' (hBqA w hw)
  have hmR : (C.mAPs D w w₂ s : ℝ) ≤ 3 * exp (0.51 * Lambda23 (C.P.N : ℝ)) *
      ((D.q : ℝ) * L13 C.P.N 4.1) := by
    have h1 : (C.mAPs D w w₂ s : ℝ) ≤ ((C.lam D w w₂).natAbs : ℝ) := by exact_mod_cast hmle
    rw [C.lam_natAbs_real D w w₂] at h1
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hcr2
      (Nat.cast_nonneg _) (by positivity)
  -- the tuned parameters
  obtain ⟨hTu1, hTu2, hTy1, hTy2, hTy3, hTu4, -⟩ := C.tn_good hP hL hNH' (hBqA w hw) s
  have hu10 : (10 : ℝ) ≤ ((C.tn D w s).1 : ℝ) := (le_max_left _ _).trans hTu1
  have hu30 : Ups (C.P.N : ℝ) / 30 ≤ ((C.tn D w s).1 : ℝ) := (le_max_right _ _).trans hTu1
  obtain ⟨hnum1, hnum2, hnum3⟩ := esk_num hP hL hj hqb hu10 hu30 hTu4 hTy1 hTy2 hTy3
  set u' := eskU (C.P.N : ℝ) (C.tn D w s).2 with hu'
  obtain ⟨hadm', hXpos, hlogX, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w (hmem w hw).1 s
  have hν0 := C.νs_nonneg D w s
  set ν := C.νs D w s with hν
  have hν97 : L13 C.P.N (-0.97) ≤ ν := by
    have := (hnu C rfl D A hset').2.1 w (hmem w hw).1
    cases s
    · exact this.2
    · exact this.1
  have hz0Z : (((C.Z0c D w s c).toNat : ℕ) : ℤ) = C.Z0c D w s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w s c).toNat : ℕ) : ℝ) = (C.Z0c D w s c : ℝ) := by
    exact_mod_cast hz0Z
  have hz0pos : (0 : ℝ) < (((C.Z0c D w s c).toNat : ℕ) : ℝ) := by
    rw [hz0R]; exact_mod_cast hZpos
  have hnuz : nu ((((C.Z0c D w s c).toNat : ℕ) : ℝ)) (C.tn D w s).2 (C.tn D w s).1 ≤ 2 * ν := by
    have h2 := hcont _ _ hadm' _ hXpos (hlogX.trans (by norm_num)) _ hclose
    rw [← C.νs_eq D w s] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : exp (-28 * C.P.llN ^ 2) ≤ 1 := by
      have : exp (-28 * C.P.llN ^ 2) ≤ exp 0 :=
        exp_le_exp.2 (by have := sq_nonneg C.P.llN; linarith only [this])
      simpa using this
    have h5 := mul_le_mul_of_nonneg_right h4 hν0
    linarith only [h3, h5]
  -- the gcd
  have hS : (3 * ((u' : ℝ) + 1) * log (((C.tn D w s).2 : ℕ) : ℝ)) ^ u' ≤ L13 C.P.N 0.034 := by
    have hs1 : (1 : ℝ) ≤ 80 * sqrt (((C.tn D w s).1 : ℕ) : ℝ) * ((u' : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ sqrt (((C.tn D w s).1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt (by linarith only [hu10])
      have h2 : (0 : ℝ) ≤ (u' : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2]
    have hpw : 0 ≤ (3 * ((u' : ℝ) + 1) * log (((C.tn D w s).2 : ℕ) : ℝ)) ^ u' := by
      have : 0 ≤ log (((C.tn D w s).2 : ℕ) : ℝ) := by
        refine log_nonneg ?_
        have h1 : (2 : ℝ) ^ 100 ≤ (((C.tn D w s).2 : ℕ) : ℝ) := by exact_mod_cast hy100
        exact le_trans (by norm_num) h1
      positivity
    have := mul_le_mul_of_nonneg_right hs1 hpw
    nlinarith only [this, hnum3, hpw]
  -- box parameters
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hCb1 : (1 : ℤ) ≤ max |w.1| |w.2| :=
    le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
  have hCb1r : (1 : ℝ) ≤ ((max |w.1| |w.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
  set Cb : ℝ := ((max |w.1| |w.2| : ℤ) : ℝ) with hCb
  set W₀ : ℕ := C.boxW0 D w₂ with hW₀
  have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
  have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
  have hYpos : 0 < Cb ^ C.boxN D := by linarith only [hCbn]
  have hWpos : (0 : ℝ) < W₀ := by linarith only [hW0r]
  have hRminle : (C.boxRmin D w w₂ : ℝ) ≤
      exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
      positivity)
    calc (C.boxRmin D w w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
      _ = _ := by ring
  have hone : 1 ≤ exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h1 : exp (32 * C.P.llN ^ 2) ≤ (W₀ : ℝ) * Cb ^ C.boxN D := by
      calc exp (32 * C.P.llN ^ 2) ≤ W₀ := hpar1
        _ = (W₀ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (W₀ : ℝ) * Cb ^ C.boxN D := mul_le_mul_of_nonneg_left hCbn hWpos.le
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add, show (-32 * C.P.llN ^ 2 + 32 * C.P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
    calc (1 : ℝ) = exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  have hRmin1 : 1 ≤ C.boxRmin D w w₂ := by
    have h : (1 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
        ((max |w.1| |w.2| : ℤ) : ℝ) ^ C.boxN D := by
      have e : exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) =
          exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
            ((max |w.1| |w.2| : ℤ) : ℝ) ^ C.boxN D := by ring
      rw [← e]; exact hone
    unfold PolyCtx.boxRmin
    exact Nat.le_floor (by rw [Nat.cast_one]; exact h)
  have hx1 : exp (-27 * C.P.llN ^ 2) ≤ 1 / 100 := h27
  have hu1 : 1 ≤ u' := by rw [hu']; unfold eskU; omega
  obtain ⟨hQ, -⟩ := bx_Q_alg (x := exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone
    (by linarith only [h32])
  have hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1 := by
    have hgg := hgUV C rfl D A hset' w hw
    intro m
    cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hqf : s = true → (D.q : ℤ) ∣ C.f c w.1 w.2 := by
    intro hs'
    subst hs'
    exact C.sl_dvd D hcS (hmem w hw).1
  -- the window bound
  set Φ : ℤ → ℝ := fun z => if ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2, (p : ℤ) ∣ z then
    (wt (C.tn D w s).2 (C.tn D w s).1 z : ℝ) else 0 with hΦdef
  have hwt01 : ∀ z : ℤ, (wt (C.tn D w s).2 (C.tn D w s).1
      (C.Z0c D w s c + C.lamS D w w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w.1 w.2 + C.lam D w w₂ * z)
    rwa [C.gs_shift_eq D w w₂ s c z hq0 hqf hql] at this
  have hΦ01 : ∀ z : ℤ, Φ (C.Z0c D w s c + C.lamS D w w₂ s * z) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    simp only [hΦdef]
    split_ifs
    · exact hwt01 z
    · exact ⟨le_rfl, zero_le_one⟩
  have hΦzero : (D.q : ℤ) ∣ C.Z0c D w s c → (D.q : ℤ) ∣ (C.mAPs D w w₂ s : ℤ) → ∀ z : ℤ,
      Φ (C.Z0c D w s c + C.mAPs D w w₂ s * z) = 0 := by
    intro h1 h2 z
    simp only [hΦdef]
    rw [hzero h1 h2 z]
    simp
  have hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w s c ∧ (D.q : ℤ) ∣ (C.mAPs D w w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc (C.boxRmin D w w₂) (C.boxRn D w w₂),
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          Φ (((C.Z0c D w s c).toNat : ℤ) + (C.mAPs D w w₂ s : ℤ) * t) ≤
          2 * L13 C.P.N (-0.896) * ν := by
    intro hnb R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    obtain ⟨hA4, -, -, hXe, hHX⟩ := hAP hnb R hR
    have hgB : ((Nat.gcd (C.Z0c D w s c).toNat (C.mAPs D w w₂ s) : ℕ) : ℝ) ≤ C.P.B :=
      (hgcd C rfl D A hset' w hw w₂ hw₂ hcross0 s c hcS hZpos hnb).trans (min_le_left _ _)
    exact esk_avg_core hP hL h363 hHyp.1.1 hA4 hgB ha1 haN hb1 hbN hab1 (hsqy s) hY1 hYN hm0
      (le_trans hRmin1 hR1) (by exact_mod_cast hz0pos) hXe hHX hmR hu1 hnum1 hnum2 hS hnuz hx1
  have hΛ0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith only [hΛ]
  have hL1 : L13 C.P.N (-1.86) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hΛ0])
  have hη : L23 C.P.N (-7) ≤ L13 C.P.N (-0.89) * ν / 100 := by
    have e : L13 C.P.N (-1.86) = L13 C.P.N (-0.89) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    have := mul_le_mul_of_nonneg_left hν97 (show 0 ≤ L13 C.P.N (-0.89) from (exp_pos _).le)
    rw [e] at n2
    have h0 : 0 ≤ L23 C.P.N (-7) := (exp_pos _).le
    linarith only [n2, this, h0]
  have hη1 : L23 C.P.N (-7) ≤ 1 / 1000 := by
    have : 0 ≤ L13 C.P.N (-1.86) := (exp_pos _).le
    linarith only [n2, hL1]
  have hbx := C.bx_pt_gen D w w₂ s c (C.badg D w s Yf) Φ (Rn := C.boxRn D w w₂)
    (Rmin := C.boxRmin D w w₂) (hi := 2 * L13 C.P.N (-0.896) * ν) (Cb := Cb)
    (ρ' := exp (-27 * C.P.llN ^ 2) / 10) (η' := L23 C.P.N (-7))
    hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb
    (fun S => C.badg_shift D w w₂ s c Yf hq0 hqf hql S) hΦ01
    (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) hν0) (by positivity)
    (exp_pos _).le hZpos hΦzero hav hQ hpar3
  refine hbx.trans ?_
  exact esk_boxpt_alg (exp_pos _).le hν0 n3 (exp_pos _).le (by positivity) hη hη1
    (by linarith only [hx1])

open Classical in
/-- **`E_sk`, one side, `P₀`-expectation** (PDF p. 37): `E_{U_s}[badg] ≤ L_N(1/3,−0.86)ν_s + 2ε`
(box mixture `exists_E0_sl_boxAvg_bounds`, the tail `P₀(B̃ ∖ B̃_mid) ≤ ε`, and
`exists_boxAvg_badg_le`). -/
theorem E0_sl_badg_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ s : Bool, ∀ Yf : ℕ, 1 ≤ Yf →
      (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      C.E0 (C.sl D s) (fun c => C.badg D w s Yf (C.f c w.1 w.2)) ≤
        L13 P.N (-0.86) * C.νs D w s + 2 * L13 P.N (-5) := by
  refine ((exists_boxAvg_badg_le hC).and (exists_E0_sl_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and
    (box_shift_numeric.and (gU_gV_mem_Icc.and ((latBoxPrim_card_ν_tn_bounds hC).and
    esk_numeric)))))).mono ?_
  rintro P hP ⟨hpt, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV, hnu,
    ⟨n1, n2, n3, n4, n5⟩⟩ C hCP D A hset w hw s Yf hY1 hYN
  subst hCP
  obtain ⟨w₂, hw₂, hpt'⟩ := hpt C rfl D A hset w hw
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset s
  have hgg := hgUV C rfl D A hset w hw
  have hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m; cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hΦ : ∀ c, C.badg D w s Yf (C.f c w.1 w.2) ∈ Set.Icc (0 : ℝ) 1 :=
    fun c => C.badg_mem D w s Yf hg _
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset w₂ hw₂ s _ hΦ
  have hν0 := C.νs_nonneg D w s
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤
      (fun _ => L13 C.P.N (-0.89) * C.νs D w s) c := fun c hc hcB =>
    hpt' s Yf hY1 hYN c (Finset.mem_inter.2 ⟨hc, hcB⟩)
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ c).2
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1
    (fun _ => mul_nonneg (exp_pos _).le hν0)
  rw [C.E0_const hZpos.ne'] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w s := by
    have := (hnu C rfl D A hset).2.1 w (C.A_subset_latBoxPrim hset.2.2.2.2.2 hw)
    cases s
    · exact this.2
    · exact this.1
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hL89 : 0 ≤ L13 C.P.N (-0.89) := (exp_pos _).le
  have hel' : el ≤ 1 / 100 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  have hεKν : L13 C.P.N (-5) ≤ L13 C.P.N (-0.89) * C.νs D w s :=
    n1.trans (mul_le_mul_of_nonneg_left hν97 hL89)
  refine esk_asm2 (Kp := L13 C.P.N (-0.89)) hel' hε0 ?_ hm1 (by linarith only [hgl, hP0])
    (mul_nonneg hL89 hν0)
  have h1 := mul_le_mul_of_nonneg_right n4 hν0
  nlinarith only [h1, hεKν, hL89, hν0]

theorem esk_exp_le (r J : ℕ) (hr : 2 * r ≤ J + 1) (hJ : 4 ≤ J) :
    2 * r ^ 2 + 4 * r + 2 ≤ J ^ 2 + 2 * J := by
  rcases Nat.lt_or_ge J 5 with h | h
  · have : J = 4 := by omega
    subst this
    have : r ≤ 2 := by omega
    interval_cases r <;> omega
  · nlinarith [Nat.mul_le_mul hr hr, Nat.mul_le_mul_right J h]

theorem esk_natAbs_sub_le {x y : ℤ} {M : ℕ} (hx : 0 ≤ x) (hx' : x ≤ M) (hy : 0 ≤ y)
    (hy' : y ≤ M) : (x - y).natAbs ≤ M := by omega


theorem esk_cross_le {N : ℕ} {a b a' b' : ℤ} (ha : 1 ≤ a) (ha2 : a ≤ N) (hb : 1 ≤ b)
    (hb2 : b ≤ N) (ha' : 1 ≤ a') (ha2' : a' ≤ N) (hb' : 1 ≤ b') (hb2' : b' ≤ N) :
    (b * a' - a * b').natAbs ≤ N * N := by
  have hx : b * a' ≤ ((N * N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul hb2 ha2' (by omega) (by omega)
  have hy : a * b' ≤ ((N * N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul ha2 hb2' (by omega) (by omega)
  exact esk_natAbs_sub_le (mul_nonneg (by omega) (by omega)) hx
    (mul_nonneg (by omega) (by omega)) hy

/-- **`Y_forb(a)`** (PDF p. 37): `1 ≤ Y_forb(a) = R_anc ∏_t Δ_t(a) y*_{t,1} y*_{t,2}`
(`¬ q ∣ R_anc`, `Δ_t(a) ≠ 0` by `A_alg`(i), `y* ≥ 1`) and `Y_forb(a) N² ≤ N^{J²+2J}`
(each of the `r²` factors of `R_anc` and each `Δ_t(a)` is `≤ N²`, each `y* ≤ N`;
`r ≤ (J+1)/2`, `J ≥ 4`). -/
theorem one_le_Yforb_and_mul_N_sq_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, 1 ≤ PolyCtx.Yforb D w ∧
      (PolyCtx.Yforb D w : ℝ) * (P.N : ℝ) ^ 2 ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP D A hset w hw
  subst hCP
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hN1 : 1 ≤ C.P.N := by
    have h := hL.logN
    have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
    exact Nat.one_le_iff_ne_zero.2 h0
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hwB
  have hEN := esk_E_le_N hP hL hBq hqQ
  -- the ancestors
  have hanc : ∀ t : Fin D.r, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ (C.P.N : ℤ) ∧
      1 ≤ (D.astar t).2 ∧ (D.astar t).2 ≤ (C.P.N : ℤ) := by
    intro t
    obtain ⟨hB', hQ'⟩ := Params.bucket_range hP hL (hall t).2.1
    have hE1' := C.ev_Efun_pos hP hL hB' hQ'
    have hEN' := esk_E_le_N hP hL hB' hQ'
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints (hall t).2.2.1
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- `Δ_t(a) ≠ 0`, `≤ N²`
  have hΔ0 : ∀ t : Fin D.r, 1 ≤ D.anc.Δ t w := by
    intro t
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := ((Finset.mem_filter.1 h2).2.2 (show Fin D.anc.r from t)).1
    obtain ⟨c1, c2, c3, c4⟩ := hanc t
    by_contra h0
    have h0' : D.anc.Δ t w = 0 := by omega
    have h3' : (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤ (C.P.Mwed : ℤ) * (D.anc.Δ t w : ℤ) := by
      exact_mod_cast h3
    rw [h0'] at h3'
    have : 0 < (D.astar t).1 * (C.P.Efun D.q : ℤ) := mul_pos (by omega) (by exact_mod_cast hE1)
    simp at h3'
    omega
  have hw1 : 1 ≤ w.1 ∧ w.1 ≤ (C.P.N : ℤ) ∧ 1 ≤ w.2 ∧ w.2 ≤ (C.P.N : ℤ) := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨d1, d2, d3, d4⟩ := hw1
  have hΔle : ∀ t : Fin D.r, D.anc.Δ t w ≤ C.P.N * C.P.N := by
    intro t
    obtain ⟨c1, c2, c3, c4⟩ := hanc t
    exact esk_cross_le c1 c2 c3 c4 d1 d2 d3 d4
  have hRanc : D.anc.Ranc ≤ (C.P.N * C.P.N) ^ (D.r * D.r) := by
    unfold AncestorData.Ranc
    refine (Finset.prod_le_pow_card _ _ ((C.P.N * C.P.N) ^ D.r) fun t₁ _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]; rfl))
    refine (Finset.prod_le_pow_card _ _ (C.P.N * C.P.N) fun t₂ _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]; rfl))
    split_ifs
    · obtain ⟨c1, c2, c3, c4⟩ := hanc t₁
      obtain ⟨e1, e2, e3, e4⟩ := hanc t₂
      exact esk_cross_le c1 c2 c3 c4 e1 e2 e3 e4
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hyS : ∀ t : Fin D.r, 1 ≤ D.yS t ∧ D.yS t ≤ C.P.N ∧ 1 ≤ D.yO t ∧ D.yO t ≤ C.P.N := by
    intro t
    obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := hall t
    exact ⟨h1, h2, h3, h4⟩
  have hprod : ∏ t : Fin D.r, D.anc.Δ t w * D.yS t * D.yO t ≤
      (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r := by
    refine (Finset.prod_le_pow_card _ _ (C.P.N * C.P.N * C.P.N * C.P.N) fun t _ => ?_).trans
      (by simp)
    obtain ⟨-, h2, -, h4⟩ := hyS t
    exact Nat.mul_le_mul (Nat.mul_le_mul (hΔle t) h2) h4
  have hYle : PolyCtx.Yforb D w ≤ C.P.N ^ (2 * D.r ^ 2 + 4 * D.r) := by
    unfold PolyCtx.Yforb
    calc D.anc.Ranc * ∏ t : Fin D.r, D.anc.Δ t w * D.yS t * D.yO t
        ≤ (C.P.N * C.P.N) ^ (D.r * D.r) * (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r :=
          Nat.mul_le_mul hRanc hprod
      _ = C.P.N ^ (2 * D.r ^ 2 + 4 * D.r) := by
          have e1 : (C.P.N * C.P.N) ^ (D.r * D.r) = C.P.N ^ (2 * D.r ^ 2) := by
            rw [show C.P.N * C.P.N = C.P.N ^ 2 by ring, ← pow_mul]; congr 1; ring
          have e2 : (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r = C.P.N ^ (4 * D.r) := by
            rw [show C.P.N * C.P.N * C.P.N * C.P.N = C.P.N ^ 4 by ring, ← pow_mul]
          rw [e1, e2, ← pow_add]
  have hpos : 1 ≤ PolyCtx.Yforb D w := by
    unfold PolyCtx.Yforb
    refine Nat.mul_pos (Nat.pos_of_ne_zero fun h => hnq (h ▸ dvd_zero _)) ?_
    exact Finset.prod_pos fun t _ => Nat.mul_pos (Nat.mul_pos (hΔ0 t) (hyS t).1) (hyS t).2.2.1
  refine ⟨hpos, ?_⟩
  have hJ4 := Params.four_le_J hP hL
  have hN1r : (1 : ℝ) ≤ C.P.N := by exact_mod_cast hN1
  have h1 : (PolyCtx.Yforb D w : ℝ) ≤ (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r) := by
    exact_mod_cast hYle
  calc (PolyCtx.Yforb D w : ℝ) * (C.P.N : ℝ) ^ 2
      ≤ (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r) * (C.P.N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r + 2) := by rw [← pow_add]
    _ ≤ (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) :=
        pow_le_pow_right₀ hN1r (esk_exp_le D.r C.P.J (by omega) hJ4)

open Classical in
/-- **`E_sk`, `E_2` part (`O` side)** (PDF p. 37): the one-sided average over
`U_O` of `g_V(f(a₁)) 1[∃ p ∈ P_bad(a₁, Y_forb; y_{2,a₁}), p ∣ f(a₁)]`.
Lemma 3.6(3) along the box shift of an AP-admissible partner `a₂` (`ap_pt`, `u′ =
⌈0.52Λ_{2/3}/ln(y_{2,a₁}/2)⌉ + 4`, `Y_forb(a₁) ≤ N^{J²+2J}`, `a₁ ≥ ¾E_q > √y(j)`) bounds the window
averages by `(3(u′+1) ln y)^{u′} L_N(1/3,−0.93) ν(z₀) ≤ L_N(1/3,−0.89) ν₂(a₁)`; `box_window` as in
`boxAvg_gs_le_of_classB` and the tail `P₀(B̃ ∖ B̃_mid) ≤ ε` give the additive error. -/
theorem E0_sliceO_Pbad_gV_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceO D) (fun c =>
          if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2, (p : ℤ) ∣ C.f c w.1 w.2
          then C.gV D w (C.f c w.1 w.2) else 0) ≤
        L13 P.N (-0.85) * C.ν2 D w + 2 * L13 P.N (-5) := by
  refine ((E0_sl_badg_le hC).and (one_le_Yforb_and_mul_N_sq_le.and (esk_numeric.and
    Params.evLargeN))).mono ?_
  rintro P hP ⟨hside, hyf, ⟨-, -, -, -, n5⟩, hL⟩ C hCP D A hset w hw
  subst hCP
  obtain ⟨hY1, hYN2⟩ := hyf C rfl D A hset w hw
  have hN1 : (1 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ C.P.N := by
      have h := hL.logN
      have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    exact one_le_pow₀ this
  have hYN : (PolyCtx.Yforb D w : ℝ) ≤ (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hN1).trans hYN2
  have h := hside C rfl D A hset w hw false (PolyCtx.Yforb D w) hY1 hYN
  have e : (fun c => if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
      (p : ℤ) ∣ C.f c w.1 w.2 then C.gV D w (C.f c w.1 w.2) else 0) =
      fun c => C.badg D w false (PolyCtx.Yforb D w) (C.f c w.1 w.2) := by
    funext c; simp [PolyCtx.badg, PolyCtx.gs, PolyCtx.tn]
  rw [e, ← C.sl_false]
  have hν : C.νs D w false = C.ν2 D w := rfl
  rw [hν] at h
  have hν0 := C.ν2_nonneg D w
  have hpos : 0 < L13 C.P.N (-0.86) := exp_pos _
  have h86 : L13 C.P.N (-0.86) ≤ L13 C.P.N (-0.85) := by linarith only [n5, hpos]
  have := mul_le_mul_of_nonneg_right h86 hν0
  linarith only [h, this]

namespace PolyCtx

variable (C : PolyCtx)

/-- Iterated form of the product expectation: first `E_{U}` over `c̃_S` at fixed `c̃_O`. -/
theorem E2_iter (U U' : Finset C.Vec) (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' Φ = C.E0 U' (fun cO => C.E0 U (fun cS => Φ cS cO)) := by
  unfold E2 E0
  have h1 : ∀ cO : C.Vec, C.GLap cO * ((∑ cS ∈ U, C.GLap cS * Φ cS cO) / C.Z0 U) =
      (∑ cS ∈ U, C.GLap cS * C.GLap cO * Φ cS cO) / C.Z0 U := by
    intro cO
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun cS _ => by ring
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm, div_div]

open Classical in
/-- `Y_cross(c̃_O)`: the product of the primes of `(B, y(j)]` dividing `f_{c̃_O}(a)`. -/
noncomputable def Ycross (D : NodeData) (w : ℤ × ℤ) (cO : C.Vec) : ℕ :=
  ∏ p ∈ (Finset.Ioc C.P.B (C.P.ycap D.j)).filter
    (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ C.f cO w.1 w.2), p

end PolyCtx

/-- **`Y_cross`** (PDF p. 37): for `c̃_O ∈ U_O`, `f_{c̃_O}(a) ∈ (0, 2N]`
(`fbounds`, `M a^d ≤ N`), so the product `Y_cross` of its distinct primes in `(B, y(j)]` satisfies
`1 ≤ Y_cross ≤ f ≤ N²`. -/
theorem one_le_Ycross_le_N_sq : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ cO ∈ C.sliceO D,
      1 ≤ C.Ycross D w cO ∧ (C.Ycross D w cO : ℝ) ≤ (P.N : ℝ) ^ 2 := by
  classical
  refine (f_bounds_of_mem_Bq.and Params.evLargeN).mono ?_
  rintro P hP ⟨hfb, hL⟩ C hCP D A hset w hw cO hcO
  subst hCP
  have hcBt : cO ∈ C.Bt := (Finset.mem_filter.1 hcO).1
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  obtain ⟨-, hqp, hqb, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨hFlo, hFhi⟩ := hfb C rfl hHyp cO hcBt D.q hBq hqQ w hwB
  obtain ⟨hX0, -, hXN⟩ := Params.alg_X_range hP hL hBq hqQ hwB
  have hXq : (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ) = (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by
    push_cast; ring
  rw [hXq] at hXN
  have hX0' : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by
    have : (0 : ℚ) < (C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d := hX0
    exact_mod_cast this
  have hN0 : (0 : ℝ) < C.P.N := by
    have h := hL.logN
    have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hXN' : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ≤ C.P.N :=
    (Real.log_le_log_iff hX0' hN0).1 hXN
  have hN2 : (2 : ℝ) ≤ C.P.N := by
    have h := hL.logN
    by_contra hlt
    push Not at hlt
    have : log (C.P.N : ℝ) ≤ log 2 := log_le_log hN0 hlt.le
    have := Real.log_two_lt_d9
    linarith
  have hK := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 := Real.add_one_le_exp (29.9 * C.P.llN ^ 2)
    have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
    nlinarith [sq_nonneg C.P.llN]
  have hKpos : (0 : ℝ) < C.P.Kξ := by linarith
  have hinv : 1 / (C.P.Kξ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
  have hinv0 : 0 ≤ 1 / (C.P.Kξ : ℝ) := by positivity
  have hfpos : (0 : ℝ) < (C.f cO w.1 w.2 : ℝ) := by
    have : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) ≥
        (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0'.le
    linarith
  have hfle : (C.f cO w.1 w.2 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have h1 : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 + 2 / C.P.Kξ) ≤
        (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * 2 :=
      mul_le_mul_of_nonneg_left (by
        have : 2 / (C.P.Kξ : ℝ) = 2 * (1 / C.P.Kξ) := by ring
        linarith) hX0'.le
    nlinarith
  have hfZ : 0 < C.f cO w.1 w.2 := by exact_mod_cast hfpos
  have hfnat : ((C.f cO w.1 w.2).natAbs : ℤ) = C.f cO w.1 w.2 := Int.natAbs_of_nonneg hfZ.le
  have hdvd : C.Ycross D w cO ∣ (C.f cO w.1 w.2).natAbs := by
    unfold PolyCtx.Ycross
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.1.prime)
      (fun p hp => Int.natCast_dvd.1 (Finset.mem_filter.1 hp).2.2)
  have hpos : 0 < C.Ycross D w cO := by
    unfold PolyCtx.Ycross
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos
  refine ⟨hpos, ?_⟩
  have h1 : C.Ycross D w cO ≤ (C.f cO w.1 w.2).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hfZ.ne') hdvd
  have h2 : ((C.Ycross D w cO : ℕ) : ℝ) ≤ (C.f cO w.1 w.2 : ℝ) := by
    have : ((C.Ycross D w cO : ℕ) : ℤ) ≤ C.f cO w.1 w.2 := by
      have := Int.ofNat_le.2 h1
      omega
    exact_mod_cast this
  exact h2.trans hfle

open Classical in
theorem Params.Pbad_mono (P : Params) (a b : ℤ) {Yf Yf' : ℕ} (h : Yf ∣ Yf') (y : ℕ) :
    P.Pbad a b Yf y ⊆ P.Pbad a b Yf' y := by
  intro p hp
  unfold Params.Pbad at hp ⊢
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨hI, hpr, h1⟩ := hp
  refine ⟨hI, hpr, ?_⟩
  rcases h1 with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (dvd_trans h1 h)))
  · exact Or.inr (Or.inr (Or.inr h1))

open Classical in
/-- **`E_sk` pointwise event inclusion** (PDF p. 37): for `c̃_S ∈ U_S`,
`c̃_O ∈ U_O`: `1_{E_1 ∨ E_3} X_a ≤ g_V(f_{c̃_O}(a)) · badg_{S}(Y_forb Y_cross)(f_{c̃_S}(a))`.
`E_3`'s prime `p ∈ (B, y(j)]` divides `f_{c̃_O}(a)`, so `p ∣ Y_cross`; it divides `f_{c̃_S}(a)`,
`p ≠ q` (`p ≤ y(j) < q`) so `p ∣ f_{c̃_S}(a)/q`, and `p ≤ y_{1,a}` as `g_U = 0` otherwise
(`wt_zero_of_prime_dvd`). -/
theorem Xa_ind_Pbad_S_or_common_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ cS ∈ C.sliceS D, ∀ cO ∈ C.sliceO D,
      (if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
        C.gV D w (C.f cO w.1 w.2) *
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) := by
  refine ((latBoxPrim_card_ν_tn_bounds hC).and (gU_gV_mem_Icc.and Params.evLargeN)).mono ?_
  rintro P hP ⟨hnu, hgUV, hL⟩ C hCP D A hset w hw cS hcS cO hcO
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  obtain ⟨hj, hqp, hqb, -⟩ := hNH
  have hmem : w ∈ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hcl hw
  obtain ⟨hgU, hgV⟩ := hgUV C rfl D A hset' w hw
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hqm : (D.q : ℤ) ∣ C.f cS w.1 w.2 := C.sl_dvd D (show cS ∈ C.sl D true from hcS) hmem
  have hyq : C.P.ycap D.j < D.q := lt_of_le_of_lt (Params.ycap_le hP hL hj) hqb.1
  obtain ⟨hadm1, -, -, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w hmem true
  have hu10 : 10 ≤ (C.tuned1 D w).1 := by
    have := le_trans (le_max_left (10 : ℝ) _) hadm1.2.2.1
    exact_mod_cast this
  have hy100' : 2 ^ 100 ≤ (C.tuned1 D w).2 := hy100
  have hRHS0 : 0 ≤ C.gV D w (C.f cO w.1 w.2) *
      C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) :=
    mul_nonneg (hgV _).1 (C.badg_mem D w true _ (fun m => hgU m) _).1
  by_cases hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
  swap
  · rw [ite_eq_right hE]; exact hRHS0
  rw [ite_eq_left hE, C.Xa_eq_gUV]
  by_cases hz : C.gU D w (C.f cS w.1 w.2) = 0
  · rw [hz, zero_mul]; exact hRHS0
  have hcond : ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w * C.Ycross D w cO)
      (C.tuned1 D w).2, (p : ℤ) ∣ C.f cS w.1 w.2 / D.q := by
    rcases hE with ⟨p, hp, hpd⟩ | ⟨p, hpp, hBp, hpy, hpS, hpO⟩
    · exact ⟨p, Params.Pbad_mono C.P w.1 w.2 (Dvd.intro _ rfl) _ hp, hpd⟩
    · have hpq : p ≠ D.q := by
        intro h
        rw [h] at hpy
        exact absurd hyq (not_lt.2 hpy)
      obtain ⟨m', hm'⟩ := hqm
      have hdiv : C.f cS w.1 w.2 / (D.q : ℤ) = m' := by
        rw [hm']; exact Int.mul_ediv_cancel_left _ hq0
      have hpm : (p : ℤ) ∣ m' := by
        have hp' : (p : ℤ) ∣ (D.q : ℤ) * m' := hm' ▸ hpS
        rcases (Nat.prime_iff_prime_int.1 hpp).dvd_or_dvd hp' with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 (Int.natCast_dvd_natCast.1 h)) hpq
        · exact h
      have hpy1 : p ≤ (C.tuned1 D w).2 := by
        by_contra hlt
        push Not at hlt
        apply hz
        show (wt (C.tuned1 D w).2 (C.tuned1 D w).1 (C.f cS w.1 w.2 / D.q) : ℝ) = 0
        rw [hdiv, wt_zero_of_prime_dvd hy100' hu10 hpp hlt hpm]
        simp
      refine ⟨p, ?_, by rw [hdiv]; exact hpm⟩
      unfold Params.Pbad
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hBp, hpy1⟩, hpp, Or.inr (Or.inr (Or.inl ?_))⟩
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p : ℕ => p)
        (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBp, hpy⟩, hpp, hpO⟩)) _
  have hb : C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) =
      C.gU D w (C.f cS w.1 w.2) := by
    unfold PolyCtx.badg
    rw [ite_eq_left (by simpa [PolyCtx.tn] using hcond)]
    rfl
  rw [hb, mul_comm]

open Classical in
/-- **`E_sk`, `E_1 ∨ E_3` part (`S` side, conditioned on `c̃_O`)** (PDF p. 37): for fixed
`c̃_O ∈ U_O` the product `Y_cross(c̃_O)` of the primes of `(B, y(j)]` dividing `f_{c̃_O}(a₁)` is
`≤ N²`, so `E_1 ∨ E_3` is, on the support of `g_U`, the event `∃ p ∈ P_bad(a₁, Y_forb Y_cross;
y_{1,a₁}), p ∣ f_{c̃_S}(a₁)/q`, with `Y_forb Y_cross ≤ N^{J²+2J}`. The one-sided bound
`E0_sl_badg_le` (Lemma 3.6(3) along the `U_S`-box shift of an AP-admissible partner) holds for
each `c̃_O`; the average over `c̃_O` against `g_V` gives `E_{U_O}[g_V] ≤ min(1, (1+4x)ν₂(a₁))`. -/
theorem E2_Xa_Pbad_S_or_common_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO =>
          if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.85) * C.νν D w + 4 * L13 P.N (-5) := by
  refine ((E0_sl_badg_le hC).and (one_le_Yforb_and_mul_N_sq_le.and (one_le_Ycross_le_N_sq.and
    ((Xa_ind_Pbad_S_or_common_le hC).and ((exists_E0_gs_bounds hC).and (gU_gV_mem_Icc.and
    (esk_numeric.and (exp_neg_llN_sq_small.and Params.evLargeN)))))))).mono ?_
  rintro P hP ⟨hside, hyf, hcr, hind, hsd, hgUV, ⟨-, -, -, -, n5⟩, ⟨hx1, -, -⟩, hL⟩ C hCP D A
    hset w hw
  subst hCP
  obtain ⟨hY1, hYN2⟩ := hyf C rfl D A hset w hw
  obtain ⟨Eq, -, -, hEq⟩ := hsd C rfl D A hset
  obtain ⟨hgU, hgV⟩ := hgUV C rfl D A hset w hw
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hK0 : 0 ≤ L13 C.P.N (-0.86) := (exp_pos _).le
  have hν1 := C.ν1_nonneg D w
  have hν2 := C.ν2_nonneg D w
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  -- the `O`-side average of `g_V`
  have hb : C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w := (hEq w hw false).1
  have hg1 := (C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w (C.f c w.1 w.2))
    fun c => hgV _).2
  have hg0 := (C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w (C.f c w.1 w.2))
    fun c => hgV _).1
  -- the `S`-side average at fixed `c̃_O`
  have hN1 : (1 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ C.P.N := by
      have h := hL.logN
      have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    exact one_le_pow₀ this
  have key : ∀ cO ∈ C.sliceO D, C.E0 (C.sliceS D) (fun cS =>
      if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
      C.gV D w (C.f cO w.1 w.2) * (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) := by
    intro cO hcO
    obtain ⟨hc1, hc2⟩ := hcr C rfl D A hset w hw cO hcO
    have hYf1 : 1 ≤ PolyCtx.Yforb D w * C.Ycross D w cO := Nat.mul_pos (by omega) (by omega)
    have hYfN : ((PolyCtx.Yforb D w * C.Ycross D w cO : ℕ) : ℝ) ≤
        (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) := by
      push_cast
      calc (PolyCtx.Yforb D w : ℝ) * (C.Ycross D w cO : ℝ)
          ≤ (PolyCtx.Yforb D w : ℝ) * (C.P.N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _)
        _ ≤ _ := hYN2
    have h := hside C rfl D A hset w hw true (PolyCtx.Yforb D w * C.Ycross D w cO) hYf1 hYfN
    rw [C.sl_true] at h
    have hν : C.νs D w true = C.ν1 D w := rfl
    rw [hν] at h
    calc _ ≤ C.E0 (C.sliceS D) (fun cS => C.gV D w (C.f cO w.1 w.2) *
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2)) :=
          C.E0_mono fun cS hcS => hind C rfl D A hset w hw cS hcS cO hcO
      _ = C.gV D w (C.f cO w.1 w.2) * C.E0 (C.sliceS D) (fun cS =>
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2)) :=
          C.E0_const_mul _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hgV _).1
  rw [C.E2_iter]
  calc _ ≤ C.E0 (C.sliceO D) (fun cO => (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) *
        C.gV D w (C.f cO w.1 w.2)) := C.E0_mono fun cO hcO => by
          rw [mul_comm]; exact key cO hcO
    _ = (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) *
        C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) := C.E0_const_mul _ _ _
    _ ≤ L13 C.P.N (-0.85) * C.νν D w + 4 * L13 C.P.N (-5) := by
        unfold PolyCtx.νν
        set g := C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) with hgdef
        have h1 : L13 C.P.N (-0.86) * C.ν1 D w * g ≤
            L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) := by
          have e1 : L13 C.P.N (-0.86) * C.ν1 D w * g ≤
              L13 C.P.N (-0.86) * C.ν1 D w * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) *
                C.ν2 D w) := mul_le_mul_of_nonneg_left hb (mul_nonneg hK0 hν1)
          have e2 : L13 C.P.N (-0.86) * C.ν1 D w * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) *
              C.ν2 D w) ≤ L13 C.P.N (-0.86) * C.ν1 D w * (104 / 100 * C.ν2 D w) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hx1, hν2]) (mul_nonneg hK0 hν1)
          have e3 : 104 / 100 * L13 C.P.N (-0.86) * (C.ν1 D w * C.ν2 D w) ≤
              L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) :=
            mul_le_mul_of_nonneg_right n5 (mul_nonneg hν1 hν2)
          nlinarith only [e1, e2, e3]
        have h2 : 2 * L13 C.P.N (-5) * g ≤ 2 * L13 C.P.N (-5) :=
          mul_le_of_le_one_right (by linarith only [hε0]) hg1
        nlinarith only [h1, h2, hε0]

/-- Pure arithmetic of the `E_sk` assembly: `S + a·o ≤ K ν + 6ε` from `S ≤ L ν + 4ε`,
`o ≤ L ν₂ + 2ε`, `a ≤ min(1, (1+4x)ν₁)` and `(2 + 4x) L ≤ K`. -/
theorem esk_asm_alg {S a o L K ν₁ ν₂ ε x : ℝ} (hx : x ≤ 1 / 100) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : a ≤ (1 + 4 * x) * ν₁) (hS : S ≤ L * (ν₁ * ν₂) + 4 * ε)
    (ho : o ≤ L * ν₂ + 2 * ε) (hK : 3 * L ≤ K) : S + a * o ≤ K * (ν₁ * ν₂) + 6 * ε := by
  have h1 : a * o ≤ a * (L * ν₂) + a * (2 * ε) := by
    have := mul_le_mul_of_nonneg_left ho ha0
    linarith only [this]
  have h2 : a * (L * ν₂) ≤ (1 + 4 * x) * ν₁ * (L * ν₂) :=
    mul_le_mul_of_nonneg_right ha (mul_nonneg hL hν₂)
  have h3 : a * (2 * ε) ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 2 * ε by linarith only [hε])
    linarith only [this]
  have hLνν : 0 ≤ L * (ν₁ * ν₂) := mul_nonneg hL (mul_nonneg hν₁ hν₂)
  have h4 : (1 + 4 * x) * ν₁ * (L * ν₂) ≤ 2 * (L * (ν₁ * ν₂)) := by
    have : (1 + 4 * x) * ν₁ * (L * ν₂) = (1 + 4 * x) * (L * (ν₁ * ν₂)) := by ring
    rw [this]
    nlinarith only [hLνν, hx]
  have h5 : 3 * (L * (ν₁ * ν₂)) ≤ K * (ν₁ * ν₂) := by
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg hν₁ hν₂)
    linarith only [this]
  linarith only [h1, h2, h3, h4, h5, hS]

open Classical in
/-- Pointwise: `1_{E_sk} X_a ≤ 1_{E_1 ∨ E_3} X_a + g_U(f_S(a)) · 1_{E_2} g_V(f_O(a))`. -/
theorem PolyCtx.esk_le (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec)
    (hU : ∀ m, C.gU D w m ∈ Set.Icc (0 : ℝ) 1) (hV : ∀ n, C.gV D w n ∈ Set.Icc (0 : ℝ) 1) :
    (if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
      (if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) +
        C.gU D w (C.f cS w.1 w.2) *
          (if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
              (p : ℤ) ∣ C.f cO w.1 w.2 then C.gV D w (C.f cO w.1 w.2) else 0) := by
  have hX := C.Xa_nonneg D w cS cO
  have hXe := C.Xa_eq_gUV D w cS cO
  have hg1 := (hU (C.f cS w.1 w.2)).1
  have hg2 := (hV (C.f cO w.1 w.2)).1
  have hB : 0 ≤ C.gU D w (C.f cS w.1 w.2) * C.gV D w (C.f cO w.1 w.2) := mul_nonneg hg1 hg2
  unfold PolyCtx.Esk
  by_cases h1 : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
      (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
        (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
  · have hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
        (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
          (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
            p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2 := by
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [ite_eq_left hE, ite_eq_left h1]
    split_ifs
    · linarith only [hX, hB, hXe, hg1]
    · linarith only [hX, hB, hXe, hg1]
  · by_cases h2 : ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
        (p : ℤ) ∣ C.f cO w.1 w.2
    · have hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
            (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
              p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2 :=
        Or.inr (Or.inl h2)
      rw [ite_eq_left hE, ite_eq_right h1, ite_eq_left h2]
      linarith only [hXe]
    · have hE : ¬ ((∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
            (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
              p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2) := by
        rintro (h | h | h)
        · exact h1 (Or.inl h)
        · exact h2 h
        · exact h1 (Or.inr h)
      rw [ite_eq_right hE, ite_eq_right h1, ite_eq_right h2]
      simp

open Classical in
/-- **L4.4(1) `P₀` part (`E_sk`)** (PDF p. 37): `a₁ ≥ (3/4)E_q > √y(j)`,
`Y_forb(a₁)Y_cross ≤ N^{J²+2J}`, and Lemma 3.6(3) along the shift of an AP-admissible partner
with `u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 4`:
`E[X_{a} 1_{E_sk(a)}] ≤ L_N(1/3,−0.80)ν₁ν₂(a)`, the paper's displayed `P₀` bound.

Proved from `E0_sliceO_Pbad_gV_le` and `E2_Xa_Pbad_S_or_common_le`:
`1_{E_sk} ≤ 1_{E_1 ∨ E_3} + 1_{E_2}`; the `E_2` term factorizes as
`E_{U_S}[g_U] · E_{U_O}[g_V 1_{E_2}]` with `E_{U_S}[g_U] ≤ min(1, (1+4x)ν₁)`
(`exists_E0_gs_bounds`). This gives
`3L_N(1/3,−0.85)ν₁ν₂ + 6L_N(1/3,−5)` (`esk_asm_alg`), where `6L_N(1/3,−5)` is the two box-shift
tails of `E2_Xa_Pbad_S_or_common_le` and `E0_sliceO_Pbad_gV_le`; the paper leaves that tail
implicit. It is folded into the
`−0.85 → −0.80` slack using `ν₁ν₂ ≥ L_N(1/3,−1.94)` (`latBoxPrim_card_ν_tn_bounds`), so the
statement is the
paper's. -/
theorem E2_Esk_Xa_le_P0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E2 (C.sliceS D) (C.sliceO D)
          (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.80) * C.νν D w := by
  refine (((E2_Xa_Pbad_S_or_common_le hC).and ((E0_sliceO_Pbad_gV_le hC).and
    ((exists_E0_gs_bounds hC).and (gU_gV_mem_Icc.and (exp_neg_llN_sq_small.and
    Params.evLargeN))))).and (latBoxPrim_card_ν_tn_bounds hC)).mono ?_
  rintro P hP ⟨⟨hSX, hO, hside, hg, ⟨hx1, -, -⟩, hL⟩, hnu⟩ C hCP D A hset w hw
  subst hCP
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  obtain ⟨Eq, -, -, hEq⟩ := hside C rfl D A hset
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hL0 : 0 ≤ L13 C.P.N (-0.85) := (exp_pos _).le
  have hΛ := hL.lam
  have hS := hSX C rfl D A hset w hw
  have ho := hO C rfl D A hset w hw
  have hb : C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w := (hEq w hw true).1
  have ha01 := C.E0_mem_Icc (U := C.sliceS D) (φ := fun c => C.gU D w (C.f c w.1 w.2))
    (fun c => hgU _)
  set ψ : C.Vec → ℝ := fun c => if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
      (p : ℤ) ∣ C.f c w.1 w.2 then C.gV D w (C.f c w.1 w.2) else 0 with hψ
  set Φ1 : C.Vec → C.Vec → ℝ := fun cS cO =>
    if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
        (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
          (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
    then C.Xa D w cS cO else 0 with hΦ1
  set Φ2 : C.Vec → C.Vec → ℝ := fun cS cO => C.gU D w (C.f cS w.1 w.2) * ψ cO with hΦ2
  have hmono : C.E2 (C.sliceS D) (C.sliceO D)
      (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => Φ1 cS cO + Φ2 cS cO) :=
    C.E2_mono fun cS _ cO _ => C.esk_le D w cS cO hgU hgV
  rw [C.E2_add] at hmono
  have e2 : C.E2 (C.sliceS D) (C.sliceO D) Φ2 =
      C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) * C.E0 (C.sliceO D) ψ :=
    C.E2_mul (C.sliceS D) (C.sliceO D) (fun c => C.gU D w (C.f c w.1 w.2)) ψ
  rw [e2] at hmono
  refine hmono.trans ?_
  have hS' : C.E2 (C.sliceS D) (C.sliceO D) Φ1 ≤ L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) +
      4 * L13 C.P.N (-5) := hS
  have ho' := ho
  refine (esk_asm_alg hx1 hε0 hL0 (C.ν1_nonneg D w) (C.ν2_nonneg D w) ha01.1 ha01.2 hb
    hS' ho' le_rfl).trans ?_
  -- fold the box-shift tail `6L_N(1/3,−5)` into the `−0.85 → −0.80` slack
  have hK : 4 * L13 C.P.N (-0.85) ≤ L13 C.P.N (-0.80) := by
    have e : L13 C.P.N (-0.80) = L13 C.P.N (-0.85) * exp (0.05 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have h4 : (4 : ℝ) ≤ exp (0.05 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.05 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 hL0
    linarith only [this]
  have h6 : 6 * L13 C.P.N (-5) ≤ L13 C.P.N (-0.85) * L13 C.P.N (-1.94) := by
    have e : L13 C.P.N (-0.85) * L13 C.P.N (-1.94) =
        L13 C.P.N (-5) * exp (2.21 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add, ← exp_add]; congr 1; ring
    have h : (6 : ℝ) ≤ exp (2.21 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (2.21 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h hε0
    linarith only [this]
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨hν1, hν2⟩ := hν w (C.A_subset_latBoxPrim hA hw)
  have hnn : L13 C.P.N (-1.94) ≤ C.ν1 D w * C.ν2 D w := by
    have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [e]
    exact mul_le_mul hν1 hν2 (exp_pos _).le (C.ν1_nonneg D w)
  have hνν0 : 0 ≤ C.ν1 D w * C.ν2 D w := mul_nonneg (C.ν1_nonneg D w) (C.ν2_nonneg D w)
  have h1 := mul_le_mul_of_nonneg_right hK hνν0
  have h2 := mul_le_mul_of_nonneg_left hnn hL0
  show 3 * L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) + 6 * L13 C.P.N (-5) ≤
    L13 C.P.N (-0.80) * (C.ν1 D w * C.ν2 D w)
  nlinarith only [h1, h2, h6]

/-! #### Numerics of the depth-2 assemblies -/

theorem exp_neg27_llN_sq_le_inv72 : EvParams fun P => exp (-27 * P.llN ^ 2) ≤ 1 / 72 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num)]
    with N h P hPN _
  subst hPN; unfold Params.llN; exact h

theorem fu_alg {x E ε L3 nn : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε) (hεL : ε ≤ L3)
    (hεn : ε ≤ L3 * nn) (hnn : 0 ≤ nn) (hE : 24 * x + 165 * L3 ≤ E) :
    (1 + 6 * ε) * (1 + 4 * x) ^ 2 * nn + 15 * ε ≤ (1 + E) * nn := by
  have hxx : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
  have hεx : ε * x ≤ ε := mul_le_of_le_one_right hε0 hx1
  have hεxx : ε * (x * x) ≤ ε := (mul_le_mul_of_nonneg_left hxx hε0).trans hεx
  have h1 : (1 + 6 * ε) * (1 + 4 * x) ^ 2 ≤ 1 + 24 * x + 150 * ε := by
    have : (1 + 6 * ε) * (1 + 4 * x) ^ 2 =
        1 + 8 * x + 16 * (x * x) + 6 * ε + 48 * (ε * x) + 96 * (ε * (x * x)) := by ring
    rw [this]; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hnn
  have s1 : ε * nn ≤ L3 * nn := mul_le_mul_of_nonneg_right hεL hnn
  have s2 := mul_le_mul_of_nonneg_right hE hnn
  nlinarith [h2, s1, s2, hεn]

/-- First moment, upper: the constants of `(1 + 6ε)(1 + 4x)²νν + 15ε ≤ (1 + e^{−26(ln ln N)²})νν`
for `νν ≥ L_N(1/3,−1.94)`. -/
theorem E2_Xa_le_numeric : EvParams fun P => ∀ nn : ℝ, L13 P.N (-1.94) ≤ nn →
    (1 + 6 * L13 P.N (-5)) * (1 + 4 * exp (-27 * P.llN ^ 2)) ^ 2 * nn + 15 * L13 P.N (-5) ≤
      (1 + exp (-26 * P.llN ^ 2)) * nn := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_exp_loglog_le 48 (a := 27) (b := 26) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 330 0 26 (ε := 3.06) (by norm_num),
    eventually_L13_mono (a := -5) (b := -3.06) (by norm_num),
    eventually_exp_loglog_le (a := 27) (η := 1) (by norm_num) (by norm_num)]
    with N h1 h2 h3 h4 P hPN _
  subst hPN; unfold Params.llN
  intro nn hnn
  simp only [pow_zero, mul_one] at h2
  have hL3 : 0 < L13 (P.N : ℝ) (-3.06) := exp_pos _
  have hn0 : 0 < L13 (P.N : ℝ) (-1.94) := exp_pos _
  have hε : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-3.06) * L13 (P.N : ℝ) (-1.94) := by
    rw [L13_mul]; norm_num
  refine fu_alg (exp_pos _).le h4 (exp_pos _).le h3 ?_ (hn0.le.trans hnn) ?_
  · rw [hε]; exact mul_le_mul_of_nonneg_left hnn hL3.le
  · linarith

theorem polylog10_mul_exp_le : ∀ᶠ N : ℕ in Filter.atTop,
    12 * ((log (N : ℝ)) ^ 10 * exp (-34 * log (log (N : ℝ)) ^ 2)) ≤
      exp (-27 * log (log (N : ℝ)) ^ 2) := by
  filter_upwards [eventually_loglog_ge 3, eventually_log_ge 1] with N h3 h1
  have hpos : 0 < log (N : ℝ) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = log (log (N : ℝ)) := ⟨_, rfl⟩
  rw [← ht] at h3 ⊢
  have hexp : log (N : ℝ) = exp t := by rw [ht, exp_log hpos]
  have h10 : (log (N : ℝ)) ^ 10 = exp (10 * t) := by
    rw [hexp, ← exp_nat_mul]; norm_num
  have hk : 12 ≤ exp (7 * t ^ 2 - 10 * t) := by
    have := add_one_le_exp (7 * t ^ 2 - 10 * t)
    nlinarith [sq_nonneg (t - 3)]
  rw [h10]
  calc 12 * (exp (10 * t) * exp (-34 * t ^ 2))
      ≤ exp (7 * t ^ 2 - 10 * t) * (exp (10 * t) * exp (-34 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = exp (-27 * t ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 1; ring

/-- First moment, lower: `6ε + δ + 15L_N(1/3,−3.06) ≤ 6e^{−27(ln ln N)²}` with
`δ = (ln N)^{10}(e^{−34(ln ln N)²} + L_N(1/3,−3.99))`. -/
theorem E2_Zclean_ge_numeric : EvParams fun P =>
    6 * L13 P.N (-5) + ((log (P.N : ℝ)) ^ 10 * exp (-34 * P.llN ^ 2) +
      (log (P.N : ℝ)) ^ 10 * L13 P.N (-3.99)) + 15 * L13 P.N (-3.06) ≤
        6 * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [polylog10_mul_exp_le,
    eventually_polylog_L13_le_exp_loglog 24 10 27 (ε := 3.99) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 90 0 27 (ε := 3.06) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 24 0 27 (ε := 5) (by norm_num),
    eventually_log_ge 0] with N h1 h2 h3 h4 h5 P hPN _
  subst hPN; unfold Params.llN
  simp only [pow_zero, mul_one] at h3 h4
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 := pow_le_pow_left₀ h5 (by linarith) 10
  have hL : 0 ≤ L13 (P.N : ℝ) (-3.99) := (exp_pos _).le
  have hK := mul_le_mul_of_nonneg_right hp hL
  have hx : 0 ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) := (exp_pos _).le
  linarith

theorem fl_alg {ε x δ L μ Sν cE E : ℝ} (hε0 : 0 ≤ ε) (hx0 : 0 ≤ x) (hxs : x ≤ 1 / 72)
    (hδ0 : 0 ≤ δ) (hL0 : 0 ≤ L) (hsm : 6 * ε + δ + 15 * L ≤ 6 * x) (hμ : 0 ≤ μ)
    (hSν : μ * (1 - δ) ≤ Sν) (hC : cE ≤ 15 * L * μ)
    (hE : (1 - 6 * ε) * (1 - 6 * x) * Sν - cE ≤ E) : (1 - 12 * x) * μ ≤ E := by
  have hεx : ε ≤ x := by linarith
  have ha0 : 0 ≤ 1 - 6 * ε := by linarith
  have hb0 : 0 ≤ 1 - 6 * x := by linarith
  have hab0 : 0 ≤ (1 - 6 * ε) * (1 - 6 * x) := mul_nonneg ha0 hb0
  have hab1 : (1 - 6 * ε) * (1 - 6 * x) ≤ 1 := by
    nlinarith [mul_nonneg hε0 (sub_nonneg.2 hxs), mul_nonneg hε0 hx0]
  have h_ab : 1 - 6 * ε - 6 * x ≤ (1 - 6 * ε) * (1 - 6 * x) := by
    nlinarith [mul_nonneg hε0 hx0]
  have P_a := mul_le_mul_of_nonneg_left hSν hab0
  have P_b : 0 ≤ μ * δ * (1 - (1 - 6 * ε) * (1 - 6 * x)) :=
    mul_nonneg (mul_nonneg hμ hδ0) (by linarith)
  have P_c := mul_le_mul_of_nonneg_left h_ab hμ
  have P_d := mul_le_mul_of_nonneg_left hsm hμ
  nlinarith [P_a, P_b, P_c, P_d, hC, hE]

theorem adm_alg {x ε lam s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 72) (hε0 : 0 ≤ ε) (hεq : ε ≤ x / 1000)
    (hε2 : ε ≤ x / 1000 * lam ^ 2) (hε4 : ε ≤ x / 1000 * lam ^ 4) (hlam : 0 < lam)
    (hs1 : 0 ≤ s₁) (hs2 : 0 ≤ s₂) (ho1 : 0 ≤ o₁) (ho2 : 0 ≤ o₂) (hs12 : 0 ≤ s₁₂)
    (ho12 : 0 ≤ o₁₂)
    (m11 : lam ≤ n₁₁) (m21 : lam ≤ n₂₁) (m12 : lam ≤ n₁₂) (m22 : lam ≤ n₂₂)
    (l11 : (1 - 3 * x) * n₁₁ ≤ s₁) (l21 : (1 - 3 * x) * n₂₁ ≤ o₁)
    (l12 : (1 - 3 * x) * n₁₂ ≤ s₂) (l22 : (1 - 3 * x) * n₂₂ ≤ o₂)
    (hS : s₁₂ ≤ (1 + 4 * x) * n₁₁ * s₂ + 2 * ε) (hO : o₁₂ ≤ (1 + 4 * x) * n₂₁ * o₂ + 2 * ε)
    (h12 : l₁₂ ≤ (1 + 6 * ε) * (s₁₂ * o₁₂) + 15 * ε)
    (h1 : (1 - 6 * ε) * (s₁ * o₁) - 15 * ε ≤ l₁)
    (h2 : (1 - 6 * ε) * (s₂ * o₂) - 15 * ε ≤ l₂) :
    l₁₂ ≤ (1 + 25 * x) * l₁ * l₂ := by
  have hq0 : 0 ≤ x / 1000 := by linarith
  have hb0 : 0 ≤ 1 - 3 * x := by linarith
  have hb95 : (19 : ℝ) / 20 ≤ 1 - 3 * x := by linarith
  have lowb : ∀ n s : ℝ, lam ≤ n → (1 - 3 * x) * n ≤ s → 19 / 20 * lam ≤ s := by
    intro n s hn hs
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn hb0, mul_nonneg (sub_nonneg.2 hb95) hlam.le]
  have hs1' := lowb _ _ m11 l11
  have ho1' := lowb _ _ m21 l21
  have hs2' := lowb _ _ m12 l12
  have ho2' := lowb _ _ m22 l22
  have prod : ∀ s t : ℝ, 19 / 20 * lam ≤ s → 19 / 20 * lam ≤ t → lam ^ 2 ≤ 2 * (s * t) := by
    intro s t hs ht
    nlinarith only [mul_le_mul hs ht (by linarith only [hlam]) (by linarith only [hs, hlam]),
        sq_nonneg lam]
  have hSS := prod _ _ hs1' hs2'
  have hOO := prod _ _ ho1' ho2'
  have hP1 := prod _ _ hs1' ho1'
  have hP2 := prod _ _ hs2' ho2'
  have side : ∀ a1 a2 n s : ℝ, 0 ≤ a2 → lam ^ 2 ≤ 2 * (a1 * a2) → (1 - 3 * x) * n ≤ a1 →
      s ≤ (1 + 4 * x) * n * a2 + 2 * ε → (1 - 3 * x) * s ≤ (1 + 4 * x + x / 250) * (a1 * a2) := by
    intro a1 a2 n s ha2 hl hn hs
    have e1 := mul_le_mul_of_nonneg_left hs hb0
    have e2 := mul_le_mul_of_nonneg_left hn (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 4 * x) ha2)
    have e3 := mul_le_mul_of_nonneg_left hl hq0
    have e4 := mul_nonneg hε0 hx0
    nlinarith only [e1, e2, e3, e4, hl, hn, hs, hε2, hx0, hq0, mul_le_mul_of_nonneg_left hε2 hb0,
        mul_nonneg hq0 hb0]
  have bS := side _ _ _ _ hs2 hSS l11 hS
  have bO := side _ _ _ _ ho2 hOO l21 hO
  have hAn : 0 ≤ 1 + 4 * x + x / 250 := by linarith
  have b2 : (1 - 3 * x) ^ 2 * (s₁₂ * o₁₂) ≤
      (1 + 4 * x + x / 250) ^ 2 * ((s₁ * o₁) * (s₂ * o₂)) := by
    have := mul_le_mul bS bO (mul_nonneg hb0 ho12) (mul_nonneg hAn (mul_nonneg hs1 hs2))
    nlinarith only [this]
  have lowl : ∀ s o l : ℝ, 0 ≤ s → 0 ≤ o → lam ^ 2 ≤ 2 * (s * o) →
      (1 - 6 * ε) * (s * o) - 15 * ε ≤ l → (1 - 36 * (x / 1000)) * (s * o) ≤ l := by
    intro s o l hs ho hso h
    have t1 : ε * (s * o) ≤ (x / 1000) * (s * o) :=
        mul_le_mul_of_nonneg_right hεq (mul_nonneg hs ho)
    have t2 := mul_le_mul_of_nonneg_left hso hq0
    nlinarith only [h, t1, t2, hε2]
  have hl1 := lowl _ _ _ hs1 ho1 hP1 h1
  have hl2 := lowl _ _ _ hs2 ho2 hP2 h2
  have hc0 : 0 ≤ 1 - 36 * (x / 1000) := by linarith
  have hP1nn : 0 ≤ s₁ * o₁ := mul_nonneg hs1 ho1
  have hP2nn : 0 ≤ s₂ * o₂ := mul_nonneg hs2 ho2
  have hll : (1 - 36 * (x / 1000)) ^ 2 * ((s₁ * o₁) * (s₂ * o₂)) ≤ l₁ * l₂ := by
    have := mul_le_mul hl1 hl2 (mul_nonneg hc0 hP2nn)
      (le_trans (mul_nonneg hc0 hP1nn) hl1)
    nlinarith only [this]
  have hP12 : lam ^ 4 ≤ 4 * ((s₁ * o₁) * (s₂ * o₂)) := by
    have := mul_le_mul hP1 hP2 (sq_nonneg lam)
        (by linarith [mul_nonneg hs1 ho1] : (0 : ℝ) ≤ 2 * (s₁ * o₁))
    nlinarith only [this]
  have e : 15 * ε ≤ 60 * (x / 1000) * ((s₁ * o₁) * (s₂ * o₂)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hP12 hq0, hε4]
  have hb1 : (1 - 3 * x) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hx0 (sub_nonneg.2 hx1), hx0]
  have h12' : (1 - 3 * x) ^ 2 * l₁₂ ≤
      ((1 + 6 * (x / 1000)) * (1 + 4 * x + x / 250) ^ 2 + 60 * (x / 1000)) *
        ((s₁ * o₁) * (s₂ * o₂)) := by
    have t1 := mul_le_mul_of_nonneg_left h12 (sq_nonneg (1 - 3 * x))
    have t2 : (1 + 6 * ε) * ((1 - 3 * x) ^ 2 * (s₁₂ * o₁₂)) ≤
        (1 + 6 * (x / 1000)) * ((1 + 4 * x + x / 250) ^ 2 * ((s₁ * o₁) * (s₂ * o₂))) :=
      mul_le_mul (by linarith) b2 (mul_nonneg (sq_nonneg _) (mul_nonneg hs12 ho12)) (by linarith)
    have t3 : (1 - 3 * x) ^ 2 * (15 * ε) ≤ 15 * ε :=
      mul_le_of_le_one_left (by linarith) hb1
    nlinarith only [t1, t2, t3, e]
  have hx2 : x ^ 2 ≤ x / 72 := by nlinarith only [mul_nonneg hx0 (sub_nonneg.2 hx1)]
  have hx4 : x ^ 4 ≤ x ^ 3 / 72 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 3)]
  have hK : (1 + 6 * (x / 1000)) * (1 + 4 * x + x / 250) ^ 2 + 60 * (x / 1000) ≤
      (1 + 25 * x) * (1 - 3 * x) ^ 2 * (1 - 36 * (x / 1000)) ^ 2 := by
    nlinarith only [hx2, hx4, pow_nonneg hx0 3, pow_nonneg hx0 5, hx0, hx1]
  have hPP : 0 ≤ (s₁ * o₁) * (s₂ * o₂) := mul_nonneg hP1nn hP2nn
  have hbpos : 0 < (1 - 3 * x) ^ 2 := pow_pos (by linarith) 2
  refine le_of_mul_le_mul_left ?_ hbpos
  calc (1 - 3 * x) ^ 2 * l₁₂ ≤ _ := h12'
    _ ≤ ((1 + 25 * x) * (1 - 3 * x) ^ 2 * (1 - 36 * (x / 1000)) ^ 2) *
          ((s₁ * o₁) * (s₂ * o₂)) := mul_le_mul_of_nonneg_right hK hPP
    _ = ((1 + 25 * x) * (1 - 3 * x) ^ 2) *
          ((1 - 36 * (x / 1000)) ^ 2 * ((s₁ * o₁) * (s₂ * o₂))) := by ring
    _ ≤ ((1 + 25 * x) * (1 - 3 * x) ^ 2) * (l₁ * l₂) :=
          mul_le_mul_of_nonneg_left hll (mul_nonneg (by linarith) (sq_nonneg _))
    _ = (1 - 3 * x) ^ 2 * ((1 + 25 * x) * l₁ * l₂) := by ring

/-- Adjacent pairs: the real-number core of `exists_E2_Xa_mul_le_of_APAdmissible`
(`(1+4x)²/(1−3x)² ≤ 1 + 25x`, and the
additive errors `2ε`, `6ε`, `15ε` are absorbed since all `ν ≥ L_N(1/3,−0.97)`). -/
theorem E2_Xa_mul_APAdmissible_numeric : EvParams fun P =>
    ∀ s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ : ℝ,
    0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ o₁ → 0 ≤ o₂ → 0 ≤ s₁₂ → 0 ≤ o₁₂ →
    L13 P.N (-0.97) ≤ n₁₁ → L13 P.N (-0.97) ≤ n₂₁ →
    L13 P.N (-0.97) ≤ n₁₂ → L13 P.N (-0.97) ≤ n₂₂ →
    (1 - 3 * exp (-27 * P.llN ^ 2)) * n₁₁ ≤ s₁ → (1 - 3 * exp (-27 * P.llN ^ 2)) * n₂₁ ≤ o₁ →
    (1 - 3 * exp (-27 * P.llN ^ 2)) * n₁₂ ≤ s₂ → (1 - 3 * exp (-27 * P.llN ^ 2)) * n₂₂ ≤ o₂ →
    s₁₂ ≤ (1 + 4 * exp (-27 * P.llN ^ 2)) * n₁₁ * s₂ + 3 * L13 P.N (-5) →
    o₁₂ ≤ (1 + 4 * exp (-27 * P.llN ^ 2)) * n₂₁ * o₂ + 3 * L13 P.N (-5) →
    l₁₂ ≤ (1 + 6 * L13 P.N (-5)) * (s₁₂ * o₁₂) + 15 * L13 P.N (-5) →
    (1 - 6 * L13 P.N (-5)) * (s₁ * o₁) - 15 * L13 P.N (-5) ≤ l₁ →
    (1 - 6 * L13 P.N (-5)) * (s₂ * o₂) - 15 * L13 P.N (-5) ≤ l₂ →
    l₁₂ ≤ (1 + 25 * exp (-27 * P.llN ^ 2)) * l₁ * l₂ := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le_exp_loglog 2000 0 27 (ε := 1.12) (by norm_num),
    eventually_L13_mono (a := -5) (b := -1.12) (by norm_num),
    eventually_L13_mono (a := -3.06) (b := -1.12) (by norm_num),
    eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num)]
    with N h1 h2 h3 h4 P hPN _
  subst hPN; unfold Params.llN
  intro s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ hs1 hs2 ho1 ho2 hs12 ho12 m11 m21 m12 m22 l11
      l21 l12 l22 hS hO h12 hl1 hl2
  simp only [pow_zero, mul_one] at h1
  have hq : L13 (P.N : ℝ) (-1.12) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) / 2000 := by linarith
  have hlam : 0 < L13 (P.N : ℝ) (-0.97) := exp_pos _
  have e2 : L13 (P.N : ℝ) (-0.97) ^ 2 = L13 (P.N : ℝ) (-1.94) := by
    rw [sq, L13_mul]; norm_num
  have e4 : L13 (P.N : ℝ) (-0.97) ^ 4 = L13 (P.N : ℝ) (-3.88) := by
    have : L13 (P.N : ℝ) (-0.97) ^ 4 = L13 (P.N : ℝ) (-0.97) ^ 2 * L13 (P.N : ℝ) (-0.97) ^ 2 := by
      ring
    rw [this, e2, L13_mul]; norm_num
  have f2 : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-3.06) * L13 (P.N : ℝ) (-1.94) := by
    rw [L13_mul]; norm_num
  have f4 : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-1.12) * L13 (P.N : ℝ) (-3.88) := by
    rw [L13_mul]; norm_num
  have hε0 : 0 ≤ L13 (P.N : ℝ) (-5) := (exp_pos _).le
  have hx0 : 0 ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) := (exp_pos _).le
  have hε' : L13 (P.N : ℝ) (-5) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) / 2000 := (h2).trans hq
  have hxs := h4
  -- apply `adm_alg` with `ε := (3/2) L_N(1/3,-5)`
  have hsq := (exp_pos (-27 * log (log (P.N : ℝ)) ^ 2)).le
  have hL194 : 0 ≤ L13 (P.N : ℝ) (-1.94) := (exp_pos _).le
  have hL388 : 0 ≤ L13 (P.N : ℝ) (-3.88) := (exp_pos _).le
  refine adm_alg (ε := 3 / 2 * L13 (P.N : ℝ) (-5)) hx0 (by linarith only [hxs])
    (by linarith only [hε0]) (by linarith only [hε', hx0])
    ?_ ?_ hlam hs1 hs2 ho1 ho2 hs12 ho12 m11 m21 m12 m22 l11 l21 l12 l22
    (by linarith only [hS]) (by linarith only [hO]) ?_ ?_ ?_
  · rw [e2, f2]
    have := mul_le_mul_of_nonneg_right (h3.trans hq) hL194
    nlinarith only [this, mul_nonneg hsq hL194]
  · rw [e4, f4]
    have := mul_le_mul_of_nonneg_right hq hL388
    nlinarith only [this, mul_nonneg hsq hL388]
  · nlinarith only [h12, mul_nonneg hε0 (mul_nonneg hs12 ho12), hε0]
  · nlinarith only [hl1, mul_nonneg hε0 (mul_nonneg hs1 ho1), hε0]
  · nlinarith only [hl2, mul_nonneg hε0 (mul_nonneg hs2 ho2), hε0]

/-- **L4.4(1) step (first moment, upper)** (PDF pp. 35–36): shift parametrization by
`P_anc`, Proposition 2.4, Lemma 3.5(4)(a),(3) and Lemma 4.2(3)(a),(4) give
`E_{U_S}[U_a] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a)` and the same for `V_a` on `U_O`; the product law
and the transfer give `E[X_a] ≤ (1 + e^{−26(ln ln N)²})ν₁(a)ν₂(a)`. -/
theorem E2_Xa_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.νν D w := by
  classical
  have H := (((E0_sliceS_gU_le hC).and (E0_sliceO_gV_le hC)).and
    (abs_E2_lap_sub_P0_le.and (latBoxPrim_card_ν_tn_bounds hC))).and
    (gU_gV_mem_Icc.and E2_Xa_le_numeric)
  refine H.mono fun P _ ⟨⟨⟨hS, hO⟩, htr, hnu⟩, hg, hnum⟩ => ?_
  intro C hCP D A hset lap w hw
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨hν1, hν2⟩ := hν w (C.A_subset_latBoxPrim hA hw)
  have hS' := hS C rfl D A hset w hw
  have hO' := hO C rfl D A hset w hw
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have a0 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hgU _).1
  have b0 : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hgV _).1
  have n1 := C.ν1_nonneg D w
  have n2 := C.ν2_nonneg D w
  have hP0 : C.E2 (C.US D false) (C.UO D false) (C.Xa D w) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w := by
    rw [C.US_false, C.UO_false, C.E2_Xa]
    calc _ ≤ ((1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w) *
            ((1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w) :=
          mul_le_mul hS' hO' b0 (mul_nonneg (by linarith only [hx0]) n1)
      _ = (1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w := by unfold PolyCtx.νν; ring
  have hnn : L13 C.P.N (-1.94) ≤ C.νν D w := by
    have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [e]
    unfold PolyCtx.νν
    exact mul_le_mul hν1 hν2 (exp_pos _).le n1
  have hN := hnum _ hnn
  have h6 : 0 ≤ L13 C.P.N (-5) * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w) :=
    mul_nonneg hε0 (mul_nonneg (sq_nonneg _) (C.νν_nonneg D w))
  cases lap
  · exact hP0.trans (by linarith [hN, h6, hε0])
  · have ht := htr C rfl D A hset w hw w hw (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁)
      (fun m₁ _ n₁ _ => Icc01_mul (hgU m₁) (hgV n₁))
    have hX : C.evalFn w w (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁) = C.Xa D w := rfl
    rw [hX] at ht
    have hb := (C.E2_lap_bounds true _ hε0 (fun cS cO => C.Xa_nonneg D w cS cO) ht).1
    calc _ ≤ (1 + 6 * L13 C.P.N (-5)) * C.E2 (C.US D false) (C.UO D false) (C.Xa D w) +
          15 * L13 C.P.N (-5) := hb
      _ ≤ (1 + 6 * L13 C.P.N (-5)) * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w) +
          15 * L13 C.P.N (-5) := by
        have h7 := mul_le_mul_of_nonneg_left hP0
          (by linarith only [hε0] : (0 : ℝ) ≤ 1 + 6 * L13 C.P.N (-5))
        linarith only [h7]
      _ ≤ _ := by linarith only [hN]

/-- **L4.4(1) step (first moment, lower)** (PDF pp. 36–37): control of
`P₀(q² ∣ f(a₁) | U_S)` and `P₀(q ∣ f(a₁) | U_O)` by the shift `3q^{1−s}P_anc w₀ Y^{d−r}` gives
`E[X_{a₁}] = (1 + O(e^{−27(ln ln N)²}))ν₁ν₂` outside `E_q`; with
`|A⁰ \ A_clean| ≤ e^{−34(ln ln N)²}|A⁰|` and `(ln N)^{10}` comparability,
`E[Z̃_clean] ≥ (1 − 12e^{−27(ln ln N)²})μ_node(q)`. -/
theorem E2_Zclean_ge (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap,
      (1 - 12 * exp (-27 * P.llN ^ 2)) * C.μnode D ≤
        C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) := by
  classical
  have H := (((exists_E0_gU_gV_ge hC).and abs_E2_lap_sub_P0_le).and
    ((latBoxPrim_card_ν_tn_bounds hC).and (L13_le_μnode_and_νν_comparable hC))).and
    ((gU_gV_mem_Icc.and E2_Zclean_ge_numeric).and exp_neg27_llN_sq_le_inv72)
  refine H.mono fun P _ ⟨⟨⟨hlow, htr⟩, hnu, hmu⟩, ⟨hg, hsm⟩, hxs⟩ => ?_
  intro C hCP D A hset lap
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨Eq, hEqA, hEqc, hlow'⟩ := hlow C rfl D A hset
  obtain ⟨hμ, hcmp⟩ := hmu C rfl D A hset
  obtain ⟨hcard, hν, -⟩ := hnu C rfl D A hset
  have hAA0 : A ⊆ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hA
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hK0 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 := by positivity
  have hεx : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) := by
    have h1 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * exp (-34 * C.P.llN ^ 2) :=
      mul_nonneg hK0 (exp_pos _).le
    have h2 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99) := mul_nonneg hK0 (exp_pos _).le
    have h3 : 0 ≤ L13 C.P.N (-3.06) := (exp_pos _).le
    linarith
  -- the per-point lower bound, for `w ∈ A \ E_q`
  have hper : ∀ w ∈ A \ Eq,
      (1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w -
          15 * L13 C.P.N (-5) ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := by
    intro w hw
    have hwA := (Finset.mem_sdiff.1 hw).1
    obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hwA
    obtain ⟨hν1, hν2⟩ := hν w (hAA0 hwA)
    obtain ⟨l1, l2⟩ := hlow' w hw
    have n1 := C.ν1_nonneg D w
    have n2 := C.ν2_nonneg D w
    have a0 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) :=
      C.E0_nonneg fun c _ => (hgU _).1
    have hp : (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w ≤
        C.E2 (C.US D false) (C.UO D false) (C.Xa D w) := by
      rw [C.US_false, C.UO_false, C.E2_Xa]
      have c2 : 0 ≤ (1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w :=
        mul_nonneg (by linarith) n2
      have e1 : ((1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w) *
          ((1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w) =
          (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w +
            9 * (exp (-27 * C.P.llN ^ 2) ^ 2 * C.νν D w) := by unfold PolyCtx.νν; ring
      have e2 : 0 ≤ exp (-27 * C.P.llN ^ 2) ^ 2 * C.νν D w :=
        mul_nonneg (sq_nonneg _) (C.νν_nonneg D w)
      have := mul_le_mul l1 l2 c2 a0
      linarith
    have ht := htr C rfl D A hset w hwA w hwA (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁)
      (fun m₁ _ n₁ _ => Icc01_mul (hgU m₁) (hgV n₁))
    have hX : C.evalFn w w (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁) = C.Xa D w := rfl
    rw [hX] at ht
    have hb := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w cS cO) ht).2
    have h1 : 0 ≤ 1 - 6 * L13 C.P.N (-5) := by linarith
    have := mul_le_mul_of_nonneg_left hp h1
    linarith
  -- summing over `A \ E_q`
  have he0 : ∀ w, 0 ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := fun w =>
    C.E2_nonneg fun _ _ _ _ => C.Xa_nonneg D w _ _
  have hm_eq : C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) =
      ∑ w ∈ A, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := by
    unfold PolyCtx.Zclean; exact C.E2_sum A (C.US D lap) (C.UO D lap) (fun w => C.Xa D w)
  have hZ : ∑ w ∈ A \ Eq, ((1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
      C.νν D w - 15 * L13 C.P.N (-5)) ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) := by
    rw [hm_eq]
    calc _ ≤ ∑ w ∈ A \ Eq, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) :=
          Finset.sum_le_sum hper
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ => he0 w
  have hsum_eq : ∑ w ∈ A \ Eq, ((1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
      C.νν D w - 15 * L13 C.P.N (-5)) =
      (1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
        ∑ w ∈ A \ Eq, C.νν D w - ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  -- `∑_{A \ E_q} νν ≥ μ(1 − δ)`
  set A0 := C.P.latBoxPrim D.q D.rq with hA0
  set μ := C.μnode D with hμdef
  have hμsum : μ = ∑ w ∈ A0, C.νν D w := rfl
  have hμ0 : 0 < μ := lt_of_lt_of_le (exp_pos _) hμ
  have hn0 : (0 : ℝ) < A0.card := lt_of_lt_of_le (exp_pos _) hcard
  have hνmax : ∀ w ∈ A0, C.νν D w ≤ (log (C.P.N : ℝ)) ^ 10 * μ / A0.card := by
    intro w hw
    rw [le_div_iff₀ hn0]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ A0) => hcmp w hw w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    rw [hμsum]; linarith
  have hsub : A \ Eq ⊆ A0 := (Finset.sdiff_subset (s := A) (t := Eq)).trans hAA0
  have hsd := Finset.sum_sdiff (f := fun w => C.νν D w) hsub
  have hloss : ∑ w ∈ A0 \ (A \ Eq), C.νν D w ≤
      ((A0 \ (A \ Eq)).card : ℝ) * ((log (C.P.N : ℝ)) ^ 10 * μ / A0.card) := by
    calc _ ≤ ∑ _w ∈ A0 \ (A \ Eq), (log (C.P.N : ℝ)) ^ 10 * μ / A0.card :=
          Finset.sum_le_sum fun w hw => hνmax w (Finset.sdiff_subset hw)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardloss : ((A0 \ (A \ Eq)).card : ℝ) ≤ exp (-34 * C.P.llN ^ 2) * A0.card + 1 := by
    have h1 : A0 \ (A \ Eq) ⊆ (A0 \ A) ∪ Eq := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      rw [Finset.mem_union, Finset.mem_sdiff]
      by_cases hwA : w ∈ A
      · right; by_contra hE; exact hw.2 (Finset.mem_sdiff.2 ⟨hwA, hE⟩)
      · left; exact ⟨hw.1, hwA⟩
    have h2 : (A0 \ (A \ Eq)).card ≤ (A0 \ A).card + Eq.card :=
      (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (A0 \ A).card + A.card = A0.card := Finset.card_sdiff_add_card_eq_card hAA0
    have h4 : (1 - exp (-34 * C.P.llN ^ 2)) * (A0.card : ℝ) ≤ A.card := hA.2.1
    have h5 : ((A0 \ A).card : ℝ) + A.card = A0.card := by exact_mod_cast h3
    have h6 : (Eq.card : ℝ) ≤ 1 := by exact_mod_cast hEqc
    have h2' : ((A0 \ (A \ Eq)).card : ℝ) ≤ (A0 \ A).card + Eq.card := by exact_mod_cast h2
    linarith
  have hq : (log (C.P.N : ℝ)) ^ 10 * μ / A0.card * A0.card = (log (C.P.N : ℝ)) ^ 10 * μ :=
    div_mul_cancel₀ _ hn0.ne'
  have hqle : (log (C.P.N : ℝ)) ^ 10 * μ / A0.card ≤
      (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99) * μ := by
    rw [div_le_iff₀ hn0]
    have h1 : L13 C.P.N (-3.99) * L13 C.P.N 3.99 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    have h2 : 1 ≤ L13 C.P.N (-3.99) * A0.card :=
      calc (1 : ℝ) = L13 C.P.N (-3.99) * L13 C.P.N 3.99 := h1.symm
        _ ≤ L13 C.P.N (-3.99) * A0.card := mul_le_mul_of_nonneg_left hcard (exp_pos _).le
    have h3 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * μ := mul_nonneg hK0 hμ0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hSν : μ * (1 - ((log (C.P.N : ℝ)) ^ 10 * exp (-34 * C.P.llN ^ 2) +
      (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99))) ≤ ∑ w ∈ A \ Eq, C.νν D w := by
    have hc0 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * μ / A0.card :=
      div_nonneg (mul_nonneg hK0 hμ0.le) hn0.le
    have h1 := mul_le_mul_of_nonneg_right hcardloss hc0
    have e1 : (exp (-34 * C.P.llN ^ 2) * A0.card + 1) * ((log (C.P.N : ℝ)) ^ 10 * μ / A0.card) =
        exp (-34 * C.P.llN ^ 2) * ((log (C.P.N : ℝ)) ^ 10 * μ) +
          (log (C.P.N : ℝ)) ^ 10 * μ / A0.card := by
      linear_combination exp (-34 * C.P.llN ^ 2) * hq
    linarith [hsd, hloss, h1, e1, hqle, hμsum]
  -- the additive loss `|A \ E_q| · 15ε ≤ 15 L_N(1/3,−3.06) μ`
  have hcA0 : A0.card * L13 C.P.N (-1.94) ≤ μ := by
    have : ∑ _w ∈ A0, L13 C.P.N (-1.94) ≤ μ := by
      rw [hμsum]
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨h1, h2⟩ := hν w hw
      have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [e]
      unfold PolyCtx.νν
      exact mul_le_mul h1 h2 (exp_pos _).le (C.ν1_nonneg D w)
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have hcardA : ((A \ Eq).card : ℝ) ≤ A0.card := by exact_mod_cast Finset.card_le_card hsub
  have hCbound : ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) ≤ 15 * L13 C.P.N (-3.06) * μ := by
    have h1 : L13 C.P.N (-1.94) * L13 C.P.N 1.94 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    have h2 : (A0.card : ℝ) ≤ μ * L13 C.P.N 1.94 := by
      calc (A0.card : ℝ) = (A0.card * L13 C.P.N (-1.94)) * L13 C.P.N 1.94 := by
            rw [mul_assoc, h1, mul_one]
        _ ≤ μ * L13 C.P.N 1.94 := mul_le_mul_of_nonneg_right hcA0 (exp_pos _).le
    have h3 : L13 C.P.N (-5) * L13 C.P.N 1.94 = L13 C.P.N (-3.06) := by
      rw [L13_mul]; norm_num
    have h4 : 0 ≤ 15 * L13 C.P.N (-5) := by linarith
    calc ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) ≤ A0.card * (15 * L13 C.P.N (-5)) :=
          mul_le_mul_of_nonneg_right hcardA h4
      _ ≤ (μ * L13 C.P.N 1.94) * (15 * L13 C.P.N (-5)) := mul_le_mul_of_nonneg_right h2 h4
      _ = 15 * (L13 C.P.N (-5) * L13 C.P.N 1.94) * μ := by ring
      _ = 15 * L13 C.P.N (-3.06) * μ := by rw [h3]
  exact fl_alg hε0 hx0 hxs
    (add_nonneg (mul_nonneg hK0 (exp_pos _).le) (mul_nonneg hK0 (exp_pos _).le))
    (exp_pos _).le hsm hμ0.le hSν hCbound (hsum_eq.symm.le.trans hZ)

/-- **L4.4(1) step (AP-admissible pairs)** (PDF pp. 36–37): there is `E_q ⊆ A_clean`,
`|E_q| ≤ 1` (the `a₁` with `q² ∣ Δ_{t₀}(a₁)`), such that every AP-admissible pair
`(a₁, a₂) ∈ (A_clean \ E_q)²` obeys `E[X_{a₁}X_{a₂}] ≤ (1 + 25e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`
(upper moment bound `E[U_{a₁}U_{a₂}] ≤ (1+4e^{−27(ln ln N)²})ν₁(a₁)E[U_{a₂}] + 3L_N(1/3,−5)` plus
the matching lower bounds). -/
theorem exists_E2_Xa_mul_le_of_APAdmissible
    (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ lap,
      ∀ w₁ ∈ A \ Eq, ∀ w₂ ∈ A \ Eq, P.APAdmissible D.anc w₁ w₂ →
        C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
          (1 + 25 * exp (-27 * P.llN ^ 2)) * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₁) *
            C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) := by
  classical
  have H := (((exists_E0_gU_gV_ge hC).and (E0_gU_gV_mul_le_of_APAdmissible hC)).and
    (abs_E2_lap_sub_P0_le.and (latBoxPrim_card_ν_tn_bounds hC))).and
    (gU_gV_mem_Icc.and E2_Xa_mul_APAdmissible_numeric)
  refine H.mono fun P _ ⟨⟨⟨hlow, hpair⟩, htr, hnu⟩, hg, hnum⟩ => ?_
  intro C hCP D A hset
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨Eq, hEqA, hEqc, hlow'⟩ := hlow C rfl D A hset
  refine ⟨Eq, hEqA, hEqc, fun lap w₁ h₁ w₂ h₂ hadm => ?_⟩
  have h₁A := (Finset.mem_sdiff.1 h₁).1
  have h₂A := (Finset.mem_sdiff.1 h₂).1
  obtain ⟨hgU1, hgV1⟩ := hg C rfl D A hset w₁ h₁A
  obtain ⟨hgU2, hgV2⟩ := hg C rfl D A hset w₂ h₂A
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨n11, n21⟩ := hν w₁ (C.A_subset_latBoxPrim hA h₁A)
  obtain ⟨n12, n22⟩ := hν w₂ (C.A_subset_latBoxPrim hA h₂A)
  obtain ⟨l11, l21⟩ := hlow' w₁ h₁
  obtain ⟨l12, l22⟩ := hlow' w₂ h₂
  obtain ⟨hpS, hpO⟩ := hpair C rfl D A hset w₁ h₁A w₂ h₂A hadm
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  -- the three transfers (`X₁X₂`, `X₁`, `X₂`)
  have t12 := htr C rfl D A hset w₁ h₁A w₂ h₂A
    (fun m₁ m₂ n₁ n₂ => (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂))
    (fun m₁ m₂ n₁ n₂ =>
      Icc01_mul (Icc01_mul (hgU1 m₁) (hgV1 n₁)) (Icc01_mul (hgU2 m₂) (hgV2 n₂)))
  have t1 := htr C rfl D A hset w₁ h₁A w₂ h₂A (fun m₁ _ n₁ _ => C.gU D w₁ m₁ * C.gV D w₁ n₁)
    (fun m₁ _ n₁ _ => Icc01_mul (hgU1 m₁) (hgV1 n₁))
  have t2 := htr C rfl D A hset w₁ h₁A w₂ h₂A (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂)
    (fun _ m₂ _ n₂ => Icc01_mul (hgU2 m₂) (hgV2 n₂))
  have hX12 : C.evalFn w₁ w₂ (fun m₁ m₂ n₁ n₂ =>
      (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂)) =
      fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := rfl
  have hX1 : C.evalFn w₁ w₂ (fun m₁ _ n₁ _ => C.gU D w₁ m₁ * C.gV D w₁ n₁) = C.Xa D w₁ := rfl
  have hX2 : C.evalFn w₁ w₂ (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂) = C.Xa D w₂ := rfl
  rw [hX12] at t12
  rw [hX1] at t1
  rw [hX2] at t2
  have b12 := (C.E2_lap_bounds lap _ hε0
    (fun cS cO => mul_nonneg (C.Xa_nonneg D w₁ cS cO) (C.Xa_nonneg D w₂ cS cO)) t12).1
  have b1 := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w₁ cS cO) t1).2
  have b2 := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w₂ cS cO) t2).2
  have e12 : C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) =
      C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) *
      C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E2_Xa_mul _ _ D w₁ w₂
  have e1 := C.E2_Xa (C.sliceS D) (C.sliceO D) D w₁
  have e2 := C.E2_Xa (C.sliceS D) (C.sliceO D) D w₂
  rw [C.US_false D, C.UO_false D, e12] at b12
  rw [C.US_false D, C.UO_false D, e1] at b1
  rw [C.US_false D, C.UO_false D, e2] at b2
  have s1nn : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2)) :=
    C.E0_nonneg fun c _ => (hgU1 _).1
  have s2nn : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgU2 _).1
  have o1nn : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2)) :=
    C.E0_nonneg fun c _ => (hgV1 _).1
  have o2nn : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgV2 _).1
  have s12nn : 0 ≤ C.E0 (C.sliceS D)
      (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => mul_nonneg (hgU1 _).1 (hgU2 _).1
  have o12nn : 0 ≤ C.E0 (C.sliceO D)
      (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => mul_nonneg (hgV1 _).1 (hgV2 _).1
  exact hnum _ _ _ _ _ _ _ _ _ _ _ _ _ s1nn s2nn o1nn o2nn s12nn o12nn
    n11 n21 n12 n22 l11 l21 l12 l22 hpS hpO b12 b1 b2

/-- **L4.4(1) step (close pairs, class (iii))** (PDF p. 37): for
`0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`, Lemma 3.5(4)(b) with `u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3`
gives `E[X_{a₁}X_{a₂}] ≤ L_N(1/3,0.08) ν₁(a₁)ν₂(a₁) E[X_{a₂}] + 100 L_N(1/3,−5)`.

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. (Here the additive term comes from the box
shift on `P₀` (`15ε`) and from the transfer `P₀ → P_Lap` (`(1 + 6ε)/(1 − 6ε)` and `15ε`,
`close_lap_alg`); it is summed over the `≤ |A_clean|² ≤ μ²L_N(1/3,1.94)²` pairs in
`lemma_4_4_1`.) -/
theorem E2_Xa_mul_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂,
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        L13 P.N 0.08 * C.νν D w₁ * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) +
          100 * L13 P.N (-5) := by
  have H := ((E2_Xa_mul_le_of_classB_P0 hC).and (abs_E2_lap_sub_P0_le.and
    L13_neg_five_le_hundredth)).and gU_gV_mem_Icc
  refine H.mono fun P _ ⟨⟨h0, htr, hε⟩, hg⟩ => ?_
  intro C hCP D A hset lap w₂ hw₂ w₁ hw₁
  subst hCP
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hgU1, hgV1⟩ := hg C rfl D A hset w₁ hw₁A
  obtain ⟨hgU2, hgV2⟩ := hg C rfl D A hset w₂ hw₂
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have h := h0 C rfl D A hset w₂ hw₂ w₁ hw₁
  rw [← C.US_false D, ← C.UO_false D] at h
  have hX1 : ∀ cS cO, 0 ≤ C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := fun cS cO =>
    mul_nonneg (C.Xa_nonneg D w₁ cS cO) (C.Xa_nonneg D w₂ cS cO)
  cases lap
  · linarith only [h, hε0]
  · have ht1 := htr C rfl D A hset w₁ hw₁A w₂ hw₂
      (fun m₁ m₂ n₁ n₂ => (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂))
      (fun m₁ m₂ n₁ n₂ => Icc01_mul (Icc01_mul (hgU1 m₁) (hgV1 n₁)) (Icc01_mul (hgU2 m₂) (hgV2 n₂)))
    have ht2 := htr C rfl D A hset w₁ hw₁A w₂ hw₂
      (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂)
      (fun _ m₂ _ n₂ => Icc01_mul (hgU2 m₂) (hgV2 n₂))
    have e1 : C.evalFn w₁ w₂ (fun m₁ m₂ n₁ n₂ =>
        (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂)) =
        fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := rfl
    have e2 : C.evalFn w₁ w₂ (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂) = C.Xa D w₂ := rfl
    rw [e1] at ht1
    rw [e2] at ht2
    have b1 := (C.E2_lap_bounds true _ hε0 hX1 ht1).1
    have b2 := (C.E2_lap_bounds true _ hε0 (fun cS cO => C.Xa_nonneg D w₂ cS cO) ht2).2
    have hXi : ∀ cS cO, C.Xa D w₂ cS cO ∈ Set.Icc (0 : ℝ) 1 := fun cS cO =>
      Icc01_mul (hgU2 _) (hgV2 _)
    have hL := (C.E2_mem_Icc01 (U := C.US D true) (U' := C.UO D true) hXi)
    have h0nn : 0 ≤ C.E2 (C.US D false) (C.UO D false) (C.Xa D w₂) :=
      C.E2_nonneg fun _ _ _ _ => C.Xa_nonneg D w₂ _ _
    have hPe : C.E2 (C.US D true) (C.UO D true) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        C.E2 (C.US D true) (C.UO D true) (C.Xa D w₂) :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_left (C.Xa_nonneg D w₂ cS cO)
        (Icc01_mul (hgU1 _) (hgV1 _)).2
    refine close_lap_alg (K := L13 C.P.N 0.08 * C.νν D w₁) ?_ hε0 hε h0nn hL.1 hL.2 hPe ?_ ?_
    · exact mul_nonneg (exp_pos _).le (C.νν_nonneg D w₁)
    · have := mul_le_mul_of_nonneg_left h (by linarith only [hε0] :
        (0 : ℝ) ≤ 1 + 6 * L13 C.P.N (-5))
      linarith only [b1, this]
    · linarith only [b2]

open Classical in
/-- The `E_sk` weight as a function of the two values `f_{c̃_S}(a), f_{c̃_O}(a)`. -/
noncomputable def PolyCtx.eskFn (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ) (m n : ℤ) : ℝ :=
  @ite ℝ ((∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2, (p : ℤ) ∣ m / D.q) ∨
    (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2, (p : ℤ) ∣ n) ∨
    ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n)
    (Classical.propDecidable _) (C.gU D w m * C.gV D w n) 0

theorem PolyCtx.eskFn_mem (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ)
    (hU : ∀ m, C.gU D w m ∈ Set.Icc (0 : ℝ) 1) (hV : ∀ n, C.gV D w n ∈ Set.Icc (0 : ℝ) 1)
    (m n : ℤ) : C.eskFn D w m n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold PolyCtx.eskFn
  split_ifs
  · exact Icc01_mul (hU m) (hV n)
  · exact ⟨le_rfl, zero_le_one⟩

open Classical in
/-- **L4.4(1) step (`E_sk`)** (PDF p. 37): `a₁ ≥ (3/4)E_q > √y(j)`,
`Y_forb(a₁)Y_cross ≤ N^{J²+2J}`, and Lemma 3.6(3) along the shift of an AP-admissible partner
bound `E[X_{a₁} 1_{E_sk(a₁)}] ≤ L_N(1/3,−0.80) ν₁(a₁)ν₂(a₁) + 30 L_N(1/3,−5)`.

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. (The additive term is the transfer
`P₀ → P_Lap` loss, `esk_lap_alg_add`; the `P₀` bound `E2_Esk_Xa_le_P0` has no additive term.
It is summed over `≤ |A_clean| ≤ μ L_N(1/3,1.94)` points in `lemma_4_4_1`.) -/
theorem E2_Esk_Xa_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap)
          (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.80) * C.νν D w + 30 * L13 P.N (-5) := by
  have H := ((E2_Esk_Xa_le_P0 hC).and (abs_E2_lap_sub_P0_le.and
    L13_neg_five_le_hundredth)).and gU_gV_mem_Icc
  refine H.mono fun P _ ⟨⟨h0, htr, hε⟩, hg⟩ => ?_
  intro C hCP D A hset lap w hw
  subst hCP
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have h := h0 C rfl D A hset w hw
  rw [← C.US_false D, ← C.UO_false D] at h
  cases lap
  · linarith only [h, hε0]
  · have hG : ∀ m₁ m₂ n₁ n₂ : ℤ, (fun (m : ℤ) (_ : ℤ) (n : ℤ) (_ : ℤ) => C.eskFn D w m n)
        m₁ m₂ n₁ n₂ ∈ Set.Icc (0 : ℝ) 1 := fun m₁ m₂ n₁ n₂ => C.eskFn_mem D w hgU hgV m₁ n₁
    have ht := htr C rfl D A hset w hw w hw (fun m _ n _ => C.eskFn D w m n) hG
    have e : C.evalFn w w (fun m _ n _ => C.eskFn D w m n) =
        fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0 := rfl
    rw [e] at ht
    have hnn : ∀ cS cO, 0 ≤ (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) cS cO :=
      fun cS cO => by
        try dsimp only
        split_ifs
        · exact C.Xa_nonneg D w cS cO
        · exact le_rfl
    have b1 := (C.E2_lap_bounds true _ hε0 hnn ht).1
    have hmem := C.E2_mem_Icc01 (U := C.US D true) (U' := C.UO D true)
      (Φ := fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) (fun cS cO => by
        try dsimp only
        split_ifs
        · exact Icc01_mul (hgU _) (hgV _)
        · exact ⟨le_rfl, zero_le_one⟩)
    exact esk_lap_alg_add (mul_nonneg (exp_pos _).le (C.νν_nonneg D w)) hε0 hε hmem.2 b1
      (by linarith only [h, hε0])

/-- **L4.4(1) step (numerics)** (PDF p. 37): the constants of the variance bound
`Var(Z̃_clean) ≤ 30e^{−27(ln ln N)²}μ_node²` and of Chebyshev's inequality close. In the assembly:
`Pr[Z̃ < μ/2] ≤ 900e^{−27(ln ln N)²} + 18(3 + L_N(1/3,1.50))/μ + 18L_N(1/3,−0.06)(ln N)^{10}`. -/
theorem node_concentration_numeric : EvParams fun P =>
    12 * exp (-27 * P.llN ^ 2) ≤ 1 / 6 ∧
    900 * exp (-27 * P.llN ^ 2) + 18 * ((3 + L13 P.N 1.50) * L13 P.N (-2.04) +
      L13 P.N (-0.06) * (log P.N) ^ 10) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.80) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 900 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 4 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 54 0 26 (ε := 2.04) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 0.54) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 10 26 (ε := 0.06) (by norm_num),
    eventually_L13_mono (a := -0.80) (b := -0.4) (by norm_num), eventually_log_ge 0]
    with N h0 h1 h2 h3 h4 h5 h6 h7 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨by linarith, ?_, h6⟩
  simp only [pow_zero, mul_one] at h3 h4
  have hm : L13 P.N 1.50 * L13 P.N (-2.04) = L13 P.N (-0.54) := by
    rw [L13_mul]; norm_num
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 :=
    pow_le_pow_left₀ h7 (by linarith) 10
  have hL : 0 ≤ L13 P.N (-0.06) := (exp_pos _).le
  have h5' : 18 * (L13 P.N (-0.06) * log (P.N : ℝ) ^ 10) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left hp hL]
  nlinarith

/-- **L4.4(1) step (numerics for the additive close/`E_sk` terms)**: the extra terms
`900 L_N(1/3,−1.12)` (close pairs: `100 L_N(1/3,−5) |A_clean|² ≤ 100 L_N(1/3,−1.12) μ²`, times the
Chebyshev factor `9`) still fit in `e^{−25(ln ln N)²}`, and the `E_sk` additive term
`30 L_N(1/3,−5)|A_clean| ≤ 30 L_N(1/3,−3.06) μ` still fits in `L_N(1/3,−0.4) μ`. -/
theorem node_concentration_add_numeric : EvParams fun P =>
    900 * exp (-27 * P.llN ^ 2) + 18 * ((3 + L13 P.N 1.50) * L13 P.N (-2.04) +
      L13 P.N (-0.06) * (log P.N) ^ 10) + 900 * L13 P.N (-1.12) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.80) + 30 * L13 P.N (-3.06) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_exp_loglog_le 900 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 5 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 54 0 26 (ε := 2.04) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 0.54) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 10 26 (ε := 0.06) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 900 0 26 (ε := 1.12) (by norm_num),
    eventually_const_mul_L13_le 30 (a := -3.06) (b := -0.80) (by norm_num),
    eventually_const_mul_L13_le 2 (a := -0.80) (b := -0.4) (by norm_num),
    eventually_log_ge 0]
    with N h1 h2 h3 h4 h5 h6 h7 h8 h9 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨?_, by linarith only [h7, h8]⟩
  simp only [pow_zero, mul_one] at h3 h4 h6
  have hm : L13 P.N 1.50 * L13 P.N (-2.04) = L13 P.N (-0.54) := by
    rw [L13_mul]; norm_num
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 :=
    pow_le_pow_left₀ h9 (by linarith) 10
  have hL : 0 ≤ L13 P.N (-0.06) := (exp_pos _).le
  have h5' : 18 * (L13 P.N (-0.06) * log (P.N : ℝ) ^ 10) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left hp hL]
  nlinarith

/-- `|A| ≤ μ_node L_N(1/3,1.94)` for `A ⊆ Λ ∩ B_q`, from `ν₁, ν₂ ≥ L_N(1/3,−0.97)`. -/
theorem PolyCtx.card_clean_le (C : PolyCtx) (D : NodeData) (A : Finset (ℤ × ℤ))
    (hν97 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      L13 C.P.N (-0.97) ≤ C.ν1 D w ∧ L13 C.P.N (-0.97) ≤ C.ν2 D w)
    (hsub : A ⊆ C.P.latBoxPrim D.q D.rq) : (A.card : ℝ) ≤ C.μnode D * L13 C.P.N 1.94 := by
  have h1 : (A.card : ℝ) * L13 C.P.N (-1.94) ≤ C.μnode D := by
    have h0 : ∑ _w ∈ A, L13 C.P.N (-1.94) ≤ ∑ w ∈ A, C.νν D w := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨h1, h2⟩ := hν97 w (hsub hw)
      have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [e]
      unfold PolyCtx.νν
      exact mul_le_mul h1 h2 (exp_pos _).le (C.ν1_nonneg D w)
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    refine h0.trans ?_
    unfold PolyCtx.μnode
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => C.νν_nonneg D w
  have h2 : L13 C.P.N (-1.94) * L13 C.P.N 1.94 = 1 := by
    rw [L13_mul]; unfold L13; norm_num
  calc (A.card : ℝ) = (A.card * L13 C.P.N (-1.94)) * L13 C.P.N 1.94 := by
        rw [mul_assoc, h2, mul_one]
    _ ≤ C.μnode D * L13 C.P.N 1.94 := mul_le_mul_of_nonneg_right h1 (exp_pos _).le

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
open Classical in
/-- **L4.4(1)** local second-moment concentration at algebraic nodes, under
`P_Lap(·|U_S ∩ L̃_N) ⊗ P_Lap(·|U_O ∩ L̃_N)` (`lap = true`) and under `P₀(·|U_S) ⊗ P₀(·|U_O)`
(`lap = false`), for every set `A_clean` with the properties of Lemma 3.6(4). -/
theorem lemma_4_4_1 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    ∀ D : NodeData, C.NodeHyp D →
      (C.sliceS D ∩ C.Bcore).Nonempty → (C.sliceO D ∩ C.Bcore).Nonempty →
      ∀ Aclean, P.CleanSet C.g₀ C.g₁ D.anc Aclean →
      L13 P.N 2.04 ≤ C.μnode D ∧
      ∀ lap : Bool,
        let US := if lap then C.sliceS D ∩ C.LNBt else C.sliceS D
        let UO := if lap then C.sliceO D ∩ C.LNBt else C.sliceO D
        (∀ w ∈ Aclean, C.E2 US UO (C.Xa D w) ≤
          (1 + exp (-26 * P.llN ^ 2)) * C.ν1 D w * C.ν2 D w) ∧
        C.E2 US UO (fun cS cO =>
            if ∑ w ∈ Aclean, C.Xa D w cS cO < C.μnode D / 2 then 1 else 0) ≤
          exp (-25 * P.llN ^ 2) ∧
        C.E2 US UO (fun cS cO =>
            ∑ w ∈ Aclean, if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
          L13 P.N (-0.4) * C.μnode D := by
  have H := ((Xa_le_one.and (L13_le_μnode_and_νν_comparable hC)).and
    ((E2_Xa_le hC).and (E2_Zclean_ge hC))).and
    (((exists_E2_Xa_mul_le_of_APAdmissible hC).and (E2_Xa_mul_le_of_classB hC)).and
      ((E2_Esk_Xa_le hC).and (node_concentration_numeric.and
        (node_concentration_add_numeric.and (latBoxPrim_card_ν_tn_bounds hC)))))
  refine H.mono fun P _ ⟨⟨⟨hXa, hmu⟩, hup, hlow⟩, ⟨hadm, hclose⟩, hesk, hnum, hnum2, hnu⟩ => ?_
  intro C hCP hHyp hg D hD hS hO A hA
  subst hCP
  have hset : C.NodeSetting D A := ⟨hHyp, hg, hD, hS, hO, hA⟩
  obtain ⟨hμ, hcmp⟩ := hmu C rfl D A hset
  refine ⟨hμ, fun lap => ?_⟩
  suffices key : (∀ w ∈ A, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) ≤
        (1 + exp (-26 * C.P.llN ^ 2)) * C.ν1 D w * C.ν2 D w) ∧
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO =>
          if ∑ w ∈ A, C.Xa D w cS cO < C.μnode D / 2 then 1 else 0) ≤
        exp (-25 * C.P.llN ^ 2) ∧
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO =>
          ∑ w ∈ A, if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 C.P.N (-0.4) * C.μnode D from key
  set U := C.US D lap
  set U' := C.UO D lap
  set x := exp (-27 * C.P.llN ^ 2) with hx
  obtain ⟨n1, -, -⟩ := hnum
  obtain ⟨m2, m3⟩ := hnum2
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hX0 := C.Xa_nonneg D
  have hX1 := hXa C rfl D A hset
  set e : ℤ × ℤ → ℝ := fun w => C.E2 U U' (C.Xa D w) with he_def
  have he0 : ∀ w, 0 ≤ e w := fun w => C.E2_nonneg fun _ _ _ _ => hX0 w _ _
  have hup' := hup C rfl D A hset lap
  have hμpos : 0 < C.μnode D := lt_of_lt_of_le (exp_pos _) hμ
  have he26 : exp (-26 * C.P.llN ^ 2) ≤ 1 :=
    exp_le_one_iff.2 (by nlinarith only [sq_nonneg C.P.llN])
  have hνsum := C.sum_νν_le hA
  -- `|A_clean| ≤ μ L_N(1/3,1.94)`
  have hAcard : (A.card : ℝ) ≤ C.μnode D * L13 C.P.N 1.94 :=
    C.card_clean_le D A (hnu C rfl D A hset).2.1 (C.A_subset_latBoxPrim hA)
  -- conclusion 1
  refine ⟨fun w hw => by have := hup' w hw; unfold PolyCtx.νν at this; linarith only [this], ?_, ?_⟩
  swap
  · -- conclusion 3 (`E_sk`)
    rw [C.E2_sum]
    have hL8 : 0 ≤ L13 C.P.N (-0.80) := (exp_pos _).le
    have h3 : L13 C.P.N 1.94 * L13 C.P.N (-5) = L13 C.P.N (-3.06) := by
      rw [L13_mul]; norm_num
    have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    calc _ ≤ ∑ w ∈ A, (L13 C.P.N (-0.80) * C.νν D w + 30 * L13 C.P.N (-5)) :=
          Finset.sum_le_sum fun w hw => hesk C rfl D A hset lap w hw
      _ = L13 C.P.N (-0.80) * ∑ w ∈ A, C.νν D w + A.card * (30 * L13 C.P.N (-5)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ L13 C.P.N (-0.80) * C.μnode D + (C.μnode D * L13 C.P.N 1.94) *
            (30 * L13 C.P.N (-5)) := by
          have k1 := mul_le_mul_of_nonneg_left hνsum hL8
          have k2 := mul_le_mul_of_nonneg_right hAcard (by positivity : 0 ≤ 30 * L13 C.P.N (-5))
          linarith only [k1, k2]
      _ = (L13 C.P.N (-0.80) + 30 * L13 C.P.N (-3.06)) * C.μnode D := by
          rw [← h3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m3 hμpos.le
  -- conclusion 2 (Chebyshev)
  set m := C.E2 U U' (C.Zclean D A) with hm_def
  have hm_eq : m = ∑ w ∈ A, e w := by
    rw [hm_def]; unfold PolyCtx.Zclean; exact C.E2_sum A U U' (fun w => C.Xa D w)
  have hlow' := hlow C rfl D A hset lap
  have hm_up : m ≤ 2 * C.μnode D := by
    rw [hm_eq]
    calc ∑ w ∈ A, e w ≤ ∑ w ∈ A, (1 + exp (-26 * C.P.llN ^ 2)) * C.νν D w :=
          Finset.sum_le_sum fun w hw => hup' w hw
      _ = (1 + exp (-26 * C.P.llN ^ 2)) * ∑ w ∈ A, C.νν D w := by rw [Finset.mul_sum]
      _ ≤ 2 * C.μnode D := by
          have h0 := Finset.sum_nonneg fun w (_ : w ∈ A) => C.νν_nonneg D w
          linarith only [mul_nonneg (sub_nonneg.2 he26) h0, h0, hνsum]
  have hm_lo : 5 / 6 * C.μnode D ≤ m := by
    nlinarith only [hlow', n1, hμpos, mul_nonneg (sub_nonneg.2 n1) hμpos.le]
  have hZ : C.Z0 U ≠ 0 ∧ C.Z0 U' ≠ 0 := by
    by_contra h
    rw [← not_or, not_not] at h
    have : m = 0 := C.E2_of_Z0_eq_zero h _
    linarith only [this, hm_lo, hμpos]
  set t := m - C.μnode D / 2 with ht_def
  have ht : C.μnode D / 3 ≤ t := by linarith only [hm_lo, ht_def]
  have htpos : 0 < t := by linarith only [ht, hμpos]
  have hev : (fun cS cO => if ∑ w ∈ A, C.Xa D w cS cO < C.μnode D / 2 then (1 : ℝ) else 0) =
      fun cS cO => if C.Zclean D A cS cO < m - t then 1 else 0 := by
    funext cS cO; unfold PolyCtx.Zclean; congr 2; ring
  rw [hev]
  refine (C.E2_cheb hZ.1 hZ.2 (C.Zclean D A) htpos).trans ?_
  rw [← hm_def]
  -- second moment as a double sum
  have hZ2 : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) =
      ∑ w₁ ∈ A, ∑ w₂ ∈ A, C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) := by
    have : (fun cS cO => C.Zclean D A cS cO ^ 2) =
        fun cS cO => ∑ w₁ ∈ A, ∑ w₂ ∈ A, C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := by
      funext cS cO; unfold PolyCtx.Zclean; rw [sq, Finset.sum_mul_sum]
    rw [this, C.E2_sum]
    exact Finset.sum_congr rfl fun w₁ _ =>
      C.E2_sum A U U' (fun w₂ cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO)
  -- the exceptional set `E_q` and the pair classes
  obtain ⟨Eq, hEqA, hEqc, hadm'⟩ := hadm C rfl D A hset
  set L8 := L13 C.P.N 0.08
  have hL8 : 0 ≤ L8 := (exp_pos _).le
  have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  set B : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    (1 + 25 * x) * e w₁ * e w₂ + PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) +
      PolyCtx.iv (w₁ ∈ Eq) (e w₂) + PolyCtx.iv (w₂ ∈ Eq) (e w₁) +
      PolyCtx.iv (w₁ ∈ C.P.classA D.anc A w₂) (e w₂) +
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂) +
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (100 * L13 C.P.N (-5)) with hB
  have hpair : ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ B w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have t0 : 0 ≤ (1 + 25 * x) * e w₁ * e w₂ := by have := he0 w₁; have := he0 w₂; positivity
    have t1 := PolyCtx.iv_nonneg (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (he0 w₁)
    have t2 := PolyCtx.iv_nonneg (w₁ ∈ Eq) (he0 w₂)
    have t3 := PolyCtx.iv_nonneg (w₂ ∈ Eq) (he0 w₁)
    have t4 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classA D.anc A w₂) (he0 w₂)
    have t5 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classB D.anc A w₂)
      (mul_nonneg (mul_nonneg hL8 (C.νν_nonneg D w₁)) (he0 w₂))
    have t6 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classB D.anc A w₂)
      (by positivity : 0 ≤ 100 * L13 C.P.N (-5))
    have hle1 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₁ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_right (hX0 w₁ cS cO) (hX1 w₂ hw₂ cS cO)
    have hle2 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₂ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_left (hX0 w₂ cS cO) (hX1 w₁ hw₁ cS cO)
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]; linarith only [hle1, t0, t2, t3, t4, t5, t6]
    by_cases h1 : w₁ ∈ Eq
    · rw [PolyCtx.iv_of h1]; linarith only [hle2, t0, t1, t3, t4, t5, t6]
    by_cases h2 : w₂ ∈ Eq
    · rw [PolyCtx.iv_of h2]; linarith only [hle1, t0, t1, t2, t4, t5, t6]
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases had : C.P.APAdmissible D.anc w₁ w₂
    · have := hadm' lap w₁ (Finset.mem_sdiff.2 ⟨hw₁, h1⟩) w₂ (Finset.mem_sdiff.2 ⟨hw₂, h2⟩) had
      linarith only [this, t1, t2, t3, t4, t5, t6]
    unfold Params.APAdmissible at had
    by_cases hdet : (C.P.Efun D.anc.q : ℝ) ^ 2 / Mpair C.P.N ≤
        (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs
    · have hf : ∃ f ∈ C.P.Sbad, f ∣ Params.mAP D.anc w₁ w₂ := by
        by_contra hf; push Not at hf; exact had ⟨hne, hdet, hf⟩
      have hmem : w₁ ∈ C.P.classA D.anc A w₂ := by
        unfold Params.classA
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hf⟩
      rw [PolyCtx.iv_of hmem]; linarith only [hle2, t0, t1, t2, t3, t5, t6]
    · have hmem : w₁ ∈ C.P.classB D.anc A w₂ := by
        unfold Params.classB
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, not_le.1 hdet⟩
      rw [PolyCtx.iv_of hmem, PolyCtx.iv_of hmem]
      have := hclose C rfl D A hset lap w₂ hw₂ w₁ hmem
      linarith only [this, t0, t1, t2, t3, t4]
  -- counting facts
  set A0 := C.P.latBoxPrim D.anc.q D.anc.rq
  set K10 := (log (C.P.N : ℝ)) ^ 10
  have hAA0 : A ⊆ A0 := C.A_subset_latBoxPrim hA
  have hA0pos : (0 : ℝ) < A0.card := by
    have : A0.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : C.μnode D = 0 := by unfold PolyCtx.μnode; rw [show D.q = D.anc.q from rfl,
        show D.rq = D.anc.rq from rfl]; simp only [A0] at h; rw [h, Finset.sum_empty]
      linarith only [this, hμpos]
    exact_mod_cast this.card_pos
  have hνmax : ∀ w ∈ A, C.νν D w ≤ K10 * C.μnode D / A0.card := by
    intro w hw
    rw [le_div_iff₀ hA0pos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ A0) => hcmp w (hAA0 hw) w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    have : C.μnode D = ∑ w' ∈ A0, C.νν D w' := rfl
    rw [this]; linarith only [h]
  have hcardA : (A.card : ℝ) ≤ A0.card := by exact_mod_cast Finset.card_le_card hAA0
  have hEq1 : ((A ∩ Eq).card : ℝ) ≤ 1 := by
    have := Finset.card_le_card (Finset.inter_subset_right : A ∩ Eq ⊆ Eq)
    exact_mod_cast this.trans hEqc
  have hclean := hA.2.2.2.2
  have hcA : ∀ w₂ ∈ A, ((A ∩ C.P.classA D.anc A w₂).card : ℝ) ≤ L13 C.P.N 1.50 := by
    intro w₂ hw₂
    refine le_trans ?_ (hclean w₂ hw₂).1
    have : A ∩ C.P.classA D.anc A w₂ ⊆ (A.erase w₂).filter
        fun w₁ => ∃ f ∈ C.P.Sbad, f ∣ Params.mAP D.anc w₁ w₂ := by
      intro w hw
      have := (Finset.mem_inter.1 hw).2
      unfold Params.classA at this
      exact Finset.mem_filter.2 (Finset.mem_filter.1 this)
    exact_mod_cast Finset.card_le_card this
  have hcB : ∀ w₂ ∈ A, ((A ∩ C.P.classB D.anc A w₂).card : ℝ) ≤ L13 C.P.N (-0.14) * A.card := by
    intro w₂ hw₂
    refine le_trans ?_ (hclean w₂ hw₂).2
    have : A ∩ C.P.classB D.anc A w₂ ⊆ (A.erase w₂).filter
        fun w₁ => ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) <
          (C.P.Efun D.anc.q : ℝ) ^ 2 / Mpair C.P.N := by
      intro w hw
      have := (Finset.mem_inter.1 hw).2
      unfold Params.classB at this
      exact Finset.mem_filter.2 (Finset.mem_filter.1 this)
    exact_mod_cast Finset.card_le_card this
  -- the six sums
  have hm0 : 0 ≤ m := by linarith only [hm_lo, hμpos]
  have s0 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, (1 + 25 * x) * e w₁ * e w₂ = (1 + 25 * x) * m ^ 2 := by
    rw [hm_eq, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ => by ring
  have s1 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]
    have : ((A ∩ {w₁}).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right : A ∩ {w₁} ⊆ {w₁})
      rw [Finset.card_singleton] at this; exact_mod_cast this
    nlinarith only [mul_nonneg (sub_nonneg.2 this) (he0 w₁)]
  have s2 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ Eq) (e w₂) ≤ m := by
    rw [Finset.sum_comm, hm_eq]
    refine Finset.sum_le_sum fun w₂ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith only [mul_nonneg (sub_nonneg.2 hEq1) (he0 w₂)]
  have s3 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₂ ∈ Eq) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith only [mul_nonneg (sub_nonneg.2 hEq1) (he0 w₁)]
  have s4 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classA D.anc A w₂) (e w₂) ≤
      L13 C.P.N 1.50 * m := by
    rw [Finset.sum_comm, hm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w₂ hw₂ => ?_
    rw [PolyCtx.sum_iv_mem]
    exact mul_le_mul_of_nonneg_right (hcA w₂ hw₂) (he0 w₂)
  have s5 : ∑ w₁ ∈ A, ∑ w₂ ∈ A,
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂) ≤
      L13 C.P.N (-0.06) * K10 * C.μnode D * m := by
    rw [Finset.sum_comm, hm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w₂ hw₂ => ?_
    have hK : 0 ≤ K10 * C.μnode D / A0.card := by
      have h1 := C.νν_nonneg D w₂; have h2 := hνmax w₂ hw₂; linarith only [h1, h2]
    calc ∑ w₁ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂)
        ≤ ∑ w₁ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂)
            (L8 * (K10 * C.μnode D / A0.card) * e w₂) := by
          refine Finset.sum_le_sum fun w₁ hw₁ => ?_
          by_cases h : w₁ ∈ C.P.classB D.anc A w₂
          · rw [PolyCtx.iv_of h, PolyCtx.iv_of h]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hνmax w₁ hw₁) hL8)
              (he0 w₂)
          · unfold PolyCtx.iv; simp [h]
      _ = (A ∩ C.P.classB D.anc A w₂).card * (L8 * (K10 * C.μnode D / A0.card) * e w₂) :=
          PolyCtx.sum_iv_mem _ _ _
      _ ≤ (L13 C.P.N (-0.14) * A.card) * (L8 * (K10 * C.μnode D / A0.card) * e w₂) :=
          mul_le_mul_of_nonneg_right (hcB w₂ hw₂)
            (mul_nonneg (mul_nonneg hL8 hK) (he0 w₂))
      _ ≤ (L13 C.P.N (-0.14) * A0.card) * (L8 * (K10 * C.μnode D / A0.card) * e w₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hL8 hK) (he0 w₂))
          exact mul_le_mul_of_nonneg_left hcardA (exp_pos _).le
      _ = L13 C.P.N (-0.06) * K10 * C.μnode D * e w₂ := by
          have h06 : L13 C.P.N (-0.06) = L13 C.P.N (-0.14) * L8 := by
            rw [L13_mul]; congr 1; norm_num
          rw [h06]; exact PolyCtx.cancel_aux hA0pos.ne'
  have s6 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂)
      (100 * L13 C.P.N (-5)) ≤ 100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
    rw [Finset.sum_comm]
    have hε0 : 0 ≤ 100 * L13 C.P.N (-5) := mul_nonneg (by norm_num) hε5
    calc _ ≤ ∑ _w₂ ∈ A, (A.card : ℝ) * (100 * L13 C.P.N (-5)) := by
          refine Finset.sum_le_sum fun w₂ _ => ?_
          rw [PolyCtx.sum_iv_mem]
          have : ((A ∩ C.P.classB D.anc A w₂).card : ℝ) ≤ A.card := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          exact mul_le_mul_of_nonneg_right this hε0
      _ = (A.card : ℝ) ^ 2 * (100 * L13 C.P.N (-5)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C.μnode D * L13 C.P.N 1.94) ^ 2 * (100 * L13 C.P.N (-5)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAcard 2) hε0
      _ = 100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
          have h3 : L13 C.P.N 1.94 * L13 C.P.N 1.94 * L13 C.P.N (-5) = L13 C.P.N (-1.12) := by
            rw [L13_mul, L13_mul]; norm_num
          rw [← h3]; ring
  -- variance bound
  have hsumB : ∑ w₁ ∈ A, ∑ w₂ ∈ A, B w₁ w₂ ≤ (1 + 25 * x) * m ^ 2 + 3 * m +
      L13 C.P.N 1.50 * m + L13 C.P.N (-0.06) * K10 * C.μnode D * m +
      100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
    simp only [hB, Finset.sum_add_distrib]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have hE2 : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) ≤ ∑ w₁ ∈ A, ∑ w₂ ∈ A, B w₁ w₂ := by
    rw [hZ2]
    exact Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpair w₁ hw₁ w₂ hw₂
  set L15 := L13 C.P.N 1.50
  set L06 := L13 C.P.N (-0.06)
  have hL15 : 0 ≤ L15 := (exp_pos _).le
  have hL06 : 0 ≤ L06 := (exp_pos _).le
  have hK10 : 0 ≤ K10 := by
    have : (0 : ℝ) ≤ log (C.P.N : ℝ) := log_natCast_nonneg _
    positivity
  set μ := C.μnode D
  set V := 100 * x * μ ^ 2 + 2 * (3 + L15) * μ + 2 * (L06 * K10) * μ ^ 2 +
    100 * L13 C.P.N (-1.12) * μ ^ 2 with hV
  have hvar : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) - m ^ 2 ≤ V := by
    have h1 : 25 * x * m ^ 2 ≤ 100 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 25 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ 3 + L15)
    have h3 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ L06 * K10 * μ)
    have e3 : L06 * K10 * μ * (2 * μ) = 2 * (L06 * K10) * μ ^ 2 := by ring
    have e2 : (3 + L15) * (2 * μ) = 2 * (3 + L15) * μ := by ring
    rw [e3] at h3; rw [e2] at h2
    have e1 : (1 + 25 * x) * m ^ 2 + 3 * m + L15 * m + L06 * K10 * μ * m +
        100 * L13 C.P.N (-1.12) * μ ^ 2 - m ^ 2 =
        25 * x * m ^ 2 + (3 + L15) * m + L06 * K10 * μ * m + 100 * L13 C.P.N (-1.12) * μ ^ 2 := by
      ring
    linarith only [hE2, hsumB, e1, h1, h2, h3, hV]
  have hL112 : 0 ≤ L13 C.P.N (-1.12) := (exp_pos _).le
  have hV0 : 0 ≤ V := by positivity
  have hμ3 : 0 < μ / 3 := div_pos hμpos (by norm_num)
  have ht2 : (μ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hμ3.le ht 2
  calc _ ≤ V / t ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg t)
    _ ≤ V / (μ / 3) ^ 2 := div_le_div_of_nonneg_left hV0 (pow_pos hμ3 2) ht2
    _ = 900 * x + 18 * ((3 + L15) / μ) + 18 * (L06 * K10) + 900 * L13 C.P.N (-1.12) := by
        rw [hV]; field_simp; ring
    _ ≤ 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04)) + 18 * (L06 * K10) +
        900 * L13 C.P.N (-1.12) := by
        have : (3 + L15) / μ ≤ (3 + L15) * L13 C.P.N (-2.04) := by
          rw [div_le_iff₀ hμpos]
          have h1 : L13 C.P.N (-2.04) * L13 C.P.N 2.04 = 1 := by
            rw [L13_mul]; unfold L13; norm_num
          have : 1 ≤ L13 C.P.N (-2.04) * μ := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left hμ (exp_pos _).le
          have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 + L15)
          nlinarith only [h3]
        linarith only [this]
    _ = 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04) + L06 * K10) +
        900 * L13 C.P.N (-1.12) := by ring
    _ ≤ _ := m2

end IntegerFactorization
