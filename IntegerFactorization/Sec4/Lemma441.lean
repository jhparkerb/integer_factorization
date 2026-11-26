import IntegerFactorization.Sec4.Concentration
import IntegerFactorization.Sec3.Lemma364

/-!
# Lemma 4.4(1) — local second-moment concentration at algebraic nodes
(`paper.txt:2855–2933, 2946–3079, 3125–3128`), item L4.4(1)

Depth 1 (D9): `lemma_4_4_1` is proved from sorried skeleton steps `lemma_4_4_1_step_*`, one per
claim of the paper's proof. The assembly does the parts the paper leaves implicit: the
classification of pairs of `A_clean²`, the variance bound and Chebyshev's inequality, and the
summation of the `E_sk` bound.

Each moment step is stated under both laws (`lap = true`: `P_Lap(·|U ∩ L̃_N)`; `lap = false`:
`P₀(·|U)`). The paper proves them under `P₀` and transfers them to `P_Lap` in its last paragraph
(`paper.txt:3125–3128`, Lemma 4.2(3)(c)), "preserving every stated inequality"; at depth 2 each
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

/-! ### Skeleton steps of Lemma 4.4(1) (Pass 1, D9) -/

/-- **L4.4(1) step (`X_a ∈ [0,1]`)** (`paper.txt:2877`, statement): `X_a ≤ 1`, from Lemma 3.5(1)
(`w̃ ≤ 1` for admissible tuned parameters; the sentinel `(10, 0)` gives `w̃ = 0`). -/
theorem lemma_4_4_1_step_Xa : EvParams fun P => ∀ C : PolyCtx, C.P = P →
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


/-- **L4.4(1) step (`μ_node`)** (`paper.txt:2936–2939`): "`d ln(4/3) < Υ(N)` across `B_q`, so
Lemma 3.5(3) shows `ν₁(a)ν₂(a) ≥ L_N(1/3,−1.94)` and all values of `ν₁(a)ν₂(a)` agree within
`(ln N)^{10}`; Lemma 3.6(2) then gives `μ_node(q) ≥ L_N(1/3,2.04)`." -/
theorem lemma_4_4_1_step_mu (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A →
      L13 P.N 2.04 ≤ C.μnode D ∧
      ∀ w ∈ P.latBoxPrim D.q D.rq, ∀ w' ∈ P.latBoxPrim D.q D.rq,
        C.νν D w ≤ (log P.N) ^ 10 * C.νν D w' := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_comparability hC.pnt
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
      b1' n1' b1 n1 (hdiff1 w hw w' hw')
    have c2 := hc k (X2 w') (X2 w) 0.96 0.96 hk2 hkJ le_rfl le_rfl
      (Params.alg_case hP hL hj hqb (hpt w' hw')).2 (Params.alg_case hP hL hj hqb (hpt w hw)).2
      b2' n2' b2 n2 (hdiff w hw w' hw')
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


/-- **L4.4(1) step (first moment, upper)** (`paper.txt:2942–3005`): shift parametrization by
`P_anc`, Proposition 2.4, Lemma 3.5(4)(a),(3) and Lemma 4.2(3)(a),(4) give
`E_{U_S}[U_a] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a)` and the same for `V_a` on `U_O`; the product law
and the transfer give `E[X_a] ≤ (1 + e^{−26(ln ln N)²})ν₁(a)ν₂(a)`. -/
theorem lemma_4_4_1_step_first_upper (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.νν D w := by
  sorry

/-- **L4.4(1) step (first moment, lower)** (`paper.txt:3007–3031`): control of
`P₀(q² ∣ f(a₁) | U_S)` and `P₀(q ∣ f(a₁) | U_O)` by the shift `3q^{1−s}P_anc w₀ Y^{d−r}` gives
`E[X_{a₁}] = (1 + O(e^{−27(ln ln N)²}))ν₁ν₂` outside `E_q`; with `|A⁰ \ A_clean| ≤ e^{−34(ln ln N)²}|A⁰|`
and `(ln N)^{10}` comparability, `E[Z̃_clean] ≥ (1 − 12e^{−27(ln ln N)²})μ_node(q)`. -/
theorem lemma_4_4_1_step_first_lower (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap,
      (1 - 12 * exp (-27 * P.llN ^ 2)) * C.μnode D ≤
        C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) := by
  sorry

/-- **L4.4(1) step (AP-admissible pairs)** (`paper.txt:3007–3035`): there is `E_q ⊆ A_clean`,
`|E_q| ≤ 1` (the `a₁` with `q² ∣ Δ_{t₀}(a₁)`), such that every AP-admissible pair
`(a₁, a₂) ∈ (A_clean \ E_q)²` obeys `E[X_{a₁}X_{a₂}] ≤ (1 + 25e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`
(upper moment bound `E[U_{a₁}U_{a₂}] ≤ (1+4e^{−27(ln ln N)²})ν₁(a₁)E[U_{a₂}] + 2L_N(1/3,−5)` plus the
matching lower bounds). -/
theorem lemma_4_4_1_step_adm (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ lap,
      ∀ w₁ ∈ A \ Eq, ∀ w₂ ∈ A \ Eq, P.APAdmissible D.anc w₁ w₂ →
        C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
          (1 + 25 * exp (-27 * P.llN ^ 2)) * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₁) *
            C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) := by
  sorry

/-- **L4.4(1) step (close pairs, class (iii))** (`paper.txt:3046–3058`): for
`0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`, Lemma 3.5(4)(b) with `u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3`
gives `E[X_{a₁}X_{a₂}] ≤ L_N(1/3,0.08) ν₁(a₁)ν₂(a₁) E[X_{a₂}]`. -/
theorem lemma_4_4_1_step_close (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂,
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        L13 P.N 0.08 * C.νν D w₁ * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) := by
  sorry

open Classical in
/-- **L4.4(1) step (`E_sk`)** (`paper.txt:3062–3070`): `a₁ ≥ (3/4)E_q > √y(j)`,
`Y_forb(a₁)Y_cross ≤ N^{J²+2J}`, and Lemma 3.6(3) along the shift of an AP-admissible partner
bound `E[X_{a₁} 1_{E_sk(a₁)}] ≤ L_N(1/3,−0.80) ν₁(a₁)ν₂(a₁)`. -/
theorem lemma_4_4_1_step_esk (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap)
          (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.80) * C.νν D w := by
  sorry

/-- **L4.4(1) step (numerics)** (`paper.txt:3031–3061`): the constants of the variance bound
`Var(Z̃_clean) ≤ 30e^{−27(ln ln N)²}μ_node²` and of Chebyshev's inequality close. In the assembly:
`Pr[Z̃ < μ/2] ≤ 900e^{−27(ln ln N)²} + 18(3 + L_N(1/3,1.50))/μ + 18L_N(1/3,−0.06)(ln N)^{10}`. -/
theorem lemma_4_4_1_step_numeric : EvParams fun P =>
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

theorem nu_nonneg (X : ℝ) (y u : ℕ) : 0 ≤ nu X y u := by
  unfold nu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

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

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
set_option maxHeartbeats 400000 in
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
  have H := ((lemma_4_4_1_step_Xa.and (lemma_4_4_1_step_mu hC)).and
    ((lemma_4_4_1_step_first_upper hC).and (lemma_4_4_1_step_first_lower hC))).and
    (((lemma_4_4_1_step_adm hC).and (lemma_4_4_1_step_close hC)).and
      ((lemma_4_4_1_step_esk hC).and lemma_4_4_1_step_numeric))
  refine H.mono fun P _ ⟨⟨⟨hXa, hmu⟩, hup, hlow⟩, ⟨hadm, hclose⟩, hesk, hnum⟩ => ?_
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
  obtain ⟨n1, n2, n3⟩ := hnum
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hX0 := C.Xa_nonneg D
  have hX1 := hXa C rfl D A hset
  set e : ℤ × ℤ → ℝ := fun w => C.E2 U U' (C.Xa D w) with he_def
  have he0 : ∀ w, 0 ≤ e w := fun w => C.E2_nonneg fun _ _ _ _ => hX0 w _ _
  have hup' := hup C rfl D A hset lap
  have hμpos : 0 < C.μnode D := lt_of_lt_of_le (exp_pos _) hμ
  have he26 : exp (-26 * C.P.llN ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg C.P.llN])
  have hνsum := C.sum_νν_le hA
  -- conclusion 1
  refine ⟨fun w hw => by have := hup' w hw; unfold PolyCtx.νν at this; linarith, ?_, ?_⟩
  swap
  · -- conclusion 3 (`E_sk`)
    rw [C.E2_sum]
    have hL8 : 0 ≤ L13 C.P.N (-0.80) := (exp_pos _).le
    calc _ ≤ ∑ w ∈ A, L13 C.P.N (-0.80) * C.νν D w :=
          Finset.sum_le_sum fun w hw => hesk C rfl D A hset lap w hw
      _ = L13 C.P.N (-0.80) * ∑ w ∈ A, C.νν D w := by rw [Finset.mul_sum]
      _ ≤ L13 C.P.N (-0.80) * C.μnode D := mul_le_mul_of_nonneg_left hνsum hL8
      _ ≤ _ := mul_le_mul_of_nonneg_right n3 hμpos.le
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
          have := Finset.sum_nonneg fun w (_ : w ∈ A) => C.νν_nonneg D w
          nlinarith
  have hm_lo : 5 / 6 * C.μnode D ≤ m := by nlinarith
  have hZ : C.Z0 U ≠ 0 ∧ C.Z0 U' ≠ 0 := by
    by_contra h
    rw [← not_or, not_not] at h
    have : m = 0 := C.E2_of_Z0_eq_zero h _
    linarith
  set t := m - C.μnode D / 2 with ht_def
  have ht : C.μnode D / 3 ≤ t := by linarith
  have htpos : 0 < t := by linarith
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
  set B : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    (1 + 25 * x) * e w₁ * e w₂ + PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) +
      PolyCtx.iv (w₁ ∈ Eq) (e w₂) + PolyCtx.iv (w₂ ∈ Eq) (e w₁) +
      PolyCtx.iv (w₁ ∈ C.P.classA D.anc A w₂) (e w₂) +
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂) with hB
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
    have hle1 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₁ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_right (hX0 w₁ cS cO) (hX1 w₂ hw₂ cS cO)
    have hle2 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₂ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_left (hX0 w₂ cS cO) (hX1 w₁ hw₁ cS cO)
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]; linarith
    by_cases h1 : w₁ ∈ Eq
    · rw [PolyCtx.iv_of h1]; linarith
    by_cases h2 : w₂ ∈ Eq
    · rw [PolyCtx.iv_of h2]; linarith
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases had : C.P.APAdmissible D.anc w₁ w₂
    · have := hadm' lap w₁ (Finset.mem_sdiff.2 ⟨hw₁, h1⟩) w₂ (Finset.mem_sdiff.2 ⟨hw₂, h2⟩) had
      linarith
    unfold Params.APAdmissible at had
    by_cases hdet : (C.P.Efun D.anc.q : ℝ) ^ 2 / Mpair C.P.N ≤
        (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs
    · have hf : ∃ f ∈ C.P.Sbad, f ∣ Params.mAP D.anc w₁ w₂ := by
        by_contra hf; push Not at hf; exact had ⟨hne, hdet, hf⟩
      have hmem : w₁ ∈ C.P.classA D.anc A w₂ := by
        unfold Params.classA
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hf⟩
      rw [PolyCtx.iv_of hmem]; linarith
    · have hmem : w₁ ∈ C.P.classB D.anc A w₂ := by
        unfold Params.classB
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, not_le.1 hdet⟩
      rw [PolyCtx.iv_of hmem]
      have := hclose C rfl D A hset lap w₂ hw₂ w₁ hmem
      linarith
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
      linarith
    exact_mod_cast this.card_pos
  have hνmax : ∀ w ∈ A, C.νν D w ≤ K10 * C.μnode D / A0.card := by
    intro w hw
    rw [le_div_iff₀ hA0pos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ A0) => hcmp w (hAA0 hw) w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    have : C.μnode D = ∑ w' ∈ A0, C.νν D w' := rfl
    rw [this]; linarith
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
  have hm0 : 0 ≤ m := by linarith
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
    nlinarith [he0 w₁]
  have s2 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ Eq) (e w₂) ≤ m := by
    rw [Finset.sum_comm, hm_eq]
    refine Finset.sum_le_sum fun w₂ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith [he0 w₂]
  have s3 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₂ ∈ Eq) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith [he0 w₁]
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
      have := C.νν_nonneg D w₂; have := hνmax w₂ hw₂; linarith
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
  -- variance bound
  have hsumB : ∑ w₁ ∈ A, ∑ w₂ ∈ A, B w₁ w₂ ≤ (1 + 25 * x) * m ^ 2 + 3 * m +
      L13 C.P.N 1.50 * m + L13 C.P.N (-0.06) * K10 * C.μnode D * m := by
    simp only [hB, Finset.sum_add_distrib]
    linarith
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
  set V := 100 * x * μ ^ 2 + 2 * (3 + L15) * μ + 2 * (L06 * K10) * μ ^ 2 with hV
  have hvar : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) - m ^ 2 ≤ V := by
    have h1 : 25 * x * m ^ 2 ≤ 100 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 25 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith
    have h2 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ 3 + L15)
    have h3 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ L06 * K10 * μ)
    have e3 : L06 * K10 * μ * (2 * μ) = 2 * (L06 * K10) * μ ^ 2 := by ring
    have e2 : (3 + L15) * (2 * μ) = 2 * (3 + L15) * μ := by ring
    rw [e3] at h3; rw [e2] at h2
    have e1 : (1 + 25 * x) * m ^ 2 + 3 * m + L15 * m + L06 * K10 * μ * m - m ^ 2 =
        25 * x * m ^ 2 + (3 + L15) * m + L06 * K10 * μ * m := by ring
    linarith
  have hV0 : 0 ≤ V := by positivity
  have hμ3 : 0 < μ / 3 := div_pos hμpos (by norm_num)
  have ht2 : (μ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hμ3.le ht 2
  calc _ ≤ V / t ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg t)
    _ ≤ V / (μ / 3) ^ 2 := div_le_div_of_nonneg_left hV0 (pow_pos hμ3 2) ht2
    _ = 900 * x + 18 * ((3 + L15) / μ) + 18 * (L06 * K10) := by
        rw [hV]; field_simp; ring
    _ ≤ 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04)) + 18 * (L06 * K10) := by
        have : (3 + L15) / μ ≤ (3 + L15) * L13 C.P.N (-2.04) := by
          rw [div_le_iff₀ hμpos]
          have h1 : L13 C.P.N (-2.04) * L13 C.P.N 2.04 = 1 := by
            rw [L13_mul]; unfold L13; norm_num
          have : 1 ≤ L13 C.P.N (-2.04) * μ := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left hμ (exp_pos _).le
          nlinarith
        linarith
    _ = 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04) + L06 * K10) := by ring
    _ ≤ _ := n2

end IntegerFactorization
