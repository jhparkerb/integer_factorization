module

public import IntegerFactorization.Sec4.Lemma441
public import IntegerFactorization.Sec3.Lemma354a
public import IntegerFactorization.Sec6.ShiftCore
public import IntegerFactorization.Sec4.BoxWindow

@[expose] public section

/-!
# Lemma 4.4(2), part 1: skeleton steps and Depth-2 statements.
-/

namespace IntegerFactorization

open Real

/-! ### Algebra of the one-sided expectation `E0` -/

namespace PolyCtx

variable (C : PolyCtx)

/-- Chebyshev's inequality under `E0`. -/
theorem E0_cheb {U : Finset C.Vec} (hU : C.Z0 U ≠ 0) (Z : C.Vec → ℝ) {t : ℝ} (ht : 0 < t) :
    C.E0 U (fun c => if Z c < C.E0 U Z - t then 1 else 0) ≤
      (C.E0 U (fun c => Z c ^ 2) - C.E0 U Z ^ 2) / t ^ 2 := by
  set m := C.E0 U Z
  have hpt : ∀ c ∈ U, (if Z c < m - t then (1 : ℝ) else 0) ≤
      (1 / t ^ 2) * (Z c ^ 2 + ((-2 * m) * Z c + m ^ 2 * 1)) := by
    intro c _
    have hsq : (1 / t ^ 2) * (Z c ^ 2 + ((-2 * m) * Z c + m ^ 2 * 1)) = ((Z c - m) / t) ^ 2 := by
      field_simp; ring
    rw [hsq]
    split_ifs with h
    · rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · positivity
  refine (C.E0_mono hpt).trans (le_of_eq ?_)
  rw [C.E0_const_mul, C.E0_add, C.E0_add, C.E0_const_mul, C.E0_const_mul, C.E0_one hU]
  ring

/-! ### Objects of the proof -/

/-- The conditioning set: `L̃_N ∩ B̃` under `P_Lap` (`lap = true`), `B̃` under `P₀`. -/
noncomputable def U0 (lap : Bool) : Finset C.Vec := if lap then C.LNBt else C.Bt

/-- `Z^{(0)} = ∑_{a ∈ R_{q₀}} X_a^{(0)}`. -/
noncomputable def Zroot (q₀ : ℕ) (c : C.Vec) : ℝ := ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.X0a w c

/-- Standing hypotheses of Lemma 4.4(2). -/
def RootSetting (q₀ : ℕ) : Prop :=
  C.Hyp ∧ (C.g₀, C.g₁) ∈ C.P.Gbox ∧ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁

end PolyCtx

/-- Adjacent slope bins `|α − β| ≤ 1`. -/
def AdjBins (α β : ℕ) : Prop := α ≤ β + 1 ∧ β ≤ α + 1

instance (α β : ℕ) : Decidable (AdjBins α β) := by unfold AdjBins; infer_instance

/-- The partners `a₁ ≠ a₂` of `a₂` in `R_{q₀}` in an adjacent slope bin. -/
noncomputable def Params.adjPartners (P : Params) (g₀ g₁ q₀ : ℕ) (w₂ : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  ((P.Rq0 g₀ g₁ q₀).erase w₂).filter fun w₁ => AdjBins (P.slopeBin w₁) (P.slopeBin w₂)

/-- Points of `R_{q₀}` lie in `B_{q₀}`, and `q₀` is in the top range. -/
theorem Params.Rq0_facts {P : Params} {g₀ g₁ q₀ : ℕ} (hq : q₀ ∈ P.goodRootPrimes g₀ g₁)
    {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q₀) :
    w ∈ P.Bq q₀ ∧ Int.gcd w.1 w.2 = 1 ∧ P.Q0 < 2 * q₀ ∧ q₀ ≤ P.Q0 := by
  classical
  have h1 := (Finset.mem_filter.1 hw).1
  have h2 := Finset.mem_filter.1 h1
  have h3 := (Finset.mem_filter.1 h2.1).1
  have hq1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).1
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.1 hq1
  exact ⟨h3, h2.2, by omega, hhi⟩

/-- Logarithmic range of `X* = M a^d` at the root. -/
theorem Params.root_X_range {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q₀ : ℕ}
    (hq1 : P.Q0 < 2 * q₀) (hq2 : q₀ ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q₀) :
    0 < ((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) ∧
    40 * log (P.B : ℝ) ≤ log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) ∧
    log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) ≤ log (P.N : ℝ) := by
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  obtain ⟨ha0, -, hla1, hla2⟩ := Params.a_log hP hL hBq hq2 hw
  obtain ⟨hLM1, hLM2, hM1⟩ := Params.M_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, hq1', hq2'⟩ := Params.Q0_facts hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hU := hL.U
  have hl := hL.lam
  have hq0 : (0 : ℝ) < q₀ := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq : log (q₀ : ℝ) ≤ log P.Q0 := log_le_log hq0 (by exact_mod_cast hq2)
  have hlqB : log (P.B : ℝ) ≤ log q₀ := log_le_log hB0 (by exact_mod_cast hBq.le)
  have hpos : (0 : ℝ) < (P.M : ℝ) * (w.1 : ℝ) ^ P.d := by positivity
  have hlog : log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) = log P.M + P.d * log (w.1 : ℝ) := by
    push_cast
    rw [log_mul (by linarith) (by positivity), log_pow]
  refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
  · rw [hlog]
    have hla : 9 * Lambda13 (P.N : ℝ) - 17 ≤ log (w.1 : ℝ) := by linarith
    have hd : (10 ^ 6 : ℝ) / 2 - 2 ≤ P.d := by linarith
    have hlM : 0 ≤ log (P.M : ℝ) := log_nonneg hM1
    nlinarith
  · rw [hlog, e1, e2]
    have hla : log (w.1 : ℝ) ≤ (1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) +
        2 * Lambda13 P.N + 2 := by rw [← e2]; linarith
    have hdla : (P.d : ℝ) * log (w.1 : ℝ) ≤ (Ups (P.N : ℝ) / 2 + 2) *
        ((1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) + 2 * Lambda13 P.N + 2) := by
      have hlw : 0 ≤ log (w.1 : ℝ) := by linarith
      exact mul_le_mul hd2 hla hlw (by linarith)
    nlinarith

/-! ### Skeleton steps of Lemma 4.4(2) -/

/-- **L4.4(2) step (`X_a^{(0)} ≤ 1`)**: Lemma 3.5(1). -/
theorem X0a_le_one_of_mem_Rq0 : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ c, C.X0a w c ≤ 1 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP q₀ hR w hw c
  subst hPN; subst hCP
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hR.2.2 hw
  have hT := Params.root_case hP hL hq1 hq2 hB
  obtain ⟨hu, -, -, -, hyB, -⟩ := hT
  set y := (C.tuned0 w).2 with hy
  set u := (C.tuned0 w).1 with hu'
  have hu10 : 10 ≤ u := by
    have : (10 : ℝ) ≤ u := le_trans (le_max_left _ _) hu
    exact_mod_cast this
  have hy100 : 2 ^ 100 ≤ y := by
    obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
    have hl := hL.lam
    have h1 : (2 : ℝ) ^ 100 ≤ (C.P.B : ℝ) ^ (0.99 : ℝ) := by
      rw [rpow_def_of_pos hB0]
      have h2 : (2 : ℝ) ^ 100 ≤ exp 100 := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
      exact h2.trans (exp_le_exp.2 (by clear h2; linarith))
    have h3 : (2 : ℝ) ^ 100 ≤ (y : ℝ) := h1.trans hyB
    have h4 : (((2 : ℕ) ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ 100 := by push_cast; ring
    rw [← h4] at h3
    exact Nat.cast_le.1 h3
  unfold PolyCtx.X0a
  set n := C.f c w.1 w.2
  have hq : wt y u n ≤ 1 := by
    rcases le_or_gt (wt y u n) 0 with h0 | h0
    · linarith
    have hn : 0 < n := by
      by_contra h; unfold wt at h0; rw [ite_eq_right h] at h0; exact lt_irrefl _ h0
    have e : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn.le).symm
    rw [e] at h0 ⊢
    exact (lemma_3_5_1 y u n.toNat hy100 hu10 h0).2.2.2.1
  exact_mod_cast hq


/-- **L4.4(2) step (`μ_root`)** (PDF p. 37): "`|R_{q₀}| ≥ L_N(1/3,3.80)` and
`ν₂(a) ≥ L_N(1/3,−0.47)` (Lemmas 2.8(4) and 3.5(3)) give `μ_root(q₀) ≥ L_N(1/3,3.30) >
L_N(1/3,2.80)`,
with `(ln N)^5` comparability across `B_{q₀}`." The Lean proof uses the weaker
`ν₂(a) ≥ L_N(1/3,−0.97)` (`hν`, from `nu_bounds_ZP_pow_and_lower`), which still gives
`μ_root(q₀) ≥ L_N(1/3,3.80 − 0.97) ≥ L_N(1/3,2.80)`, the stated bound. -/
theorem L13_le_μroot_and_ν0_comparable (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ q₀, C.RootSetting q₀ →
      L13 P.N 2.80 ≤ C.μroot q₀ ∧
      ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w' ∈ P.Rq0 C.g₀ C.g₁ q₀, C.ν0 w ≤ (log P.N) ^ 5 * C.ν0 w' := by
  classical
  obtain ⟨N₁, h1⟩ := nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh
  obtain ⟨N₂, h2⟩ := nu_tuned_le_log_pow_mul hC.pnt hC.brunTitchmarsh
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN C hCP q₀ hR => ?_⟩
  have hL := h3 P hP (by omega)
  have hb := h1 P hP (by omega)
  have hc := h2 P hP (by omega)
  subst hCP
  have hU := hL.U
  -- facts per point
  have hfacts : ∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀,
      C.P.TunedGood ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2 0.46 ∧
      0 < ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) ∧
      40 * log (C.P.B : ℝ) ≤ log (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ) ∧
      log (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ) ≤ log (C.P.N : ℝ) ∧
      w ∈ C.P.Bq q₀ := by
    intro w hw
    obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hR.2.2 hw
    obtain ⟨x1, x2, x3⟩ := Params.root_X_range hP hL hq1 hq2 hB
    exact ⟨Params.root_case hP hL hq1 hq2 hB, x1, x2, x3, hB⟩
  have hν : ∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, L13 C.P.N (-0.97) ≤ C.ν0 w := by
    intro w hw
    obtain ⟨hT, hX0, -, -, -⟩ := hfacts w hw
    have hadm := hT.admissible (by norm_num) (by linarith)
    have hX0' : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.d := by exact_mod_cast hX0
    have hz : |4 * ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).1 : ℝ) *
        (log ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).2 : ℝ) - κ0) -
        log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.d)| ≤ 2 := by
      have := hT.2.2.2.2.2.2.2.1
      push_cast at this
      linarith
    obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hX0' hz
    exact b3.trans b4
  have hRG := (Finset.mem_filter.1 hR.2.2).2
  have hcard : L13 C.P.N 3.80 ≤ (C.P.Rq0 C.g₀ C.g₁ q₀).card := hRG.2.2.1
  have hlam0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
  refine ⟨?_, ?_⟩
  · unfold PolyCtx.μroot
    calc L13 C.P.N 2.80 ≤ L13 C.P.N 3.80 * L13 C.P.N (-0.97) := by
          rw [L13_mul]; exact L13_mono_of_nonneg hlam0 (by norm_num)
      _ ≤ (C.P.Rq0 C.g₀ C.g₁ q₀).card * L13 C.P.N (-0.97) :=
          mul_le_mul_of_nonneg_right hcard (exp_pos _).le
      _ = ∑ _w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, L13 C.P.N (-0.97) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun w hw => hν w hw
  · intro w hw w' hw'
    obtain ⟨hT, hX0, hXB, hXN, hB⟩ := hfacts w hw
    obtain ⟨hT', hX0', hXB', hXN', hB'⟩ := hfacts w' hw'
    obtain ⟨hB0r, -, hB0⟩ := Params.B_log hP hL
    have hJ := Params.four_le_J hP hL
    have hXr : ∀ X : ℚ, 0 < X → 40 * log (C.P.B : ℝ) ≤ log (X : ℝ) → (C.P.B : ℝ) ^ 40 ≤ X := by
      intro X hX h
      have hX' : (0 : ℝ) < X := by exact_mod_cast hX
      rw [← exp_log hX', ← exp_log (pow_pos hB0 40), log_pow]
      exact exp_le_exp.2 (by push_cast; linarith)
    have hXN2 : ∀ X : ℚ, 0 < X → log (X : ℝ) ≤ log (C.P.N : ℝ) → (X : ℝ) ≤ C.P.N := by
      intro X hX h
      exact (log_le_log_iff (by exact_mod_cast hX) hL.N_pos).1 h
    -- numerator/denominator bounds (`X = M w^d` is an integer `≤ N`)
    have hnd : ∀ v : ℤ × ℤ, 0 < ((C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d : ℚ) →
        (((C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d : ℚ) : ℝ) ≤ C.P.N →
        ((C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d).num ≤ (C.P.N : ℤ) ^ 2 ∧
        ((C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d).den ≤ C.P.N ^ 2 := by
      intro v h0 h1
      have e : (C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d = (((C.P.M : ℤ) * v.1 ^ C.P.d : ℤ) : ℚ) := by
        push_cast; rfl
      rw [e] at h0 h1 ⊢
      exact int_numden_le (by exact_mod_cast h0) (by exact_mod_cast h1)
    -- `|ln X − ln X'| ≤ Υ`
    have hdiff : |log (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ) -
        log (((C.P.M : ℚ) * (w'.1 : ℚ) ^ C.P.d : ℚ) : ℝ)| ≤ Ups C.P.N := by
      obtain ⟨a1, a2, -, -⟩ := Params.box_facts hB
      obtain ⟨a1', a2', -, -⟩ := Params.box_facts hB'
      obtain ⟨-, hd2⟩ := Params.d_near hP hL
      obtain ⟨-, -, hM1⟩ := Params.M_log hP hL
      have hq := Params.Rq0_facts hR.2.2 hw
      obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq.2.2.1 hq.2.2.2
      obtain ⟨ha0, -, -, -⟩ := Params.a_log hP hL hBq hq.2.2.2 hB
      obtain ⟨ha0', -, -, -⟩ := Params.a_log hP hL hBq hq.2.2.2 hB'
      have hlog : ∀ v : ℤ × ℤ, 0 < (v.1 : ℝ) → log (((C.P.M : ℚ) * (v.1 : ℚ) ^ C.P.d : ℚ) : ℝ) =
          log C.P.M + C.P.d * log (v.1 : ℝ) := by
        intro v hv; push_cast; rw [log_mul (by linarith) (by positivity), log_pow]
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
    have := hc 2 ((C.P.M : ℚ) * (w'.1 : ℚ) ^ C.P.d) ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 0.46 0.46
      le_rfl (by omega) (by norm_num) (by norm_num) hT' hT
      (hXr _ hX0' hXB') (hXN2 _ hX0' hXN') (hXr _ hX0 hXB) (hXN2 _ hX0 hXN) hdiff
      (hnd w' hX0' (hXN2 _ hX0' hXN')) (hnd w hX0 (hXN2 _ hX0 hXN))
    unfold PolyCtx.ν0 PolyCtx.tuned0
    push_cast at this ⊢
    exact this


/-- **L4.4(2) step (slope bins)**: every `a ∈ R_{q₀}` has `a/b ∈ [3, 8)`, so its slope bin is
`< M_bins` (`a/b = 8` would force `b = 1`). -/
theorem slopeBin_lt_Mbins : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, P.slopeBin w < P.Mbins := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP q₀ hR w hw
  subst hPN; subst hCP
  obtain ⟨hB, hg, hq1, hq2⟩ := Params.Rq0_facts hR.2.2 hw
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  have hΛh := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  -- `M_bins ≥ 1`
  have hMb : 1 ≤ C.P.Mbins := by
    have h := (Params.expWin_bounds hP.Mbins_win).1
    have : (4 : ℝ) ≤ exp (19 / 100 * (C.P.Λ13h : ℝ)) := by
      linarith [add_one_le_exp (19 / 100 * (C.P.Λ13h : ℝ))]
    have : (1 : ℝ) ≤ C.P.Mbins := by linarith
    exact_mod_cast this
  -- `E > 8`
  have hE : (8 : ℝ) < C.P.Efun q₀ := by
    obtain ⟨hE0, -⟩ := Params.E_two_sided hP hL hBq hq2
    have hK := Params.K_ge hP hL
    have hq4 : (4 : ℝ) ≤ q₀ := by
      have := Params.B_ge hP hL
      have : 4 ≤ q₀ := by omega
      exact_mod_cast this
    have hs : (2 : ℝ) ≤ sqrt q₀ := by
      rw [show (2 : ℝ) = sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt hq4
    nlinarith
  -- box: `3E ≤ 4a`, `a ≤ E`, `E ≤ 8b`
  simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le] at hB
  obtain ⟨⟨ha1, ha2⟩, hb1, -⟩ := hB
  have qa2 : ((w.1 : ℤ) : ℝ) ≤ C.P.Efun q₀ := by exact_mod_cast ha2
  have qb1 : (C.P.Efun q₀ : ℝ) ≤ 8 * w.2 := by
    have : ((C.P.Efun q₀ : ℚ)) ≤ 8 * (w.2 : ℚ) := by linarith
    exact_mod_cast this
  have hb0 : (0 : ℝ) < w.2 := by linarith
  -- `a < 8b`
  have hlt : (w.1 : ℝ) < 8 * w.2 := by
    rcases lt_or_eq_of_le (qa2.trans qb1) with h | h
    · exact h
    exfalso
    have hz : w.1 = 8 * w.2 := by exact_mod_cast h
    have hb1' : w.2 = 1 := by
      have : Int.gcd (8 * w.2) w.2 = 1 := hz ▸ hg
      rw [Int.gcd_mul_left_left] at this
      have h0 : (0 : ℤ) ≤ w.2 := by exact_mod_cast hb0.le
      omega
    rw [hb1'] at qb1
    push_cast at qb1
    linarith
  unfold Params.slopeBin
  rw [Nat.floor_lt' (by omega)]
  have hMb' : (1 : ℝ) ≤ C.P.Mbins := by exact_mod_cast hMb
  have : (w.1 : ℝ) / w.2 - 3 < 5 := by rw [div_sub' (by linarith), div_lt_iff₀ hb0]; linarith
  nlinarith


/-! ### Depth 2: real-arithmetic and numeric lemmas for the four moment steps

(The shift bridges themselves are in `Lemma442/ShiftBridge.lean`.) -/

/-- Pure real arithmetic: `e^{−30x} ≤ e^{−27x}/100` once `e^{−x} ≤ 1/100`. -/
theorem exp_30_le {x : ℝ} (hx : 0 ≤ x) (h : exp (-1 * x) ≤ 1 / 100) :
    exp (-30 * x) ≤ exp (-27 * x) / 100 := by
  have h3 : exp (-30 * x) = exp (-27 * x) * exp (-3 * x) := by
    rw [← exp_add]; congr 1; ring
  have h4 : exp (-3 * x) ≤ 1 / 100 := (exp_le_exp.2 (by linarith)).trans h
  have := mul_le_mul_of_nonneg_left h4 (exp_pos (-27 * x)).le
  rw [h3]; linarith

/-- `e^{−28x} ≤ e^{−27x}/100` once `e^{−x} ≤ 1/100`. -/
theorem exp_28_le {x : ℝ} (h : exp (-1 * x) ≤ 1 / 100) :
    exp (-28 * x) ≤ exp (-27 * x) / 100 := by
  have h3 : exp (-28 * x) = exp (-27 * x) * exp (-1 * x) := by
    rw [← exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_left h (exp_pos (-27 * x)).le
  rw [h3]; linarith

/-- `e^{−27x} ≤ e^{−26x}/100` once `e^{−x} ≤ 1/100`. -/
theorem exp_27_le {x : ℝ} (h : exp (-1 * x) ≤ 1 / 100) :
    exp (-27 * x) ≤ exp (-26 * x) / 100 := by
  have h3 : exp (-27 * x) = exp (-26 * x) * exp (-1 * x) := by
    rw [← exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_left h (exp_pos (-26 * x)).le
  rw [h3]; linarith

theorem PolyCtx.X0a_nonneg (C : PolyCtx) (w : ℤ × ℤ) (c : C.Vec) : 0 ≤ C.X0a w c := by
  unfold PolyCtx.X0a wt; split_ifs <;> positivity

/-- `e^{−31x} ≤ e^{−27x}/100` once `e^{−x} ≤ 1/100`. -/
theorem exp_31_le {x : ℝ} (hx : 0 ≤ x) (h : exp (-1 * x) ≤ 1 / 100) :
    exp (-31 * x) ≤ exp (-27 * x) / 100 := by
  have h3 : exp (-31 * x) = exp (-27 * x) * exp (-4 * x) := by
    rw [← exp_add]; congr 1; ring
  have h4 : exp (-4 * x) ≤ 1 / 100 := (exp_le_exp.2 (by linarith)).trans h
  have := mul_le_mul_of_nonneg_left h4 (exp_pos (-27 * x)).le
  rw [h3]; linarith

/-- `exp x ≤ 1 + 2y` for `0 ≤ x ≤ y ≤ 1/2`. -/
theorem exp_le_one_add {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    exp x ≤ 1 + 2 * y := by
  have h := Real.exp_bound_div_one_sub_of_interval hx (by linarith)
  have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Pure arithmetic for the non-adjacent pairs. -/
theorem le_one_add_eight_mul_of_abs_sub_le {E E1 E2 ν x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hE : E ≤ (1 + 3 * x) * ν * E2) (hE2 : 0 ≤ E2) (hν : 0 ≤ ν) (hE1 : |E1 - ν| ≤ 2 * x * ν) :
    E ≤ (1 + 8 * x) * E1 * E2 := by
  have hE1l : (1 - 2 * x) * ν ≤ E1 := by have := (abs_le.1 hE1).1; linarith
  have k1 : (1 + 8 * x) * ((1 - 2 * x) * ν) * E2 ≤ (1 + 8 * x) * E1 * E2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1l (by linarith)) hE2
  have hc : 1 + 3 * x ≤ (1 + 8 * x) * (1 - 2 * x) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx)]
  have k2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hν hE2)
  nlinarith

/-- Relative size of the tail `ε` against `ν₁ E₂` (pair moments). -/
theorem eps_rel_alg {ε e31 x L ν1 ν2 E2 : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (he31 : e31 ≤ x / 100) (he310 : 0 ≤ e31) (hT1 : 100 * ε ≤ e31 * L) (hL : L ≤ ν1 * ν2)
    (hν1 : 0 ≤ ν1) (hν2 : 0 ≤ ν2) (hE2 : (1 - 2 * x) * ν2 ≤ E2) :
    ε ≤ x * (ν1 * E2) / 5000 := by
  have hE20 : 0 ≤ E2 := le_trans (mul_nonneg (by linarith) hν2) hE2
  have h1 : ν2 ≤ 2 * E2 := by nlinarith [mul_nonneg (sub_nonneg.2 hx) hν2]
  have h2 : ν1 * ν2 ≤ 2 * (ν1 * E2) := by nlinarith [mul_le_mul_of_nonneg_left h1 hν1]
  have hQ : 0 ≤ 2 * (ν1 * E2) := by positivity
  have h3 : 100 * ε ≤ e31 * (2 * (ν1 * E2)) :=
    hT1.trans (mul_le_mul_of_nonneg_left (hL.trans h2) he310)
  have h4 := mul_le_mul_of_nonneg_right he31 hQ
  nlinarith

/-- Upper bound for non-adjacent pairs from the shift upper bound. -/
theorem far_up_alg {E Q x e31 ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (he31 : e31 ≤ x / 100)
    (_he310 : 0 ≤ e31) (hQ : 0 ≤ Q) (hε : ε ≤ x * Q / 5000) (hε0 : 0 ≤ ε)
    (hE : E ≤ (1 + 2 * e31) * ((1 + 6 / 5 * x) * Q + 2 * ε)) : E ≤ (1 + 3 * x) * Q := by
  have hP0 : 0 ≤ (1 + 6 / 5 * x) * Q + 2 * ε := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 6 / 5 * x) hQ; linarith
  have a1 : (1 + 2 * e31) * ((1 + 6 / 5 * x) * Q + 2 * ε) ≤
      (1 + x / 50) * ((1 + 6 / 5 * x) * Q + 2 * ε) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  have a2 : (1 + x / 50) * ((1 + 6 / 5 * x) * Q + 2 * ε) ≤
      (1 + x / 50) * ((1 + 6 / 5 * x) * Q + x * Q / 2500) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hx) hx0) hQ, mul_nonneg hx0 hQ]

/-- Upper bound for the one-point first moment. -/
theorem first_up_alg {E ν x e31 ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν : 0 ≤ ν)
    (he31 : e31 ≤ x / 100) (_he310 : 0 ≤ e31) (hε0 : 0 ≤ ε) (hε : ε ≤ x * ν / 10000)
    (hE : E ≤ (1 + 2 * e31) * ((1 + 6 / 5 * x) * ν + 2 * ε)) : E ≤ (1 + 2 * x) * ν := by
  have hP0 : 0 ≤ (1 + 6 / 5 * x) * ν + 2 * ε := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 6 / 5 * x) hν; linarith
  have a1 : (1 + 2 * e31) * ((1 + 6 / 5 * x) * ν + 2 * ε) ≤
      (1 + x / 50) * ((1 + 6 / 5 * x) * ν + 2 * ε) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  have a2 : (1 + x / 50) * ((1 + 6 / 5 * x) * ν + 2 * ε) ≤
      (1 + x / 50) * ((1 + 6 / 5 * x) * ν + x * ν / 5000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hx) hx0) hν, mul_nonneg hx0 hν]

/-- Lower bound for the one-point first moment. -/
theorem first_lo_alg {E ν x e31 ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν : 0 ≤ ν)
    (he31 : e31 ≤ x / 100) (he310 : 0 ≤ e31) (hε0 : 0 ≤ ε) (hε1 : ε ≤ x / 10000)
    (hε2 : ε ≤ x * ν / 10000)
    (hE : (1 - e31) * ((1 - 6 / 5 * x) * ν * (1 - ε) - ε) ≤ E) : (1 - 2 * x) * ν ≤ E := by
  have hε' : ε ≤ 1 := by linarith
  have b1 : ν * ε ≤ ν * (x / 10000) := mul_le_mul_of_nonneg_left hε1 hν
  have hY1 : (1 - 6 / 5 * x) * ν - ν * x / 10000 - x * ν / 10000 ≤
      (1 - 6 / 5 * x) * ν * (1 - ε) - ε := by
    nlinarith [mul_nonneg hx0 (mul_nonneg hν hε0)]
  have hY2 : (1 - 6 / 5 * x) * ν * (1 - ε) - ε ≤ ν := by
    nlinarith [mul_nonneg (mul_nonneg hx0 hν) (sub_nonneg.2 hε'), mul_nonneg hν hε0]
  have hc := mul_le_mul_of_nonneg_left hY2 he310
  have hd := mul_le_mul_of_nonneg_right he31 hν
  nlinarith [mul_nonneg hx0 hν]

/-- Pointwise bound for `E_sk` averages. -/
theorem esk_pt_alg {S ℓ T L93 nz ν : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ T) (hL93 : 0 ≤ L93)
    (hnz0 : 0 ≤ nz) (hS : S ≤ (3 * (((1 : ℕ) : ℝ) + 1) * ℓ) ^ 1 * L93 * nz)
    (hnz : nz ≤ 3 / 2 * ν) : S ≤ 9 * T * L93 * ν := by
  have hS' : S ≤ 6 * ℓ * L93 * nz := by
    have h := hS; push_cast at h; linarith
  have hT0 : 0 ≤ T := le_trans hℓ0 hℓ
  have : ℓ * nz ≤ T * (3 / 2 * ν) := mul_le_mul hℓ hnz hnz0 hT0
  nlinarith [mul_le_mul_of_nonneg_left this hL93]

/-- Final bound for `E_sk` (with a factor `1/2` of room, used for the transfer to `P_Lap`). -/
theorem esk_up_alg {E ν L9 L93 T e31 ε : ℝ} (hT0 : 0 ≤ T) (hL93 : 0 ≤ L93) (hν : 0 ≤ ν)
    (_he310 : 0 ≤ e31) (he31 : e31 ≤ 1 / 100) (hε0 : 0 ≤ ε) (h1 : 48 * T ^ 1 * L93 ≤ L9)
    (hε : 100 * ε ≤ L9 * ν) (hE : E ≤ (1 + 2 * e31) * (12 * T * L93 * ν + 2 * ε)) :
    E ≤ L9 * ν / 2 := by
  have hL9 : 0 ≤ L9 := le_trans (by positivity) h1
  have hLν : 0 ≤ L9 * ν := mul_nonneg hL9 hν
  have a1 : 48 * T ^ 1 * L93 * ν ≤ L9 * ν := mul_le_mul_of_nonneg_right h1 hν
  have hP0 : 0 ≤ 12 * T * L93 * ν + 2 * ε := by positivity
  have a2 : (1 + 2 * e31) * (12 * T * L93 * ν + 2 * ε) ≤
      (1 + 2 * (1 / 100)) * (12 * T * L93 * ν + 2 * ε) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0
  nlinarith [a1, hε, a2, hE, hLν]

/-- Pointwise bound for adjacent-bin averages. -/
theorem adj_pt_alg {A s ℓ lN nz ν : ℝ}
    (hA : A ≤ 20 * s * (((2 : ℕ) : ℝ) + 1) * (3 * (((2 : ℕ) : ℝ) + 1) * ℓ) ^ 2 * nz)
    (hs0 : 0 ≤ s) (hs : s ≤ lN) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ lN) (hnz0 : 0 ≤ nz)
    (hnz : nz ≤ 3 / 2 * ν) : A ≤ 7290 * lN ^ 3 * ν := by
  have hA' : A ≤ 4860 * s * ℓ ^ 2 * nz := by
    have h := hA; push_cast at h; linarith
  have hlN0 : 0 ≤ lN := le_trans hs0 hs
  have b1 : s * ℓ ^ 2 ≤ lN * lN ^ 2 :=
    mul_le_mul hs (pow_le_pow_left₀ hℓ0 hℓ 2) (by positivity) hlN0
  have c1 : 4860 * s * ℓ ^ 2 * nz ≤ 4860 * (lN * lN ^ 2) * nz := by
    nlinarith [mul_le_mul_of_nonneg_right b1 hnz0]
  have c2 : 4860 * (lN * lN ^ 2) * nz ≤ 4860 * (lN * lN ^ 2) * (3 / 2 * ν) :=
    mul_le_mul_of_nonneg_left hnz (by positivity)
  nlinarith

/-- Final bound for adjacent pairs (with room: `20000` instead of the `ln N` of the statement). -/
theorem adj_up_alg {E Q lN e31 ε x : ℝ} (hx : x ≤ 1 / 100) (_he310 : 0 ≤ e31)
    (he31 : e31 ≤ x / 100) (hQ : 0 ≤ Q) (hε0 : 0 ≤ ε) (hε : ε ≤ x * Q / 5000)
    (hlN : (10 : ℝ) ^ 5 ≤ lN) (hE : E ≤ (1 + 2 * e31) * (9720 * lN ^ 3 * Q + 2 * ε)) :
    E ≤ 20000 * lN ^ 3 * Q := by
  have hlN0 : 0 ≤ lN := by linarith
  have h3 : 1 ≤ lN ^ 3 := one_le_pow₀ (by linarith)
  have a1 : 2 * ε ≤ Q := by nlinarith [mul_nonneg (sub_nonneg.2 hx) hQ]
  have a2 : 9720 * lN ^ 3 * Q + 2 * ε ≤ 9721 * lN ^ 3 * Q := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hQ]
  have hP0 : 0 ≤ 9720 * lN ^ 3 * Q + 2 * ε := by positivity
  have a3 : (1 + 2 * e31) * (9720 * lN ^ 3 * Q + 2 * ε) ≤ 2 * (9721 * lN ^ 3 * Q) := by
    have := mul_le_mul (show 1 + 2 * e31 ≤ 2 by linarith) a2 hP0 (by norm_num)
    linarith
  have h4 : 0 ≤ lN ^ 3 * Q := mul_nonneg (pow_nonneg hlN0 3) hQ
  nlinarith [hE, a3, h4]

/-- Eventual numerics for `E_sk^{(0)}`: `48(ln N + 1)L_N(1/3,−0.93) ≤ L_N(1/3,−0.90)` and
`2L_N(1/3,−3) ≤ L_N(1/3,−0.90)`. -/
theorem root_esk_numeric : EvParams fun P =>
    48 * (log (P.N : ℝ) + 1) ^ 1 * L13 P.N (-0.93) ≤ L13 P.N (-0.90) ∧
      2 * L13 P.N (-3) ≤ L13 P.N (-0.90) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_mul_L13_le 48 1 (a := -0.93) (b := -0.90) (by norm_num),
    eventually_const_mul_L13_le 2 (a := -3) (b := -0.90) (by norm_num)] with N h1 h2 P hPN _
  subst hPN
  exact ⟨h1, h2⟩

/-- Eventual smallness: `e^{−27(ln ln N)²} ≤ 1/100`, `e^{−(ln ln N)²} ≤ 1/100`, `N` large and
`10⁵ ≤ ln N`. -/
theorem root_moment_small_numeric : EvParams fun P =>
    exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧ exp (-1 * P.llN ^ 2) ≤ 1 / 100 ∧ LargeN P.N ∧
      (10 : ℝ) ^ 5 ≤ log (P.N : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_exp_loglog_le (a := 1) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_LargeN, eventually_log_ge ((10 : ℝ) ^ 5)] with N h1 h2 hL h3 P hPN _
  subst hPN
  exact ⟨h1, h2, hL, h3⟩

/-- Facts at a root `a ∈ R_{q₀}` (as in `L13_le_μroot_and_ν0_comparable`): admissibility of the
tuned
`(y_{2,a}, u_{2,a})`, `M a^d > 0`, `|4u(ln y − κ₀) − ln(M a^d)| ≤ 2`, `1 ≤ y ≤ N`. -/
theorem PolyCtx.root_point (C : PolyCtx) {q₀ : ℕ} {w : ℤ × ℤ} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁)
    (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    C.P.Admissible (C.tuned0 w).2 (C.tuned0 w).1 ∧
    0 < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ∧
    |4 * ((C.tuned0 w).1 : ℝ) * (log ((C.tuned0 w).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 2 ∧
    (1 : ℝ) ≤ ((C.tuned0 w).2 : ℝ) ∧ ((C.tuned0 w).2 : ℝ) ≤ C.P.N := by
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨x1, -, -⟩ := Params.root_X_range hP hL hq1 hq2 hB
  have hT := Params.root_case hP hL hq1 hq2 hB
  have hU := hL.U
  have hX0' : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by exact_mod_cast x1
  have hadm := hT.admissible (by norm_num) (by linarith)
  have hadm2 := hadm
  obtain ⟨hyB, hyQ, -⟩ := hadm2
  have hB1 : (1 : ℝ) ≤ C.P.B := by
    exact_mod_cast Nat.one_le_two_pow.trans (Params.B_ge hP hL)
  have hy1 : (1 : ℝ) ≤ ((C.tuned0 w).2 : ℝ) :=
    (Real.one_le_rpow hB1 (by norm_num)).trans hyB
  have hyN : ((C.tuned0 w).2 : ℝ) ≤ C.P.N := by
    have h := hyQ.trans (Params.Q0_le_N (P := C.P))
    unfold PolyCtx.tuned0
    exact_mod_cast h
  have key : |4 * ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).1 : ℝ) *
      (log ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 2 := by
    have := hT.2.2.2.2.2.2.2.1
    push_cast at this
    linarith
  exact ⟨hadm, hX0', key, hy1, hyN⟩

/-- The hypotheses of Lemma 3.6(3), in the order of `lemma_3_6_3`. -/
def BadChildHyp (P : Params) (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ) : Prop :=
  P.Admissible y₁ u₀ ∧ 1 ≤ a ∧ a ≤ P.N ∧ 1 ≤ b ∧ b ≤ P.N ∧ Int.gcd a b = 1 ∧
    sqrt y₁ ≤ max a b ∧ 1 ≤ Yforb ∧ (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) ∧
    (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) ∧
    |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 ∧ 1 ≤ mAP ∧ 1 ≤ R ∧ (2 * mAP * R : ℝ) ≤ z₀ / 2 ∧
    1 ≤ u' ∧ u' ≤ 2 * u₀ ∧ 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u'

end IntegerFactorization
