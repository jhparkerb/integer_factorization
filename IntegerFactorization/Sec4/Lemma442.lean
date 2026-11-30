import IntegerFactorization.Sec4.Lemma441
import IntegerFactorization.Sec3.Lemma354a
import IntegerFactorization.Sec6.ShiftCore
import IntegerFactorization.Sec4.BoxWindow

/-!
# Lemma 4.4(2) — level-0 rational roots (PDF pp. 35, 37–38), item L4.4(2)

Depth 1: `lemma_4_4_2` is proved from skeleton steps, one theorem per step. The
assembly classifies the pairs of `R_{q₀}²` (diagonal, adjacent slope bins counted by the
rational goodness of `q₀` (Lemma 4.3), non-adjacent bins), bounds the variance, applies
Chebyshev's inequality, and sums the `E_sk^{(0)}` bound. As in L4.4(1), the moment steps are
stated under both laws, with the `P₀ → P_Lap` transfer (PDF p. 38) inside.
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
    exact (wt_support_range y u n.toNat hy100 hu10 h0).2.2.2.1
  exact_mod_cast hq


/-- **L4.4(2) step (`μ_root`)** (PDF p. 37): "`|R_{q₀}| ≥ L_N(1/3,3.80)` and
`ν₂(a) ≥ L_N(1/3,−0.47)` (Lemmas 2.8(4) and 3.5(3)) give `μ_root(q₀) ≥ L_N(1/3,3.30) >
L_N(1/3,2.80)`,
with `(ln N)^5` comparability across `B_{q₀}`." -/
theorem L13_le_μroot_and_ν0_comparable (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ q₀, C.RootSetting q₀ →
      L13 P.N 2.80 ≤ C.μroot q₀ ∧
      ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w' ∈ P.Rq0 C.g₀ C.g₁ q₀, C.ν0 w ≤ (log P.N) ^ 5 * C.ν0 w' := by
  classical
  obtain ⟨N₁, h1⟩ := nu_bounds_ZP_pow_and_lower hC.pnt
  obtain ⟨N₂, h2⟩ := nu_tuned_le_log_pow_mul hC.pnt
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


/-! ### Depth 2: shift bridges and the proved derivations of the four moment steps -/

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

/-- Pure arithmetic: closeness of `avgW` to `ν₀` from `|avgW − ν(z₀)| ≤ e ν(z₀)` and
`|ν(z₀) − ν₀| ≤ (e/100) ν₀`. -/
theorem close_alg {a nz ν e e28 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (_h28 : 0 ≤ e28)
    (he28 : e28 ≤ e / 100) (hν : 0 ≤ ν) (h1 : |a - nz| ≤ e * nz) (h2 : |nz - ν| ≤ e28 * ν) :
    |a - ν| ≤ 11 / 10 * e * ν := by
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  have k2 := mul_le_mul_of_nonneg_right he28 hν
  have hnz : nz ≤ (1 + e / 100) * ν := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left hnz he0
  have k3 : e * e * ν ≤ e * (1 / 100) * ν := by
    nlinarith [mul_nonneg (sub_nonneg.2 he) (mul_nonneg he0 hν)]
  have k4 := mul_nonneg he0 hν
  rw [abs_le]; constructor <;> nlinarith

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
theorem adj_up_alg {E Q lN e31 ε x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (_he310 : 0 ≤ e31)
    (he31 : e31 ≤ x / 100) (hQ : 0 ≤ Q) (hε0 : 0 ≤ ε) (hε : ε ≤ x * Q / 5000)
    (hlN : (10 : ℝ) ^ 5 ≤ lN) (hE : E ≤ (1 + 2 * e31) * (9720 * lN ^ 3 * Q + 2 * ε)) :
    E ≤ 20000 * lN ^ 3 * Q := by
  have hlN0 : 0 ≤ lN := by linarith
  have h3 : 1 ≤ lN ^ 3 := one_le_pow₀ (by linarith)
  have a1 : 2 * ε ≤ Q := by nlinarith [mul_nonneg (sub_nonneg.2 hx) hQ, mul_nonneg hx0 hQ]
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
    push_cast at h ⊢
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

/-! #### Shift machinery for the level-0 moments (Lemma 4.2(4); pattern of `shift_core`) -/

theorem PolyCtx.f_add_smul (C : PolyCtx) (c v : C.Vec) (u : ℤ) (a b : ℤ) :
    C.f (c + u • v) a b = C.f c a b + 3 * u * ∑ i, v i * a ^ (i : ℕ) * b ^ (C.d - i) := by
  unfold PolyCtx.f PolyCtx.coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

open Classical in
theorem PolyCtx.tail_core (C : PolyCtx) {U : Finset C.Vec} (hU : U ⊆ C.Bt) {ε : ℝ}
    (h : C.P0 U (C.Bt \ C.Bcore) ≤ ε) :
    C.Z0 (U.filter fun c => 8 * C.linf c > 5 * C.P.W) ≤ ε * C.Z0 U := by
  have hsub : U.filter (fun c => 8 * C.linf c > 5 * C.P.W) ⊆ U ∩ (C.Bt \ C.Bcore) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨hc.1, hU hc.1, ?_⟩
    unfold PolyCtx.Bcore
    rw [Finset.mem_filter]
    rintro ⟨-, h4⟩
    have := C.linf_le_l1 c
    have h5 := hc.2
    omega
  have h1 := C.Z0_mono hsub
  have h2 := C.Z0_mono (Finset.inter_subset_left : U ∩ (C.Bt \ C.Bcore) ⊆ U)
  rcases eq_or_lt_of_le (C.Z0_nonneg U) with hz | hz
  · rw [← hz] at h2 ⊢
    linarith
  · unfold PolyCtx.P0 at h
    rw [div_le_iff₀ hz] at h
    linarith

/-! #### Box shifts for the level-0 moments (Lemma 4.2(4); PDF pp. 36–38)

The paper does not shift along one line `c̃ + u v` (a window `T ≤ W/8` along one direction cannot
satisfy
the hypotheses of Lemma 3.5(4)(a), whose window must be `≈ z₀/L_N(1/3,−1/5)` with `z₀ ≈ M a^d`); it
shifts
by the random vector `δ(w)`, `w ∼ Unif([−W₀,W₀]^{n+1})`, so that `f(a)` moves by `m·S_n(w)`, and
Proposition 2.4 (`prop_2_4`, through `box_window`) turns the box average into window averages `R ≥
R_min`.
The shift lemma is applied under `P₀` (`lap = false`, no lattice condition on the shift), and
`P_Lap` is
reached by the transfer Lemma 4.2(3)(c) (PDF p. 38), exactly as in L4.4(1). -/

/-- The box average `E_v Φ(c + sh v)`, `v ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`. -/
noncomputable def PolyCtx.avgBox (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (Φ : C.Vec → ℝ) (c : C.Vec) : ℝ :=
  (∑ v ∈ boxZ n W₀, Φ (c + sh v)) / ((2 * (W₀ : ℝ) + 1) ^ (n + 1))

theorem PolyCtx.avgBox_nonneg (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    {Φ : C.Vec → ℝ} (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    0 ≤ C.avgBox n W₀ sh Φ c :=
  boxEf_nonneg n W₀ (F := fun v => Φ (c + sh v)) fun _v => (hΦ _).1

theorem PolyCtx.avgBox_le_one (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    {Φ : C.Vec → ℝ} (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    C.avgBox n W₀ sh Φ c ≤ 1 :=
  boxEf_le_one n W₀ (F := fun v => Φ (c + sh v)) fun _v => (hΦ _).2

/-- Admissible box shift: coordinates bounded by `Δ`, and `Δ` small enough for Lemma 4.2(4)
(`ε_lip ≤ e^{−31(ln ln N)²}`; paper: `e^{−32(ln ln N)²}`). -/
def PolyCtx.BoxOK (C : PolyCtx) (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec) : Prop :=
  (∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ Δ) ∧ 1 ≤ Δ ∧ 8 * Δ ≤ C.P.W ∧
    ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W ≤ exp (-31 * C.P.llN ^ 2)

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-- Geometry of a box shift: the hypotheses of Proposition 2.4 for `(a, b)` (the arguments of
`boxS`,
`S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`), the split point `R_min`, the admissibility `BoxOK`, and the errors
`η + ρ ≤ e^{−30(ln ln N)²}`, `η ≤ L_N(1/3, −5/2)` (PDF p. 36: `9n(n+1)a₁/W₀ ≤ L_N(2/3,−7)`,
`R_min = ⌊e^{−32(ln ln N)²} W₀ a₁ⁿ⌋`). -/
def PolyCtx.BoxGeom (C : PolyCtx) (n : ℕ) (a b : ℤ) (W₀ Rmin Δ : ℕ)
    (sh : (Fin (n + 1) → ℤ) → C.Vec) : Prop :=
  1 ≤ n ∧ a ≠ 0 ∧ b ≠ 0 ∧ Int.gcd a b = 1 ∧ 4 * (n : ℤ) * max |a| |b| ≤ W₀ ∧
    1 ≤ Rmin ∧ Rmin ≤ boxRn₀ n a b W₀ ∧ C.BoxOK n W₀ Δ sh ∧
    boxEta n a b W₀ + boxRho n a b W₀ Rmin ≤ exp (-30 * C.P.llN ^ 2) ∧
    boxEta n a b W₀ ≤ L13 C.P.N (-5 / 2)

/-- **Shift lemma, box version** (Lemma 4.2(4) for `μ` = the image of the uniform law on the box;
`P₀ = P₀(· | B̃)`, so no lattice condition on the shifts). -/
theorem E0_Bt_avgBox_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec),
      (∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ Δ) → 1 ≤ Δ → 8 * Δ ≤ P.W →
      ((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        exp (-(((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W)) * C.E0 C.Bt Φ - L13 P.N (-5 / 2) ≤
          C.E0 C.Bt (C.avgBox n W₀ sh Φ) ∧
        C.E0 C.Bt (C.avgBox n W₀ sh Φ) ≤
          exp (((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W) * C.E0 C.Bt Φ + L13 P.N (-5 / 2) := by
  classical
  refine (lemma_4_2_4.and P0_PLap_tails_le).mono fun P _ ⟨h4, htails⟩ => ?_
  intro C hCP hHyp n W₀ Δ sh hlin hΔ1 hΔW hlip Φ hΦ
  subst hCP
  have hK0 : (0 : ℝ) < (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by positivity
  have hKne : (2 * (W₀ : ℝ) + 1) ^ (n + 1) ≠ 0 := hK0.ne'
  set ε : ℝ := L13 C.P.N (-5 / 2) with hε
  have hε0 : 0 ≤ ε := (exp_pos _).le
  -- the measure
  set μ : C.Vec →₀ ℝ :=
    ∑ v ∈ boxZ n W₀, Finsupp.single (sh v) (1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1)) with hμ
  have hsumf : ∀ f : C.Vec → ℝ → ℝ, (∀ a, f a 0 = 0) →
      (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
      μ.sum f = ∑ v ∈ boxZ n W₀, f (sh v) (1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    intro f h0 hadd
    rw [hμ, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun v _ => Finsupp.sum_single_index (h0 _)
  have hcardR : ((boxZ n W₀).card : ℝ) = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
    simp [card_boxZ]
  have hmass : μ.sum (fun _ m => m) = 1 := by
    rw [hsumf _ (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_const, nsmul_eq_mul, hcardR]
    exact mul_one_div_cancel hKne
  have hnn : ∀ δ, 0 ≤ μ δ := by
    intro δ
    rw [hμ, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun v _ => by
      rw [Finsupp.single_apply]; split_ifs <;> positivity
  have hsupp : ∀ δ ∈ μ.support, δ ∈ (⊤ : AddSubgroup C.Vec) ∧ C.linf δ ≤ Δ := by
    intro δ hδ
    have := Finsupp.support_finsetSum hδ
    rw [Finset.mem_biUnion] at this
    obtain ⟨v, hv, hδv⟩ := this
    have := Finsupp.support_single_subset hδv
    rw [Finset.mem_singleton] at this
    subst this
    exact ⟨AddSubgroup.mem_top _, hlin v hv⟩
  have hUBt : ∀ inst : DecidablePred (fun c : C.Vec => c - 0 ∈ (⊤ : AddSubgroup C.Vec)),
      @Finset.filter _ (fun c : C.Vec => c - 0 ∈ (⊤ : AddSubgroup C.Vec)) inst C.Bt = C.Bt := by
    intro inst; ext c; simp
  have key := h4 C rfl hHyp 0 ⊤ ε Δ μ
  dsimp only at key
  obtain ⟨hlow, hup⟩ := key hε0
    (by rw [hUBt]; convert C.tail_core subset_rfl (htails C rfl hHyp).1 using 2)
    hsupp hnn hmass hΔ1 hΔW hlip Φ hΦ
  rw [hUBt] at hlow hup
  have hsumE : ∀ Ψ : (Fin (n + 1) → ℤ) → C.Vec → ℝ,
      ∑ v ∈ boxZ n W₀, C.E0 C.Bt (Ψ v) = C.E0 C.Bt (fun c => ∑ v ∈ boxZ n W₀, Ψ v c) :=
    fun Ψ => (C.E0_sum (boxZ n W₀) C.Bt Ψ).symm
  have hEA : μ.sum (fun δ m => m * C.E0 C.Bt (fun c => Φ (c + δ))) =
      C.E0 C.Bt (C.avgBox n W₀ sh Φ) := by
    rw [hsumf _ (fun _ => by simp) (fun _ _ _ => by ring)]
    beta_reduce
    rw [← Finset.mul_sum]
    have h2 := hsumE (fun v c => Φ (c + sh v))
    beta_reduce at h2
    rw [h2]
    have hfun : C.avgBox n W₀ sh Φ =
        fun c => 1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1) * ∑ v ∈ boxZ n W₀, Φ (c + sh v) := by
      funext c
      unfold PolyCtx.avgBox
      ring
    rw [hfun, C.E0_const_mul]
  rw [hEA] at hlow hup
  exact ⟨hlow, hup⟩

/-- The tail `P₀(· ∉ B̃_core)` under `P₀(· | B̃)`. -/
theorem P0_Bt_sdiff_Bcore_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.P0 C.Bt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) := by
  refine P0_PLap_tails_le.mono fun P _ h => ?_
  intro C hCP hHyp
  exact (h C hCP hHyp).1

/-- Shift upper bound under `P₀`: `E[Φ] ≤ (1 + 2e^{−31(ln ln N)²})(E[B] + 2L_N(1/3,−5/2))` whenever
the
box average of `Φ` is `≤ B` on the core. -/
theorem E0_Bt_le_of_avgBox_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec), C.BoxOK n W₀ Δ sh →
    ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) → ∀ B : C.Vec → ℝ, (∀ c, 0 ≤ B c) →
    (∀ c ∈ C.Bcore, C.avgBox n W₀ sh Φ c ≤ B c) →
      C.E0 C.Bt Φ ≤ (1 + 2 * exp (-31 * P.llN ^ 2)) *
        (C.E0 C.Bt B + 2 * L13 P.N (-5 / 2)) := by
  refine (E0_Bt_avgBox_bounds.and (P0_Bt_sdiff_Bcore_le.and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨hgen, htail, hs1, hs2, -⟩ C hCP hHyp n W₀ Δ sh hok Φ hΦ B hB0 hAB
  subst hCP
  obtain ⟨hlin, hΔ1, h8, hlip⟩ := hok
  have hx31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg C.P.llN])
  have hhalf : exp (-31 * C.P.llN ^ 2) ≤ 1 / 2 := by linarith
  have h1 := (hgen C rfl hHyp n W₀ Δ sh hlin hΔ1 h8 (hlip.trans hhalf) Φ hΦ).1
  have h2 := C.E0_good_le C.Bcore subset_rfl (fun c _ hc => hAB c hc) (C.avgBox_le_one n W₀ sh hΦ)
      hB0
  have h3 := htail C rfl hHyp
  have he0 : 0 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W := by positivity
  have hexp := exp_le_one_add he0 hlip hhalf
  set e := ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W with he
  have hEB : 0 ≤ C.E0 C.Bt B := C.E0_nonneg fun c _ => hB0 c
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hX : exp (-e) * C.E0 C.Bt Φ ≤ C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2) := by
    linarith
  have hE : C.E0 C.Bt Φ = exp e * (exp (-e) * C.E0 C.Bt Φ) := by
    rw [← mul_assoc, ← exp_add]; simp
  calc C.E0 C.Bt Φ = exp e * (exp (-e) * C.E0 C.Bt Φ) := hE
    _ ≤ exp e * (C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2)) :=
        mul_le_mul_of_nonneg_left hX (exp_pos _).le
    _ ≤ (1 + 2 * exp (-31 * C.P.llN ^ 2)) * (C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2)) :=
        mul_le_mul_of_nonneg_right hexp (by linarith)

/-- Shift lower bound under `P₀`: `E[Φ] ≥ (1 − e^{−31(ln ln N)²})(k(1−ε) − ε)` whenever the box
average
of `Φ` is `≥ k ≥ 0` on the core. -/
theorem le_E0_Bt_of_le_avgBox : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec), C.BoxOK n W₀ Δ sh →
    ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) → ∀ k : ℝ, 0 ≤ k →
    (∀ c ∈ C.Bcore, k ≤ C.avgBox n W₀ sh Φ c) →
      (1 - exp (-31 * P.llN ^ 2)) * (k * (1 - L13 P.N (-5 / 2)) - L13 P.N (-5 / 2)) ≤
        C.E0 C.Bt Φ := by
  refine (E0_Bt_avgBox_bounds.and (P0_Bt_sdiff_Bcore_le.and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨hgen, htail, hs1, hs2, -⟩ C hCP hHyp n W₀ Δ sh hok Φ hΦ k hk hAk
  subst hCP
  obtain ⟨hlin, hΔ1, h8, hlip⟩ := hok
  have hx31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg C.P.llN])
  have hhalf : exp (-31 * C.P.llN ^ 2) ≤ 1 / 2 := by linarith
  have h1 := (hgen C rfl hHyp n W₀ Δ sh hlin hΔ1 h8 (hlip.trans hhalf) Φ hΦ).2
  have h2 := C.E0_good_ge C.Bcore subset_rfl C.Z0_Bt_pos.ne' (C.avgBox_nonneg n W₀ sh hΦ)
    (fun c _ hc => hAk c hc)
  have h3 := htail C rfl hHyp
  have he0 : 0 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W := by positivity
  set e := ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W with he
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hEΦ : 0 ≤ C.E0 C.Bt Φ := C.E0_nonneg fun c _ => (hΦ c).1
  have hY : k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) ≤
      exp e * C.E0 C.Bt Φ := by
    nlinarith [mul_nonneg hk (sub_nonneg.2 h3)]
  have hlow : 1 - e ≤ exp (-e) := by linarith [add_one_le_exp (-e)]
  have hE : C.E0 C.Bt Φ = exp (-e) * (exp e * C.E0 C.Bt Φ) := by
    rw [← mul_assoc, ← exp_add]; simp
  by_cases hneg : k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) < 0
  · have : 0 ≤ 1 - exp (-31 * C.P.llN ^ 2) := by linarith
    nlinarith [mul_nonneg this (neg_nonneg.2 hneg.le)]
  · push Not at hneg
    calc (1 - exp (-31 * C.P.llN ^ 2)) * (k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2))
        ≤ exp (-e) * (k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hneg
      _ ≤ exp (-e) * (exp e * C.E0 C.Bt Φ) :=
          mul_le_mul_of_nonneg_left hY (exp_pos _).le
      _ = C.E0 C.Bt Φ := hE.symm

/-! #### Evaluation of the box averages -/

theorem PolyCtx.f_add (C : PolyCtx) (c v : C.Vec) (a b : ℤ) :
    C.f (c + v) a b = C.f c a b + 3 * ∑ i, v i * a ^ (i : ℕ) * b ^ (C.d - i) := by
  have h := C.f_add_smul c v 1 a b
  simpa using h

/-- `(wt y u n : ℝ) ∈ [0,1]` for the tuned parameters at a root. -/
theorem PolyCtx.wt0_mem (C : PolyCtx) {q₀ : ℕ} {w : ℤ × ℤ} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁)
    (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (n : ℤ) :
    (wt (C.tuned0 w).2 (C.tuned0 w).1 n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hadm, -, -, -, -⟩ := C.root_point hP hL hq hw
  obtain ⟨-, h2, h10, -⟩ := Params.Admissible.facts hP hL hadm
  have hy : 2 ^ 100 ≤ (C.tuned0 w).2 := by exact_mod_cast h2
  have hu : 10 ≤ (C.tuned0 w).1 := by exact_mod_cast h10
  exact ⟨by exact_mod_cast wt_nonneg _ _ n, by exact_mod_cast wt_le_one hy hu n⟩

theorem PolyCtx.avgBox_X0a (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w.1 w.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w.1 (-w.2) v) :
    C.avgBox n W₀ sh (C.X0a w) c =
      boxEf n W₀ (fun v => (wt (C.tuned0 w).2 (C.tuned0 w).1
        ((z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v) : ℝ)) := by
  unfold PolyCtx.avgBox boxEf
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf : C.f (c + sh v) w.1 w.2 = (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  unfold PolyCtx.X0a
  rw [hf]

theorem PolyCtx.avgBox_pair (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w₁ w₂ : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w₁.1 w₁.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w₁.1 ^ (i : ℕ) * w₁.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w₁.1 (-w₁.2) v)
    (hS2 : ∀ v ∈ boxZ n W₀, ∑ i, sh v i * w₂.1 ^ (i : ℕ) * w₂.2 ^ (C.d - i) = 0) :
    C.avgBox n W₀ sh (fun c => C.X0a w₁ c * C.X0a w₂ c) c =
      C.X0a w₂ c * boxEf n W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + (m : ℤ) * boxS n w₁.1 (-w₁.2) v) : ℝ)) := by
  unfold PolyCtx.avgBox boxEf
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf1 : C.f (c + sh v) w₁.1 w₁.2 = (z0 : ℤ) + (m : ℤ) * boxS n w₁.1 (-w₁.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  have hf2 : C.f (c + sh v) w₂.1 w₂.2 = C.f c w₂.1 w₂.2 := by
    rw [C.f_add, hS2 v hv]; simp
  beta_reduce
  unfold PolyCtx.X0a
  rw [hf1, hf2]
  ring

open Classical in
theorem PolyCtx.avgBox_esk (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w.1 w.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w.1 (-w.2) v) :
    C.avgBox n W₀ sh (fun c => if C.Esk0 w c then C.X0a w c else 0) c =
      boxEf n W₀ (fun v =>
        (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v then
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v) : ℝ)
         else 0)) := by
  unfold PolyCtx.avgBox boxEf
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf : C.f (c + sh v) w.1 w.2 = (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  beta_reduce
  by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
      (p : ℤ) ∣ (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v
  · have h' : C.Esk0 w (c + sh v) := by unfold PolyCtx.Esk0; rw [hf]; exact h
    rw [ite_eq_left h, ite_eq_left h']
    unfold PolyCtx.X0a
    rw [hf]
  · have h' : ¬ C.Esk0 w (c + sh v) := by unfold PolyCtx.Esk0; rw [hf]; exact h
    rw [ite_eq_right h, ite_eq_right h']

/-! #### Shift directions: `sh = id` (first moment, `E_sk`) and `(βX − αY)·Q` (pairs) -/

/-- Extension by zero of `q : Fin (n+1) → ℤ` to `ℕ`. -/
def extq {n : ℕ} (q : Fin (n + 1) → ℤ) (j : ℕ) : ℤ := if h : j < n + 1 then q ⟨j, h⟩ else 0

/-- The coefficient vector of `(βX − αY)·∑ⱼ qⱼ Xʲ Y^{n−j}` (`d = n + 1`): `β q_{i−1} − α qᵢ`. -/
def PolyCtx.dirVec (C : PolyCtx) (n : ℕ) (α β : ℤ) (q : Fin (n + 1) → ℤ) : C.Vec :=
  fun i => (if 1 ≤ (i : ℕ) then β * extq q ((i : ℕ) - 1) else 0) -
    (if (i : ℕ) < n + 1 then α * extq q (i : ℕ) else 0)

theorem PolyCtx.dirVec_eval (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (α β : ℤ)
    (q : Fin (n + 1) → ℤ) (x y : ℤ) :
    ∑ i : Fin (C.d + 1), C.dirVec n α β q i * x ^ (i : ℕ) * y ^ (C.d - (i : ℕ)) =
      (β * x - α * y) * ∑ j : Fin (n + 1), q j * (x ^ (j : ℕ) * y ^ (n - (j : ℕ))) := by
  have h1 : ∑ i : Fin (C.d + 1), C.dirVec n α β q i * x ^ (i : ℕ) * y ^ (C.d - (i : ℕ)) =
      ∑ i ∈ Finset.range (C.d + 1),
        ((if 1 ≤ i then β * extq q (i - 1) else 0) - (if i < n + 1 then α * extq q i else 0)) *
          x ^ i * y ^ (C.d - i) :=
    Fin.sum_univ_eq_sum_range (fun i => ((if 1 ≤ i then β * extq q (i - 1) else 0) -
      (if i < n + 1 then α * extq q i else 0)) * x ^ i * y ^ (C.d - i)) (C.d + 1)
  have h2 : ∑ j : Fin (n + 1), q j * (x ^ (j : ℕ) * y ^ (n - (j : ℕ))) =
      ∑ j ∈ Finset.range (n + 1), extq q j * x ^ j * y ^ (n - j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => extq q j * x ^ j * y ^ (n - j)) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : extq q (j : ℕ) = q j := by simp [extq, j.2]
    rw [this]; ring
  rw [h1, h2, hd]
  exact dirF_sum n α β (extq q) x y

/-- The sign `σ ∈ {±1}` with `σ (b₂a₁ − a₂b₁) ≥ 0`. -/
def pairSign (w₁ w₂ : ℤ × ℤ) : ℤ := if 0 ≤ w₂.2 * w₁.1 - w₂.1 * w₁.2 then 1 else -1

/-- `m_AP = 3|b₂a₁ − a₂b₁|` (PDF p. 37). -/
def pairM (w₁ w₂ : ℤ × ℤ) : ℕ := 3 * (w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs

theorem pairSign_mul (w₁ w₂ : ℤ × ℤ) :
    pairSign w₁ w₂ * (w₂.2 * w₁.1 - w₂.1 * w₁.2) = ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by
  unfold pairSign
  generalize w₂.2 * w₁.1 - w₂.1 * w₁.2 = d
  split_ifs with h <;> omega

theorem pairM_cast (w₁ w₂ : ℤ × ℤ) :
    ((pairM w₁ w₂ : ℕ) : ℤ) = 3 * (pairSign w₁ w₂ * (w₂.2 * w₁.1 - w₂.1 * w₁.2)) := by
  rw [pairSign_mul]
  unfold pairM
  norm_cast

/-- The pair shift `v ↦ σ(b₂X − a₂Y)·Q_v` (fixes `f(a₂)`, moves `f(a₁)` by `m_AP·S_{d−1}(v)`). -/
def PolyCtx.pairSh (C : PolyCtx) (w₁ w₂ : ℤ × ℤ) (n : ℕ) : (Fin (n + 1) → ℤ) → C.Vec :=
  fun q => C.dirVec n (pairSign w₁ w₂ * w₂.1) (pairSign w₁ w₂ * w₂.2) q

theorem PolyCtx.pairSh_S1 (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (w₁ w₂ : ℤ × ℤ)
    (q : Fin (n + 1) → ℤ) :
    3 * ∑ i, C.pairSh w₁ w₂ n q i * w₁.1 ^ (i : ℕ) * w₁.2 ^ (C.d - (i : ℕ)) =
      ((pairM w₁ w₂ : ℕ) : ℤ) * boxS n w₁.1 (-w₁.2) q := by
  unfold PolyCtx.pairSh
  rw [C.dirVec_eval n hd, pairM_cast, boxS_neg]
  ring

theorem PolyCtx.pairSh_S2 (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (w₁ w₂ : ℤ × ℤ)
    (q : Fin (n + 1) → ℤ) :
    ∑ i, C.pairSh w₁ w₂ n q i * w₂.1 ^ (i : ℕ) * w₂.2 ^ (C.d - (i : ℕ)) = 0 := by
  unfold PolyCtx.pairSh
  rw [C.dirVec_eval n hd]
  ring

/-- Identity shift, first-moment hypothesis: `3∑ vᵢ aⁱ b^{d−i} = 3·S_d(v)`. -/
theorem PolyCtx.id_S1 (C : PolyCtx) (w : ℤ × ℤ) (v : Fin (C.d + 1) → ℤ) :
    3 * ∑ i, (fun v : Fin (C.d + 1) → ℤ => v) v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - (i : ℕ)) =
      ((3 : ℕ) : ℤ) * boxS C.d w.1 (-w.2) v := by
  rw [boxS_neg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring


/-! #### Elementary real-analysis helpers for the box parameters -/

/-- `e^{−c ℓ²} ≤ 10⁻⁴` for `c ≥ 1`, `ℓ ≥ 105`. -/
theorem exp_neg_mul_sq_le_inv_10000 {c ℓ : ℝ} (hc : 1 ≤ c) (hℓ : 105 ≤ ℓ) :
    exp (-c * ℓ ^ 2) ≤ 1 / 10000 := by
  have h1 : exp (-c * ℓ ^ 2) ≤ exp (-ℓ ^ 2) :=
    exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ℓ)])
  have h3 : (10000 : ℝ) ≤ exp (ℓ ^ 2) := by
    have := add_one_le_exp (ℓ ^ 2); nlinarith
  calc exp (-c * ℓ ^ 2) ≤ exp (-ℓ ^ 2) := h1
    _ = (exp (ℓ ^ 2))⁻¹ := exp_neg _
    _ ≤ 1 / 10000 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3

/-- `x² ≤ e^{x/m}` for `x ≥ 8m²`. -/
theorem sq_le_exp_div {m x : ℝ} (hm : 0 < m) (hx : 8 * m ^ 2 ≤ x) :
    x ^ 2 ≤ exp (x / m) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / (2 * m) := ⟨_, rfl⟩
  have h4 : x = 2 * m * y := by rw [hy]; field_simp
  have hy0 : 0 ≤ y := by
    rw [hy]; exact div_nonneg (by nlinarith only [hx, sq_nonneg m]) (by linarith only [hm])
  have h1 : y ^ 2 / 2 ≤ exp y := by nlinarith only [quadratic_le_exp_of_nonneg hy0, hy0]
  have h2 : (y ^ 2 / 2) * (y ^ 2 / 2) ≤ exp y * exp y :=
    mul_le_mul h1 h1 (by positivity) (exp_pos y).le
  have h3 : exp (x / m) = exp y * exp y := by
    rw [← exp_add]; congr 1; rw [hy]; field_simp; ring
  have h6 : 4 * m ≤ y := by nlinarith only [hx, h4, hm]
  have h5 : 16 * m ^ 2 ≤ y ^ 2 := by nlinarith only [h6, hm]
  rw [h3, h4]
  nlinarith only [h2, mul_nonneg (sq_nonneg y) (sub_nonneg.2 h5)]

theorem sq_le_exp_div_20 {x : ℝ} (hx : (10 : ℝ) ^ 4 ≤ x) : x ^ 2 ≤ exp (x / 20) :=
  sq_le_exp_div (by norm_num) (by norm_num at hx ⊢; linarith)

/-- `∑_{i ≤ n} aⁱ β^{n−i} ≤ (3/2) aⁿ` when `3β ≤ a`. -/
theorem sum_pow_mul_pow_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (h3 : 3 * β ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a ^ i * β ^ (n - i) ≤ 3 / 2 * a ^ n := by
  induction n with
  | zero => norm_num [Finset.sum_range_one]
  | succ k ih =>
    have e : ∑ i ∈ Finset.range (k + 1 + 1), a ^ i * β ^ (k + 1 - i) =
        a ^ (k + 1) + β * ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k - i) := by
      have h1 : ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k + 1 - i) =
          β * ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h2 : k + 1 - i = (k - i) + 1 := by omega
        rw [h2, pow_succ]; ring
      rw [Finset.sum_range_succ (fun i => a ^ i * β ^ (k + 1 - i)) (k + 1), h1, Nat.sub_self,
        pow_zero, mul_one]
      ring
    rw [e]
    have hpow : 0 ≤ a ^ k := pow_nonneg ha k
    have hp : a ^ (k + 1) = a * a ^ k := by ring
    have h4 := mul_le_mul_of_nonneg_left ih hβ
    have h5 := mul_le_mul_of_nonneg_right h3 hpow
    nlinarith

/-- `|log x − log D| ≤ 2ε` if `|x − D| ≤ εD`, `ε ≤ 1/2`. -/
theorem abs_log_sub_log_le_of_abs_sub_le {x D ε : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (h : |x - D| ≤ ε * D) : |log x - log D| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hεD : 0 ≤ ε * D := mul_nonneg hε0 hD.le
  have hx : 0 < x := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) hD.le]
  have hup : log x ≤ log D + ε := by
    have hx' : x ≤ D * (1 + ε) := by linarith
    calc log x ≤ log (D * (1 + ε)) := log_le_log hx hx'
      _ = log D + log (1 + ε) := log_mul hD.ne' (by linarith : (0 : ℝ) < 1 + ε).ne'
      _ ≤ log D + ε := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
        linarith
  have hlo : log D - 2 * ε ≤ log x := by
    have h1e : (0 : ℝ) < 1 - ε := by linarith
    have hq : (1 - ε) * D ≤ x := by linarith
    have hinv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
      rw [inv_eq_one_div, div_le_iff₀ h1e]
      nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
    have hl1 := one_sub_inv_le_log_of_pos h1e
    calc log D - 2 * ε ≤ log D + log (1 - ε) := by linarith
      _ = log ((1 - ε) * D) := by rw [log_mul h1e.ne' hD.ne']; ring
      _ ≤ log x := log_le_log (mul_pos h1e hD) hq
  rw [abs_le]; constructor <;> linarith

/-- The window arithmetic for `m_AP = 3`: with `D = M aᵈ`, `|z₀ − D| ≤ εD`, `R ≤ εD/18`,
`D·Lm ≤ 3R`: `X₀·Lm ≤ H` and `H ≤ X₀·ε` for `H = 2·3·R`, `X₀ = z₀ − 3R`. -/
theorem ap_window_width_bounds_three {D ε Lm z0 R : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hLm : 0 ≤ Lm) (hz : |z0 - D| ≤ ε * D) (hR0 : 0 ≤ R) (hR : R ≤ ε * D / 18)
    (hRL : D * Lm ≤ 3 * R) :
    (z0 - 3 * R) * Lm ≤ 2 * 3 * R ∧ 2 * 3 * R ≤ (z0 - 3 * R) * ε := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  constructor
  · have h1 : z0 * Lm ≤ (D + ε * D) * Lm := mul_le_mul_of_nonneg_right (by linarith) hLm
    have h2 : (D + ε * D) * Lm = (1 + ε) * (D * Lm) := by ring
    have h3 : (1 + ε) * (D * Lm) ≤ (1 + ε) * (3 * R) :=
      mul_le_mul_of_nonneg_left hRL (by linarith)
    have h4 : ε * R ≤ 1 / 100 * R := mul_le_mul_of_nonneg_right hε hR0
    nlinarith [mul_nonneg hR0 hLm]
  · have h4 : D / 2 ≤ z0 - 3 * R := by
      nlinarith [mul_nonneg hε0 hD.le]
    have h5 : D / 2 * ε ≤ (z0 - 3 * R) * ε := mul_le_mul_of_nonneg_right h4 hε0
    have h6 : 18 * R ≤ ε * D := by linarith
    nlinarith

/-- `3 ≤ Q_AP(y, u)` for `log y ≥ 10`, `u ≥ 1`. -/
theorem three_le_QAP {y u : ℕ} (hy0 : (0 : ℝ) < y) (hy : (10 : ℝ) ≤ log (y : ℝ))
    (hu : 1 ≤ u) : 3 ≤ QAP y u := by
  unfold QAP x1
  apply Nat.le_floor
  have hA : ((y ^ u : ℕ) : ℝ) = (y : ℝ) ^ u := by push_cast; ring
  rw [hA, rpow_def_of_pos (pow_pos hy0 u), rpow_def_of_pos hy0, ← exp_add, log_pow]
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h2 : (2 : ℝ) ≤ (u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu') (by linarith : (0 : ℝ) ≤ log (y : ℝ))]
  have h3 := add_one_le_exp ((u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16))
  push_cast
  linarith

/-- No `f ∈ F_bad(y,u)` divides `m` when `m ≤ y^{3/5}`. -/
theorem Fbad_not_dvd_of_le_rpow {N : ℝ} {y u m : ℕ} (hm0 : 0 < m)
    (hy : (m : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 5)) :
    ∀ f ∈ Fbad N y u, ¬ f ∣ m := by
  classical
  intro f hf hdvd
  have h1 := (Finset.mem_filter.1 hf).1
  rw [Finset.mem_Ioc] at h1
  have h2 : m ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := Nat.le_floor hy
  have h3 := Nat.le_of_dvd hm0 hdvd
  omega

/-- `3 ≤ y^{3/5}` and `3 ≤ y^{3/10}` for `log y ≥ 10`. -/
theorem three_le_rpow_of_ten_le_log {y : ℕ} (hy0 : (0 : ℝ) < y) (hy : (10 : ℝ) ≤ log (y : ℝ))
    (s : ℝ)
    (hs : 3 / 10 ≤ s) : (3 : ℝ) ≤ (y : ℝ) ^ s := by
  rw [rpow_def_of_pos hy0]
  have := add_one_le_exp (log (y : ℝ) * s)
  nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hs)]


/-! #### Parameter facts: `K_ξ`, `M ≤ 36 e^{30(ℓ+1)²} W`, and the geometry of a root `a ∈ R_{q₀}` -/

namespace Params

/-- `K_ξ ≥ 4 e^{29 (ln ln N)²}`. -/
theorem Kxi_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    4 * exp (29 * (log (log (P.N : ℝ))) ^ 2) ≤ (P.Kξ : ℝ) := by
  have hw := (expWin_bounds hP.Kξ_win).1
  obtain ⟨hL2a, hL2b⟩ := abs_le.1 hP.L2h_near
  have hll := hL.loglog
  set ℓ := log (log (P.N : ℝ)) with hℓ
  have hL100 : ℓ - 1 ≤ (P.L2h : ℝ) := by linarith
  have hsq : 29 * ℓ ^ 2 + 100 ≤ 30 * (P.L2h : ℝ) ^ 2 := by
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ ℓ - 1) hL100,
      mul_nonneg (sub_nonneg.2 hll) (by linarith : (0 : ℝ) ≤ ℓ)]
  have h1 : exp (29 * ℓ ^ 2 + 100) ≤ exp (30 * (P.L2h : ℝ) ^ 2) := exp_le_exp.2 hsq
  rw [exp_add] at h1
  have h2 : (101 : ℝ) ≤ exp 100 := by linarith [add_one_le_exp (100 : ℝ)]
  have h3 := exp_pos (29 * ℓ ^ 2)
  have h4 : exp (29 * ℓ ^ 2) * 101 ≤ exp (29 * ℓ ^ 2) * exp 100 :=
    mul_le_mul_of_nonneg_left h2 h3.le
  have h5 : 1 ≤ exp (29 * ℓ ^ 2) := one_le_exp (by positivity)
  linarith

/-- `M ≤ 36 e^{30(ln ln N + 1)²} W` (from `W = ⌊M/(6K_ξ)⌋`, `W ≥ 1`, `K_ξ ≤ 3e^{30(ℓ+1)²}`). -/
theorem M_le_W {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.M : ℝ) ≤ 36 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) * P.W := by
  have hK := Kξ_le hP hL
  have hKg := Kxi_ge hP hL
  have hW1 := W_ge hP hL
  have hE1 : (1 : ℝ) ≤ exp (29 * (log (log (P.N : ℝ))) ^ 2) := one_le_exp (by positivity)
  have hKpos : (0 : ℝ) < P.Kξ := by linarith
  have hKnat : 0 < 6 * P.Kξ := by
    have : 0 < P.Kξ := by exact_mod_cast hKpos
    omega
  have hdiv := nat_div_gt P.M (6 * P.Kξ) hKnat
  have hWe : ((P.M / (6 * P.Kξ) : ℕ) : ℝ) = (P.W : ℝ) := rfl
  rw [hWe] at hdiv
  have h6 : (0 : ℝ) < ((6 * P.Kξ : ℕ) : ℝ) := by exact_mod_cast hKnat
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h6] at hdiv
  obtain ⟨hm8, -, -, -⟩ := m_facts hP hL
  have hW1' : (1 : ℝ) ≤ P.W := le_trans (one_le_exp (by linarith)) hW1
  push_cast at hdiv
  have h7 : ((P.W : ℝ) + 1) * (6 * P.Kξ) ≤ (2 * P.W) * (6 * P.Kξ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : (2 * (P.W : ℝ)) * (6 * P.Kξ) ≤
      (2 * P.W) * (6 * (3 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h7, h8, hdiv]

/-- Geometry of a root `a = (a, b) ∈ R_{q₀}`: `b > 0`, `3b ≤ a`, `a ≥ 750`, `gcd(a, b) = 1`,
`a ≤ e^{Λ_{2/3}/4}`, and `y ≤ Q₀ ⇒ y ≤ a²`. -/
theorem root_geom {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ q₀ : ℕ}
    (hq : q₀ ∈ P.goodRootPrimes g₀ g₁) {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q₀) :
    0 < w.2 ∧ 3 * w.2 ≤ w.1 ∧ 750 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 ∧
      (w.1 : ℝ) ≤ exp (Lambda23 (P.N : ℝ) / 4) ∧
      (∀ y : ℕ, 1 ≤ y → y ≤ P.Q0 → (y : ℝ) ≤ (w.1 : ℝ) ^ 2) := by
  obtain ⟨hB, hg, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hq2
  obtain ⟨h1, h2, h3, h4⟩ := box_facts hB
  obtain ⟨ha0, ha', hla1, hla2⟩ := a_log hP hL hBq hq2 hB
  obtain ⟨hQ160, hQ1, hQ2⟩ := Q0_facts hP hL
  obtain ⟨hm8, e2, e1, hmU⟩ := m_facts hP hL
  have hl := hL.lam
  have hU := hL.U
  have hl3m : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]
    nlinarith [mul_nonneg (sub_nonneg.2 hU) (by linarith : (0 : ℝ) ≤ Lambda13 (P.N : ℝ))]
  have hbpos : (0 : ℝ) < w.2 := by linarith
  have hb : 0 < w.2 := by exact_mod_cast hbpos
  have h3b : (3 : ℝ) * w.2 ≤ w.1 := by linarith
  have h750 : (750 : ℝ) ≤ w.1 := by linarith
  refine ⟨hb, by exact_mod_cast h3b, by exact_mod_cast h750, hg, ?_, ?_⟩
  · exact (log_le_iff_le_exp ha0).1 (by linarith)
  · intro y hy1 hyQ
    have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    have hy0 : (0 : ℝ) < y := by linarith
    have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
    have hly : log (y : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hy0 hyQ'
    have h2a : log ((w.1 : ℝ) ^ 2) = 2 * log (w.1 : ℝ) := by rw [log_pow]; norm_num
    have hlogle : log (y : ℝ) ≤ log ((w.1 : ℝ) ^ 2) := by rw [h2a]; linarith
    exact (log_le_log_iff hy0 (pow_pos ha0 2)).1 hlogle

end Params

/-- `|4u(ln y − κ₀) − ln(M a^d)| ≤ 1/2` at a root (the sharp form of `root_point`). -/
theorem PolyCtx.root_half (C : PolyCtx) {q₀ : ℕ} {w : ℤ × ℤ} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁)
    (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    |4 * ((C.tuned0 w).1 : ℝ) * (log ((C.tuned0 w).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 1 / 2 := by
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  have hT := Params.root_case hP hL hq1 hq2 hB
  have key : |4 * ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).1 : ℝ) *
      (log ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 1 / 2 := by
    have := hT.2.2.2.2.2.2.2.1
    push_cast at this
    linarith
  exact key

/-- `|4u(ln y − κ₀) − ln z₀| ≤ 2` at a root, for `z₀` within `e^{−29(ln ln N)²}` of `M a^d`. -/
theorem PolyCtx.ap_pt (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 : ℕ} (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)) :
    |4 * ((C.tuned0 w).1 : ℝ) * (log ((C.tuned0 w).2 : ℝ) - κ0) - log (z0 : ℝ)| ≤ 2 := by
  obtain ⟨-, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hhalf := C.root_half hP hL hq hw
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 10000 :=
    exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  have hclose := abs_log_sub_log_le_of_abs_sub_le hD hε0 (by linarith) hz
  obtain ⟨h1a, h1b⟩ := abs_le.1 hhalf
  obtain ⟨h2a, h2b⟩ := abs_le.1 hclose
  rw [abs_le]
  constructor <;> linarith


/-! #### The box `[−W₀, W₀]^{d+1}` for the identity shift: parameters and window bounds -/

/-- For the identity shift, `‖v‖_∞ ≤ W₀` on the box. -/
theorem PolyCtx.linf_id_le (C : PolyCtx) (W₀ : ℕ) :
    ∀ v ∈ boxZ C.d W₀, C.linf (v : C.Vec) ≤ W₀ := by
  intro v hv
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  have := (Fintype.mem_piFinset.1 hv) i
  rw [Finset.mem_Icc] at this
  omega

/-- `R_n` as a real sum, for `a > 0`, `b = −β < 0`. -/
theorem cast_boxRn₀_neg (n : ℕ) {a β : ℤ} (ha : 0 < a) (hβ : 0 < β) (W₀ : ℕ) :
    ((boxRn₀ n a (-β) W₀ : ℕ) : ℝ) =
      (W₀ : ℝ) * ∑ i ∈ Finset.range (n + 1), (a : ℝ) ^ i * (β : ℝ) ^ (n - i) := by
  unfold boxRn
  rw [Nat.cast_mul, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (0 : ℤ) ≤ |a| ^ i * |-β| ^ (n - i) := by positivity
  have h1 : (((|a| ^ i * |-β| ^ (n - i)).toNat : ℕ) : ℝ) =
      ((|a| ^ i * |-β| ^ (n - i) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h0]
  rw [h1, abs_of_pos ha, abs_neg, abs_of_pos hβ, Int.cast_mul, Int.cast_pow, Int.cast_pow]

/-- `W₀ aⁿ ≤ R_n ≤ (3/2) W₀ aⁿ` for `3β ≤ a`. -/
theorem boxRn₀_neg_bounds (n : ℕ) {a β : ℤ} (ha : 0 < a) (hβ : 0 < β) (h3 : 3 * β ≤ a)
    (W₀ : ℕ) :
    (W₀ : ℝ) * (a : ℝ) ^ n ≤ (boxRn₀ n a (-β) W₀ : ℝ) ∧
      (boxRn₀ n a (-β) W₀ : ℝ) ≤ (W₀ : ℝ) * (3 / 2 * (a : ℝ) ^ n) := by
  rw [cast_boxRn₀_neg n ha hβ W₀]
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
  have hβ0 : (0 : ℝ) ≤ β := by exact_mod_cast hβ.le
  have h3' : 3 * (β : ℝ) ≤ a := by exact_mod_cast h3
  have hW0 : (0 : ℝ) ≤ W₀ := Nat.cast_nonneg _
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hW0
    have := Finset.single_le_sum (f := fun i => (a : ℝ) ^ i * (β : ℝ) ^ (n - i))
      (fun i _ => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hβ0 _))
      (Finset.mem_range.2 (Nat.lt_succ_self n))
    simpa using this
  · exact mul_le_mul_of_nonneg_left (sum_pow_mul_pow_sub_le ha0 hβ0 h3' n) hW0

/-- Deviation of `f_{c̃}(a, b)` from `M aᵈ` on the core: `|f − M aᵈ| ≤ (5 + 6W) aᵈ` for `3b ≤ a`. -/
theorem PolyCtx.f_dev_le (C : PolyCtx) (hHyp : C.Hyp) {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a)
    {c : C.Vec} (hc : 4 * C.l1 c ≤ C.P.W) :
    |(C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤ (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h3' : 3 * (b : ℝ) ≤ a := by exact_mod_cast h3
  have hA0 : (0 : ℝ) < a := by linarith
  have hbA : (b : ℝ) ≤ a := by linarith
  have hnn : ∀ i : ℕ, 0 ≤ (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) := fun i =>
    mul_nonneg (pow_nonneg hA0.le _) (pow_nonneg hb0.le _)
  have hle : ∀ i : ℕ, i ≤ C.d → (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) ≤ (a : ℝ) ^ C.d := by
    intro i hi
    calc (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) ≤ (a : ℝ) ^ i * (a : ℝ) ^ (C.d - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hbA _) (pow_nonneg hA0.le _)
      _ = (a : ℝ) ^ C.d := by rw [← pow_add]; congr 1; omega
  have hW0 : (0 : ℝ) ≤ C.P.W := Nat.cast_nonneg _
  have hterm : ∀ i : Fin (C.d + 1),
      |(C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)| ≤
        2 + 3 * |(c i : ℝ)| + (3 * (C.P.W : ℝ) + 1) := by
    intro i
    have hc1 := le_abs_self (c i : ℝ)
    have hc2 := neg_abs_le (c i : ℝ)
    by_cases hi : (i : ℕ) < C.d
    · have hne : ¬ ((i : ℕ) = C.d) := Nat.ne_of_lt hi
      have hcf : C.coeff c i = (C.hbar i : ℤ) + 3 * c i := by
        unfold PolyCtx.coeff PolyCtx.cbar; rw [ite_eq_left hi]
      have hh : C.hbar i ≤ 2 := by have := hHyp.2.2.1 i; omega
      have hh' : ((C.hbar i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hh
      have hh0 : (0 : ℝ) ≤ ((C.hbar i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [hcf, ite_eq_right hne, sub_zero]
      push_cast
      rw [abs_le]; constructor <;> linarith
    · have heq : (i : ℕ) = C.d := by have := i.2; omega
      have hcf : C.coeff c i = (C.P.M : ℤ) + 3 * C.P.W + 1 + 3 * c i := by
        unfold PolyCtx.coeff PolyCtx.cbar; rw [ite_eq_right hi]
      rw [hcf, ite_eq_left heq]
      push_cast
      rw [abs_le]; constructor <;> linarith
  have hsum : (C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d =
      ∑ i : Fin (C.d + 1), ((C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) := by
    have h1 : (C.f c a b : ℝ) =
        ∑ i : Fin (C.d + 1), (C.coeff c i : ℝ) *
          ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) := by
      unfold PolyCtx.f
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin (C.d + 1), (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) = (C.P.M : ℝ) * (a : ℝ) ^ C.d := by
      rw [Finset.sum_eq_single (Fin.last C.d)]
      · simp
      · intro i _ hi
        have : (i : ℕ) ≠ C.d := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : ∑ i : Fin (C.d + 1), (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)) ≤
      3 / 2 * (a : ℝ) ^ C.d := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i)) (C.d + 1)]
    exact sum_pow_mul_pow_sub_le hA0.le hb0.le h3' C.d
  have hl1 : ∑ i : Fin (C.d + 1), |(c i : ℝ)| = (C.l1 c : ℝ) := by
    have e : ∀ i : Fin (C.d + 1), |(c i : ℝ)| = (((c i).natAbs : ℕ) : ℝ) := fun i => by
      rw [Nat.cast_natAbs, Int.cast_abs]
    unfold PolyCtx.l1
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => e i
  have hl1' : (C.l1 c : ℝ) ≤ C.P.W / 4 := by
    have : (4 : ℝ) * C.l1 c ≤ C.P.W := by exact_mod_cast hc
    linarith
  have hAd : 0 ≤ (a : ℝ) ^ C.d := pow_nonneg hA0.le _
  calc ∑ i : Fin (C.d + 1), |((C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)))|
      ≤ ∑ i : Fin (C.d + 1), ((3 * (C.P.W : ℝ) + 3) *
          ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) + (3 * (a : ℝ) ^ C.d) * |(c i : ℝ)|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hnn i)]
        have h1 := mul_le_mul_of_nonneg_right (hterm i) (hnn i)
        have h2 : |(c i : ℝ)| * ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) ≤
            |(c i : ℝ)| * (a : ℝ) ^ C.d :=
          mul_le_mul_of_nonneg_left (hle i (Nat.lt_succ_iff.1 i.2)) (abs_nonneg _)
        nlinarith [h1, h2]
    _ = (3 * (C.P.W : ℝ) + 3) *
          ∑ i : Fin (C.d + 1), (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)) +
        (3 * (a : ℝ) ^ C.d) * ∑ i : Fin (C.d + 1), |(c i : ℝ)| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d := by
        rw [hl1]
        have h1 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 3 * C.P.W + 3 by linarith)
        have h2 := mul_le_mul_of_nonneg_left hl1' (show (0 : ℝ) ≤ 3 * (a : ℝ) ^ C.d by linarith)
        nlinarith [mul_nonneg hW0 hAd]

/-- On the core, `z₀ := f_{c̃}(a, b) ∈ ℕ` is within `e^{−29(ln ln N)²}` of `M aᵈ`. -/
theorem PolyCtx.core_z0 (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hHyp : C.Hyp)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) {c : C.Vec} (hc : c ∈ C.Bcore) :
    ∃ z0 : ℕ, (z0 : ℤ) = C.f c a b ∧
      |(z0 : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤
        exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) := by
  classical
  have hc4 : 4 * C.l1 c ≤ C.P.W := (Finset.mem_filter.1 hc).2
  have hdev := C.f_dev_le hHyp hb h3 hc4
  have hKg := Params.Kxi_ge hP hL
  have hll := hL.loglog
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  have hWK : C.P.W * (6 * C.P.Kξ) ≤ C.P.M := by unfold Params.W; exact Nat.div_mul_le_self _ _
  have hWK' : (C.P.W : ℝ) * (6 * C.P.Kξ) ≤ C.P.M := by exact_mod_cast hWK
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by linarith)) (Params.W_ge hP hL)
  have hA0 : (0 : ℝ) < a := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    have h3' : 3 * (b : ℝ) ≤ a := by exact_mod_cast h3
    linarith
  obtain ⟨-, hM2, hM0⟩ := Params.M_log hP hL
  have hMpos : (0 : ℝ) < C.P.M := by linarith
  have hD : 0 < (C.P.M : ℝ) * (a : ℝ) ^ C.d := mul_pos hMpos (pow_pos hA0 _)
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
  have hε0 := exp_pos (-29 * C.P.llN ^ 2)
  have hεE : exp (-29 * C.P.llN ^ 2) * exp (29 * (log (log (C.P.N : ℝ))) ^ 2) = 1 := by
    rw [← exp_add, hllN, show -29 * (log (log (C.P.N : ℝ))) ^ 2 +
      29 * (log (log (C.P.N : ℝ))) ^ 2 = 0 by ring, exp_zero]
  -- `ε M ≥ 24 W`
  have hεM : 24 * (C.P.W : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * C.P.M := by
    have h1 : 24 * (C.P.W : ℝ) * exp (29 * (log (log (C.P.N : ℝ))) ^ 2) ≤ C.P.M := by
      nlinarith [mul_le_mul_of_nonneg_left hKg (show (0 : ℝ) ≤ 6 * C.P.W by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    have h3' : exp (-29 * C.P.llN ^ 2) * (24 * (C.P.W : ℝ) *
        exp (29 * (log (log (C.P.N : ℝ))) ^ 2)) = 24 * C.P.W := by
      calc _ = 24 * (C.P.W : ℝ) * (exp (-29 * C.P.llN ^ 2) *
            exp (29 * (log (log (C.P.N : ℝ))) ^ 2)) := by ring
        _ = 24 * C.P.W := by rw [hεE]; ring
    linarith
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ C.d := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hbound : |(C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) := by
    refine hdev.trans ?_
    have hAd : 0 ≤ (a : ℝ) ^ C.d := pow_nonneg hA0.le _
    have h1 : (5 + 6 * (C.P.W : ℝ)) ≤ exp (-29 * C.P.llN ^ 2) * C.P.M := by linarith
    calc (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d
        ≤ (exp (-29 * C.P.llN ^ 2) * C.P.M) * (a : ℝ) ^ C.d :=
          mul_le_mul_of_nonneg_right h1 hAd
      _ = _ := by ring
  have hf0 : 0 ≤ C.f c a b := by
    have h1 := (abs_le.1 hbound).1
    have h2 : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) ≤
        1 / 10000 * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) :=
      mul_le_mul_of_nonneg_right hε hD.le
    have : (0 : ℝ) ≤ (C.f c a b : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨(C.f c a b).toNat, Int.toNat_of_nonneg hf0, ?_⟩
  have hcast : (((C.f c a b).toNat : ℕ) : ℝ) = (C.f c a b : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hf0]
  rw [hcast]
  exact hbound


/-- **Box parameters for the identity shift** (`n = d`, `sh = id`, `m_AP = 3`;
PDF p. 37): `W₀ ≈ e^{−32(ln ln N)²} W/((d+1)Λ₀)`, `Δ = W₀`,
`R_min = ⌊e^{−32(ln ln N)²} W₀ aᵈ⌋`; `BoxGeom` holds and every `R ∈ [R_min, R_n]` has
`R ≤ e^{−29(ln ln N)²} M aᵈ/18` and `M aᵈ L_N(1/3, −1/5) ≤ 3R`. -/
theorem PolyCtx.dirId_exists (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) (hg : Int.gcd a b = 1) (ha750 : 750 ≤ a)
    (hae : (a : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4)) :
    ∃ W₀ Rmin : ℕ, C.BoxGeom C.P.d a (-b) W₀ Rmin W₀ (fun v => v) ∧
      ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.P.d a (-b) W₀ →
        (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d) / 18 ∧
        (C.P.M : ℝ) * (a : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R := by
  classical
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  have hW := Params.W_ge hP hL
  have hMW := Params.M_le_W hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hUl : Ups (C.P.N : ℝ) * log (log (C.P.N : ℝ)) = Lambda13 (C.P.N : ℝ) :=
    Ups_mul_loglog hL.one_lt_log
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  have hLm : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
  have hL52 : L13 C.P.N (-5 / 2) = exp (-5 / 2 * Lambda13 (C.P.N : ℝ)) := rfl
  have hWM : (C.P.W : ℝ) ≤ C.P.M := by
    have : C.P.W ≤ C.P.M := by unfold Params.W; exact Nat.div_le_self _ _
    exact_mod_cast this
  set m := Lambda23 (C.P.N : ℝ) with hmdef
  set l3 := Lambda13 (C.P.N : ℝ) with hl3def
  set ℓ := log (log (C.P.N : ℝ)) with hℓdef
  set U := Ups (C.P.N : ℝ) with hUdef
  -- scales
  have hl3m : 10 ^ 6 * l3 ≤ m := by
    rw [e2]; nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ l3)]
  have hsq : (10 : ℝ) ^ 4 ≤ (ℓ + 1) ^ 2 := by
    nlinarith only [mul_nonneg (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 - 100)
      (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 + 100)]
  have hl9 : (10 : ℝ) ^ 9 ≤ l3 := by linarith only [hlll, hsq]
  have hℓ1 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith only [hll]
  have hℓ2 : ℓ ^ 2 ≤ l3 / 10 ^ 5 := by linarith only [hlll, hℓ1]
  have hℓ2m : 32 * ℓ ^ 2 ≤ m := by linarith only [hℓ2, hl3m, hl9]
  have hUl3 : U ≤ l3 := by
    nlinarith only [hUl, hll, hU,
      mul_nonneg (sub_nonneg.2 hll) (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hdl : (C.P.d : ℝ) + 1 ≤ l3 := by linarith only [hd2, hUl3, hU]
  have hdm : (C.P.d : ℝ) + 1 ≤ m := by linarith only [hdl, hl3m, hl9]
  have hd1pos : 1 ≤ C.P.d := by
    have : (1 : ℝ) ≤ C.P.d := by linarith only [hd1, hU]
    exact_mod_cast this
  have hΛ0 : (C.P.Λ0 : ℝ) ≤ 34 * l3 := by
    have h1 : ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) < 32 * (C.P.Λ13h : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 32 * C.P.Λ13h by
        have : (0 : ℝ) ≤ 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
        exact_mod_cast this)
      exact_mod_cast this
    have h2 : (C.P.Λ0 : ℝ) = ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) := rfl
    rw [h2]; linarith only [h1, hΛa, hΛb, hl]
  have hΛ0pos : 1 ≤ C.P.Λ0 := by
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    have : 0 < ⌈32 * C.P.Λ13h⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
      exact_mod_cast this)
    omega
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((C.P.d : ℝ) + 1) * C.P.Λ0 := ⟨_, rfl⟩
  have hΛ0r : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0pos
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    have h1 : (1 : ℝ) ≤ (C.P.d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) C.P.d]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hΛ0r), h1, hΛ0r]
  have hTpos : 0 < T := by linarith only [hT1]
  have hTne : T ≠ 0 := hTpos.ne'
  have hTle : T ≤ 34 * exp (l3 / 20) := by
    have h1 := sq_le_exp_div_20 (show (10 : ℝ) ^ 4 ≤ l3 by linarith only [hl9])
    have h2 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ l3 * (34 * l3) :=
      mul_le_mul hdl hΛ0 (Nat.cast_nonneg _) (by linarith only [hl9])
    rw [hTdef]
    have h3 : l3 * (34 * l3) = 34 * l3 ^ 2 := by ring
    linarith only [h1, h2, h3]
  -- `V = W e^{−32ℓ²}/T`, `W₀ = ⌊V⌋`
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have he32 : exp (-32 * ℓ ^ 2) ≤ 1 / 8 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hll) (by norm_num)
  have he32pos : 0 < exp (-32 * ℓ ^ 2) := exp_pos _
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) / T := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hVdef]; exact div_nonneg (mul_nonneg hWpos.le he32pos.le) hTpos.le
  have hVT : V * T = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := (eq_div_iff hTne).1 hVdef
  have hV7 : exp (7 * m) ≤ V := by
    refine le_of_mul_le_mul_right ?_ hTpos
    rw [hVT]
    have h1 : exp (7 * m) * T ≤ exp (7 * m + 33 + l3 / 20) := by
      have h34 : 34 * exp (l3 / 20) ≤ exp 33 * exp (l3 / 20) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (33 : ℝ)]) (exp_pos _).le
      calc exp (7 * m) * T ≤ exp (7 * m) * (34 * exp (l3 / 20)) :=
            mul_le_mul_of_nonneg_left hTle (exp_pos _).le
        _ ≤ exp (7 * m) * (exp 33 * exp (l3 / 20)) :=
            mul_le_mul_of_nonneg_left h34 (exp_pos _).le
        _ = exp (7 * m + 33 + l3 / 20) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (7 * m + 33 + l3 / 20) ≤ exp (7.995 * m) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hl3m, hℓ2, hl9])
    have h3 : exp (7.995 * m) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_right hW he32pos.le
    linarith only [h1, h2, h3]
  have hexp7 : 7 * m + 1 ≤ exp (7 * m) := add_one_le_exp (7 * m)
  have hV2 : 2 ≤ V := by linarith only [hV7, hexp7, hm8]
  obtain ⟨W₀, hW₀def⟩ : ∃ W₀ : ℕ, W₀ = ⌊V⌋₊ := ⟨_, rfl⟩
  have hW₀le : (W₀ : ℝ) ≤ V := by rw [hW₀def]; exact Nat.floor_le hV0
  have hW₀gt : V < (W₀ : ℝ) + 1 := by rw [hW₀def]; exact Nat.lt_floor_add_one V
  have hW₀ge : V / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀gt, hV2]
  have hW₀7 : exp (7 * m) / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀ge, hV7]
  have hW₀pos : (0 : ℝ) < W₀ := by linarith only [hW₀ge, hV2]
  have hW₀1 : 1 ≤ W₀ := by
    have : (1 : ℝ) ≤ W₀ := by linarith only [hW₀ge, hV2]
    exact_mod_cast this
  have hW₀up : (W₀ : ℝ) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := by
    refine hW₀le.trans ?_
    rw [hVdef]
    exact div_le_self (mul_nonneg hWpos.le he32pos.le) hT1
  -- the point `a`
  have ha0 : (0 : ℝ) < a := by
    have : (0 : ℤ) < a := by omega
    exact_mod_cast this
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ C.P.d := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hAdnn : (0 : ℝ) ≤ (a : ℝ) ^ C.P.d := by linarith only [hAd1]
  have hmax : max |a| |-b| = a := by
    rw [abs_of_pos (by omega : (0 : ℤ) < a), abs_neg, abs_of_pos hb]
    exact max_eq_left (by omega)
  have hexpm : m + 1 ≤ exp m := add_one_le_exp m
  have hd_exp : (C.P.d : ℝ) + 1 ≤ exp m := by linarith only [hexpm, hdm]
  have ha_exp : (a : ℝ) ≤ exp m := hae.trans (exp_le_exp.2 (by linarith only [hm8]))
  have hda : 4 * (C.P.d : ℝ) * a ≤ V / 2 := by
    have h1 : (C.P.d : ℝ) ≤ exp m := by linarith only [hd_exp]
    have h3 : 4 * (C.P.d : ℝ) * a ≤ 4 * (exp m * exp m) := by
      have := mul_le_mul h1 ha_exp ha0.le (exp_pos _).le
      linarith only [this]
    have h4 : 4 * (exp m * exp m) * 2 ≤ exp (7 * m) := by
      have e1' : exp (7 * m) = exp m * exp m * exp (5 * m) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have e2' : 8 ≤ exp (5 * m) := by have := add_one_le_exp (5 * m); linarith only [this, hm8]
      rw [e1']
      linarith only [mul_le_mul_of_nonneg_left e2' (mul_pos (exp_pos m) (exp_pos m)).le]
    linarith only [h3, h4, hV7]
  -- bounds on `R_n`
  obtain ⟨hRn1, hRn2⟩ := boxRn₀_neg_bounds C.P.d (by omega : (0 : ℤ) < a) hb h3 W₀
  -- `x = e^{−32ℓ²} W₀ aᵈ`, `R_min = ⌊x⌋`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = exp (-32 * ℓ ^ 2) * W₀ * (a : ℝ) ^ C.P.d := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]; exact mul_nonneg (mul_nonneg he32pos.le hW₀pos.le) hAdnn
  obtain ⟨Rmin, hRmindef⟩ : ∃ Rmin : ℕ, Rmin = ⌊x⌋₊ := ⟨_, rfl⟩
  have hRle : (Rmin : ℝ) ≤ x := by rw [hRmindef]; exact Nat.floor_le hx0
  have hRgt : x < (Rmin : ℝ) + 1 := by rw [hRmindef]; exact Nat.lt_floor_add_one x
  have hxW : 2 ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) := by
    have h1 : exp (-m) * (exp (7 * m) / 2) ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) :=
      mul_le_mul (exp_le_exp.2 (by linarith only [hℓ2m])) hW₀7 (by positivity) (exp_pos _).le
    have h2 : exp (-m) * exp (7 * m) = exp (6 * m) := by
      rw [← exp_add]; congr 1; ring
    have h3 := add_one_le_exp (6 * m)
    linarith only [h1, h2, h3, hl3m, hl9]
  have hx2 : 2 ≤ x := by
    rw [hxdef]
    linarith only [mul_le_mul hxW hAd1 zero_le_one
      (by linarith only [hxW] : (0 : ℝ) ≤ exp (-32 * ℓ ^ 2) * W₀)]
  have hxle : x ≤ (W₀ : ℝ) * (a : ℝ) ^ C.P.d := by
    rw [hxdef]
    have h1 : exp (-32 * ℓ ^ 2) ≤ 1 := by linarith only [he32]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hW₀pos.le hAdnn)]
  have hRmin1 : 1 ≤ Rmin := by
    rw [hRmindef]; exact Nat.le_floor (by push_cast; linarith only [hx2])
  have hRminRn : Rmin ≤ boxRn₀ C.P.d a (-b) W₀ := by
    have : (Rmin : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := by linarith only [hRle, hxle, hRn1]
    exact_mod_cast this
  have h4da : 4 * (C.P.d : ℤ) * max |a| |-b| ≤ (W₀ : ℤ) := by
    rw [hmax]
    have : 4 * (C.P.d : ℝ) * a ≤ W₀ := by linarith only [hda, hW₀ge]
    exact_mod_cast this
  -- the errors
  have hη : boxEta C.P.d a (-b) W₀ ≤ 2 * exp (-3 * m) := by
    unfold boxEta
    rw [hmax, div_le_iff₀ hW₀pos]
    have h9 : (9 : ℝ) ≤ exp m := by linarith only [hexpm, hm8]
    have h1' : (C.P.d : ℝ) ≤ exp m := by linarith only [hd_exp]
    have hA : 9 * (C.P.d : ℝ) ≤ exp m * exp m :=
      mul_le_mul h9 h1' (Nat.cast_nonneg _) (exp_pos m).le
    have hB : 9 * (C.P.d : ℝ) * ((C.P.d : ℝ) + 1) ≤ exp m * exp m * exp m :=
      mul_le_mul hA hd_exp (by positivity) (by positivity)
    have hC : 9 * (C.P.d : ℝ) * ((C.P.d : ℝ) + 1) * a ≤ exp m * exp m * exp m * exp m :=
      mul_le_mul hB ha_exp ha0.le (by positivity)
    have hexp4 : exp m * exp m * exp m * exp m = exp (-3 * m) * exp (7 * m) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linarith only [hC, hexp4, mul_le_mul_of_nonneg_left hW₀7 (exp_pos (-3 * m)).le]
  have hρ : boxRho C.P.d a (-b) W₀ Rmin ≤ exp (-32 * ℓ ^ 2) + exp (-7 * m) := by
    unfold boxRho
    rw [hmax, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hW₀pos) (pow_pos ha0 _))]
    have h2W : exp (7 * m) ≤ 2 * (W₀ : ℝ) := by linarith only [hW₀7]
    have h1 : exp (7 * m) ≤ 2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d := by
      linarith only [h2W, mul_le_mul_of_nonneg_left hAd1
        (by linarith only [hW₀pos] : (0 : ℝ) ≤ 2 * (W₀ : ℝ))]
    have hone : 1 ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d) := by
      calc (1 : ℝ) = exp (-7 * m) * exp (7 * m) := by
            rw [← exp_add, show -7 * m + 7 * m = 0 by ring, exp_zero]
        _ ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d) :=
            mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [hxdef] at hRle
    linarith only [hRle, hone]
  have h12 : 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
    have h1 : 12 * exp (-3 * m) ≤ exp 12 * exp (-3 * m) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (12 : ℝ)]) (exp_pos _).le
    have h2 : exp 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hℓ2, hl3m, hl9])
    linarith only [h1, h2]
  have h7m : exp (-7 * m) ≤ exp (-3 * m) := exp_le_exp.2 (by linarith only [hm8])
  have h30 : 2 * exp (-32 * ℓ ^ 2) ≤ exp (-30 * ℓ ^ 2) := by
    have e1' : exp (-30 * ℓ ^ 2) = exp (2 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have e2' : 2 ≤ exp (2 * ℓ ^ 2) := by
      have := add_one_le_exp (2 * ℓ ^ 2); nlinarith only [this, hll, hsq]
    rw [e1']
    linarith only [mul_le_mul_of_nonneg_right e2' he32pos.le]
  -- `BoxGeom`
  have hbox : C.BoxGeom C.P.d a (-b) W₀ Rmin W₀ (fun v => v) := by
    unfold PolyCtx.BoxGeom
    refine ⟨hd1pos, by omega, by omega, ?_, h4da, hRmin1, hRminRn, ?_, ?_, ?_⟩
    · rw [Int.gcd_neg]; exact hg
    · unfold PolyCtx.BoxOK
      refine ⟨C.linf_id_le W₀, hW₀1, ?_, ?_⟩
      · have : (8 : ℝ) * W₀ ≤ C.P.W := by
          linarith only [hW₀up, mul_le_mul_of_nonneg_left he32 hWpos.le]
        exact_mod_cast this
      · rw [hllN, div_le_iff₀ hWpos, ← hTdef]
        have h1 : T * (W₀ : ℝ) ≤ T * V := mul_le_mul_of_nonneg_left hW₀le hTpos.le
        have h2 : exp (-32 * ℓ ^ 2) ≤ exp (-31 * ℓ ^ 2) :=
          exp_le_exp.2 (by nlinarith only [sq_nonneg ℓ])
        have h3 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-31 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hWpos.le
        linarith only [h1, h3, hVT]
    · rw [hllN]
      linarith only [hη, hρ, h12, h7m, h30, he32pos]
    · rw [hL52]
      have h1 : 2 * exp (-3 * m) ≤ exp (1 + -3 * m) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
      have h2 : exp (1 + -3 * m) ≤ exp (-5 / 2 * l3) :=
        exp_le_exp.2 (by linarith only [hl3m, hl9])
      linarith only [h1, h2, hη]
  refine ⟨W₀, Rmin, hbox, ?_⟩
  intro R hR1 hR2
  have hRR : (R : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := by exact_mod_cast hR2
  have hRge : (Rmin : ℝ) ≤ R := by exact_mod_cast hR1
  have hMpos : (0 : ℝ) < C.P.M := by linarith only [hWM, hWpos]
  refine ⟨?_, ?_⟩
  · -- the upper bound
    rw [hllN]
    have h32 : exp (-32 * ℓ ^ 2) = exp (-29 * ℓ ^ 2) * exp (-3 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3s : exp (-3 * ℓ ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
    have hε0 := exp_pos (-29 * ℓ ^ 2)
    have hp0 : 0 ≤ exp (-29 * ℓ ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d) :=
      mul_nonneg hε0.le (mul_nonneg hMpos.le hAdnn)
    have h1 : (R : ℝ) ≤ ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) :=
      calc (R : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := hRR
        _ ≤ (W₀ : ℝ) * (3 / 2 * (a : ℝ) ^ C.P.d) := hRn2
        _ ≤ ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) :=
          mul_le_mul_of_nonneg_right (hW₀up.trans (mul_le_mul_of_nonneg_right hWM he32pos.le))
            (by linarith only [hAdnn])
    have h2 : ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) =
        (3 / 2 * exp (-3 * ℓ ^ 2)) * (exp (-29 * ℓ ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d)) := by
      rw [h32]; ring
    have h4 : 3 / 2 * exp (-3 * ℓ ^ 2) ≤ 1 / 18 := by linarith only [h3s]
    have h5 := mul_le_mul_of_nonneg_right h4 hp0
    linarith only [h1, h2, h5]
  · -- the lower bound
    rw [hLm]
    have hLm0 : 0 ≤ exp (-1 / 5 * l3) := (exp_pos _).le
    have hexpC : 144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3) ≤ exp (-64 * ℓ ^ 2) := by
      have h4896 : (4896 : ℝ) ≤ exp 4895 := by linarith only [add_one_le_exp (4895 : ℝ)]
      have hE1 := exp_pos (30 * (ℓ + 1) ^ 2)
      have hE2 := exp_pos (l3 / 20)
      calc 144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3)
          ≤ 144 * exp (30 * (ℓ + 1) ^ 2) * (34 * exp (l3 / 20)) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle (by positivity)) hLm0
        _ = 4896 * exp (30 * (ℓ + 1) ^ 2) * exp (l3 / 20) * exp (-1 / 5 * l3) := by ring
        _ ≤ exp 4895 * exp (30 * (ℓ + 1) ^ 2) * exp (l3 / 20) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4896 hE1.le) hE2.le) hLm0
        _ = exp (4895 + 30 * (ℓ + 1) ^ 2 + l3 / 20 + -1 / 5 * l3) := by
            rw [exp_add, exp_add, exp_add]
        _ ≤ exp (-64 * ℓ ^ 2) :=
            exp_le_exp.2 (by nlinarith only [hℓ2, hl9, hll, sq_nonneg (ℓ - 1)])
    have hW2 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ 2 * T * W₀ := by
      rw [← hVT]
      linarith only [mul_le_mul_of_nonneg_right
        (show V ≤ 2 * (W₀ : ℝ) by linarith only [hW₀ge]) hTpos.le]
    have hee : exp (-32 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) = exp (-64 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have hA' : 2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)) ≤ exp (-32 * ℓ ^ 2) * W₀ := by
      refine le_of_mul_le_mul_left (a := 2 * T) ?_ (by linarith only [hTpos])
      calc 2 * T * (2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)))
          = 4 * T * (C.P.M : ℝ) * exp (-1 / 5 * l3) := by ring
        _ ≤ 4 * T * (36 * exp (30 * (ℓ + 1) ^ 2) * (C.P.W : ℝ)) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMW (by linarith only [hTpos])) hLm0
        _ = (C.P.W : ℝ) * (144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3)) := by ring
        _ ≤ (C.P.W : ℝ) * exp (-64 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hexpC hWpos.le
        _ = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by rw [← hee]; ring
        _ ≤ (2 * T * W₀) * exp (-32 * ℓ ^ 2) := mul_le_mul_of_nonneg_right hW2 he32pos.le
        _ = 2 * T * (exp (-32 * ℓ ^ 2) * W₀) := by ring
    have hxA : 2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)) * (a : ℝ) ^ C.P.d ≤ x := by
      rw [hxdef]
      exact mul_le_mul_of_nonneg_right hA' hAdnn
    have hMLa : 0 ≤ (C.P.M : ℝ) * exp (-1 / 5 * l3) * (a : ℝ) ^ C.P.d :=
      mul_nonneg (mul_nonneg hMpos.le hLm0) hAdnn
    linarith only [hRge, hRgt, hx2, hxA]


/-! #### Hypotheses of Lemma 3.5(4)(a) and Lemma 3.6(3) at a root, `m_AP = 3` -/

/-- Lemma 3.5(4)(a) hypotheses at a root `a ∈ R_{q₀}` for `m_AP = 3`, from the window bounds
`R ≤ ε M aᵈ/18` and `M aᵈ L_N(1/3,−1/5) ≤ 3R` and `|z₀ − M aᵈ| ≤ ε M aᵈ`. -/
theorem PolyCtx.apAsympHyp_root_three (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hRu : (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 18)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R) :
    APAsympHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 z0 R 3 := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hadm' := hadm
  obtain ⟨hBy, -, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  have hy0 : (0 : ℝ) < ((C.tuned0 w).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hlogy10 : (10 : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by linarith
  have hu1 : 1 ≤ (C.tuned0 w).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).1 : ℝ) := by linarith
    exact_mod_cast this
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds_three (Lm := L13 C.P.N (-1 / 5)) hD
      (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg R) hRu hRl
  have hgcd : (Nat.gcd z0 3 : ℝ) ≤ 3 := by
    have h := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right z0 3)
    exact_mod_cast h
  have h3rpow := three_le_rpow_of_ten_le_log hy0 hlogy10
  unfold APAsympHyp APHyp
  refine ⟨⟨hadm, ?_, ?_, C.ap_pt hP hL hq hw hz⟩, ?_, ?_, ?_, ?_⟩
  · exact omega_le_two_log (n := 3) (N := C.P.N) (by norm_num)
      (by have := hP.four_le_N; omega)
  · exact hgcd.trans (h3rpow _ (by norm_num))
  · exact three_le_QAP hy0 hlogy10 hu1
  · exact Fbad_not_dvd_of_le_rpow (by norm_num) (by
      have := h3rpow ((3 : ℝ) / 5) (by norm_num)
      push_cast
      exact this)
  · unfold APAsymp.X0 APAsymp.H
    push_cast
    linarith [h1]
  · unfold APAsymp.X0 APAsymp.H
    push_cast
    linarith [h2]

/-- Lemma 3.6(3) hypotheses at a root for `m_AP = 3`, `Y_forb = 1`, `u′ = 1`. -/
theorem PolyCtx.esk_three (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hR1 : 1 ≤ R)
    (hRu : (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 18)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R) :
    BadChildHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 w.1 w.2 1 z0 R 3 1 := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  obtain ⟨hb, h3, h750, hg, hae, hsq⟩ := Params.root_geom hP hL hq hw
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have m_e1 := e1
  have hU := hL.U
  have hy0 : (0 : ℝ) < ((C.tuned0 w).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hlogy10 : (10 : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by linarith
  have hu1 : 1 ≤ (C.tuned0 w).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).1 : ℝ) := by linarith
    exact_mod_cast this
  have hy1 : 1 ≤ (C.tuned0 w).2 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).2 : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 100 := one_le_pow₀ (by norm_num)
      linarith
    exact_mod_cast this
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds_three (Lm := L13 C.P.N (-1 / 5)) hD
      (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg R) hRu hRl
  have hgcd : (Nat.gcd z0 3 : ℝ) ≤ 3 := by
    have h := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right z0 3)
    exact_mod_cast h
  have h3rpow := three_le_rpow_of_ten_le_log hy0 hlogy10
  have hN1 : (1 : ℝ) ≤ C.P.N := by
    have := hP.four_le_N
    have : (1 : ℕ) ≤ C.P.N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < C.P.N := by linarith
  have hscale := hL.scales.1
  have haN : (w.1 : ℝ) ≤ C.P.N := by
    calc (w.1 : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4) := hae
      _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hm8, hU, m_e1])
      _ = C.P.N := exp_log hNpos
  have haN' : w.1 ≤ (C.P.N : ℤ) := by exact_mod_cast haN
  -- numerics for the last two conjuncts
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  have hz1 := (abs_le.1 hz).1
  have hz2 := (abs_le.1 hz).2
  have hεD : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) ≤
      1 / 100 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) :=
    mul_le_mul_of_nonneg_right hε hD.le
  have hRpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have k14 : 2 * (3 : ℝ) * R ≤ (z0 : ℝ) / 2 := by linarith
  -- `z₀ ≤ 3.03 R e^{Λ_{1/3}/5}`
  have hE5 : exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 5) = 1 := by
    rw [← exp_add, show -1 / 5 * Lambda13 (C.P.N : ℝ) + Lambda13 (C.P.N : ℝ) / 5 = 0 by ring,
      exp_zero]
  have hLmdef : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
  have hzLm : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) ≤ 3.03 * R := by
    have hLm0 : 0 ≤ exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := (exp_pos _).le
    rw [hLmdef] at hRl
    have e1' : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) ≤
        (1 + 1 / 100) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) *
          exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hLm0
    linarith only [e1', hRl]
  have hz3 : (z0 : ℝ) ≤ 3.03 * R * exp (Lambda13 (C.P.N : ℝ) / 5) := by
    have h5 := mul_le_mul_of_nonneg_right hzLm (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    have e : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 5) =
        z0 := by rw [mul_assoc, hE5, mul_one]
    linarith
  have hbig : 20 * exp (Lambda13 (C.P.N : ℝ) / 5) ≤ exp (17 * Lambda13 (C.P.N : ℝ)) := by
    have e : exp (17 * Lambda13 (C.P.N : ℝ)) =
        exp (Lambda13 (C.P.N : ℝ) / 5) * exp (84 / 5 * Lambda13 (C.P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    have h1 := add_one_le_exp (84 / 5 * Lambda13 (C.P.N : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    have h3 := mul_le_mul_of_nonneg_left hl (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    linarith only [h2, h3, exp_pos (Lambda13 (C.P.N : ℝ) / 5)]
  have hyge : exp (17 * Lambda13 (C.P.N : ℝ)) ≤ ((C.tuned0 w).2 : ℝ) :=
    (le_log_iff_exp_le hy0).1 hly
  have k17 : 6 * (3 : ℝ) * ((z0 : ℝ) / (2 * 3 * (R : ℝ))) ≤ (((C.tuned0 w).2 : ℝ) / 2) ^ 1 := by
    have h6R : (0 : ℝ) < 2 * 3 * (R : ℝ) := by linarith
    have hq1 : (z0 : ℝ) / (2 * 3 * (R : ℝ)) ≤ 0.505 * exp (Lambda13 (C.P.N : ℝ) / 5) := by
      rw [div_le_iff₀ h6R]
      linarith [hz3]
    rw [pow_one]
    linarith only [hq1, hbig, hyge]
  unfold BadChildHyp
  refine ⟨hadm, by omega, haN', by omega, by omega, hg, ?_, le_refl 1, ?_, ?_,
    C.ap_pt hP hL hq hw hz,
    by norm_num, hR1, ?_, le_refl 1, by omega, ?_⟩
  · have hs : sqrt ((C.tuned0 w).2 : ℝ) ≤ (w.1 : ℝ) := by
      have ha0 : (0 : ℝ) < w.1 := by
        have : (0 : ℤ) < w.1 := by omega
        exact_mod_cast this
      exact Real.sqrt_le_iff.2 ⟨ha0.le, hsq _ hy1 hyQ⟩
    first
      | exact le_max_of_le_left hs
      | exact hs.trans (Int.cast_le.2 (le_max_left _ _))
  · rw [Nat.cast_one]; exact one_le_pow₀ hN1
  · refine le_min ?_ (hgcd.trans (h3rpow _ (by norm_num)))
    have : (3 : ℝ) ≤ C.P.B := by
      have := Params.B_ge hP hL
      have h2 : (2 : ℝ) ^ 100 ≤ C.P.B := by exact_mod_cast this
      have : (3 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
      linarith
    exact hgcd.trans this
  · exact_mod_cast k14
  · exact_mod_cast k17


/-! #### Evaluation data at `r = 0` -/

theorem PolyCtx.zero_mem_Bcore (C : PolyCtx) : (0 : C.Vec) ∈ C.Bcore := by
  classical
  unfold PolyCtx.Bcore
  rw [Finset.mem_filter]
  refine ⟨C.zero_mem_Bt, ?_⟩
  simp [PolyCtx.l1]

theorem EvalData.slice_zero_none {C : PolyCtx} (V : EvalData C) (hopt : V.opt = none)
    (w : Fin V.R → ℤ) : V.slice 0 w = C.Bt := by
  classical
  unfold EvalData.slice
  apply Finset.filter_true_of_mem
  intro c _
  refine ⟨fun s hs => absurd hs (Nat.not_lt_zero _), ?_⟩
  simp [EvalData.OptCond, hopt]

theorem EvalData.slice_zero_core {C : PolyCtx} (V : EvalData C) (hopt : V.opt = none)
    (w : Fin V.R → ℤ) : (V.slice 0 w ∩ C.Bcore).Nonempty :=
  ⟨0, Finset.mem_inter.2 ⟨by rw [V.slice_zero_none hopt w]; exact C.zero_mem_Bt,
    C.zero_mem_Bcore⟩⟩

/-- `V.Hyp` for an evaluation datum with no special prime and at most two points. -/
theorem PolyCtx.evalData_Hyp (C : PolyCtx) {R : ℕ} (hR : R ≤ 2) (v : Fin R → ℤ × ℤ)
    (hinj : ∀ s t, s ≠ t → (v s).1 * (v t).2 ≠ (v s).2 * (v t).1)
    (hpt : ∀ s, Int.gcd (v s).1 (v s).2 = 1 ∧ 3 * (v s).2 ≤ (v s).1 ∧ 1 ≤ (v s).2)
    (hprod : ((∏ s, (2 * (v s).1) : ℤ) : ℝ) ≤ L23 C.N 0.80)
    (hN : ∀ s, Int.gcd ((v s).1 * C.g₁ - (v s).2 * C.g₀) C.N = 1) :
    (⟨R, v, none⟩ : EvalData C).Hyp := by
  unfold EvalData.Hyp
  refine ⟨?_, hinj, fun s => ⟨(hpt s).1, (hpt s).2.1, ?_⟩, hprod, hN, ?_⟩
  · show R ≤ (C.P.J + 1) / 2 + 3
    omega
  · show 3 ≤ 3 * (v s).2
    have := (hpt s).2.2
    omega
  · intro q rq h
    first
      | exact absurd h (by simp)
      | cases h

/-- The product bound `∏ 2aₛ ≤ L_N(2/3, 0.80)` for at most two points with `a ≤ e^{Λ_{2/3}/4}`. -/
theorem prod_two_mul_le_exp_of_le {x y m : ℝ} (hm : 10 ^ 8 ≤ m) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxe : x ≤ exp (m / 4)) (hye : y ≤ exp (m / 4)) :
    2 * x * (2 * y) ≤ exp (0.80 * m) ∧ 2 * x ≤ exp (0.80 * m) := by
  have hxy : x * y ≤ exp (m / 4) * exp (m / 4) := mul_le_mul hxe hye (by linarith) (exp_pos _).le
  have e : exp (m / 4) * exp (m / 4) = exp (m / 2) := by rw [← exp_add]; congr 1; ring
  have h4 : 4 ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
  have h5 : exp 3 * exp (m / 2) ≤ exp (0.80 * m) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h6 : 1 ≤ exp (m / 2) := one_le_exp (by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h4 (exp_pos (m / 2)).le]
  · have h7 : x ≤ exp (m / 4) * exp (m / 4) := by
      have : 1 ≤ exp (m / 4) := one_le_exp (by linarith)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (exp_pos (m / 2)).le]


/-- `w̃_{y,u}(n) = 0` if a prime `q > y` divides `n`. -/
theorem wt_eq_zero_of_prime_dvd {y u q : ℕ} (hq : q.Prime) (hqy : y < q) (n : ℤ) (hdvd :
    (q : ℤ) ∣ n) :
    wt y u n = 0 := by
  unfold wt
  split_ifs with hn
  · have h0 : weight y u n.toNat = 0 := by
      unfold weight
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h1, h2, h3⟩ := Weight.mem_reps.1 hx
      have hdn : q ∣ n.toNat := by
        have : (q : ℤ) ∣ (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hdvd
        exact_mod_cast this
      rw [← h3] at hdn
      rcases (Nat.Prime.dvd_mul hq).1 hdn with h | h
      · have hm := Weight.mem_ints.1 h1
        have hpos : 0 < x.1 := by omega
        have := Nat.le_of_dvd hpos h
        omega
      · obtain ⟨i, -, hi⟩ := (hq.prime.dvd_finsetProd_iff _).1 h
        have hp := Weight.mem_primes.1 (h2 i)
        have := (Nat.prime_dvd_prime_iff_eq hq hp.1).1 hi
        omega
    rw [h0]; simp
  · rfl

/-- `x² ≤ e^{x/200}` for `x ≥ 10⁶`. -/
theorem sq_le_exp_div_200 {x : ℝ} (hx : (10 : ℝ) ^ 6 ≤ x) : x ^ 2 ≤ exp (x / 200) :=
  sq_le_exp_div (by norm_num) (by norm_num at hx ⊢; linarith)

/-- **Box parameters, general shift** (PDF p. 37): for `‖sh v‖_∞ ≤ K W₀` on the box
`[−W₀,W₀]^{n+1}`, `W₀ ≈ e^{−32ℓ²} W/((d+1)Λ₀ K)`, `Δ = K W₀`, `R_min = ⌊e^{−32ℓ²} W₀ aⁿ⌋`. -/
theorem PolyCtx.boxPar_exists (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) (hg : Int.gcd a b = 1) (ha750 : 750 ≤ a)
    (hae : (a : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4))
    (n K : ℕ) (hn1 : 1 ≤ n) (hnd : n ≤ C.P.d) (hK1 : 1 ≤ K)
    (hKe : (K : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2))
    (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (hsh : ∀ W₀ : ℕ, ∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ K * W₀) :
    ∃ W₀ Rmin : ℕ, C.BoxGeom n a (-b) W₀ Rmin (K * W₀) sh ∧
      (K : ℝ) * W₀ ≤ C.P.W * exp (-32 * C.P.llN ^ 2) ∧
      (C.P.W : ℝ) * exp (-32 * C.P.llN ^ 2) ≤
        2 * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K * W₀ ∧
      (1 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 ∧
        ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 34 * exp (Lambda13 (C.P.N : ℝ) / 200)) ∧
      exp (-32 * C.P.llN ^ 2) * W₀ * (a : ℝ) ^ n ≤ 2 * Rmin ∧
      (∀ R : ℕ, R ≤ boxRn₀ n a (-b) W₀ →
        (R : ℝ) ≤ 3 / 2 * W₀ * (a : ℝ) ^ n) := by
  classical
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  have hW := Params.W_ge hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hUl : Ups (C.P.N : ℝ) * log (log (C.P.N : ℝ)) = Lambda13 (C.P.N : ℝ) :=
    Ups_mul_loglog hL.one_lt_log
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  set m := Lambda23 (C.P.N : ℝ) with hmdef
  set l3 := Lambda13 (C.P.N : ℝ) with hl3def
  set ℓ := log (log (C.P.N : ℝ)) with hℓdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hl3m : 10 ^ 6 * l3 ≤ m := by
    rw [e2]; nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ l3)]
  have hsq : (10 : ℝ) ^ 4 ≤ (ℓ + 1) ^ 2 := by
    nlinarith only [mul_nonneg (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 - 100)
      (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 + 100)]
  have hl9 : (10 : ℝ) ^ 9 ≤ l3 := by linarith only [hlll, hsq]
  have hℓ1 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith only [hll]
  have hℓ2 : ℓ ^ 2 ≤ l3 / 10 ^ 5 := by linarith only [hlll, hℓ1]
  have hℓ2m : 32 * ℓ ^ 2 ≤ m := by linarith only [hℓ2, hl3m, hl9]
  have hUl3 : U ≤ l3 := by
    nlinarith only [hUl, hll, hU,
      mul_nonneg (sub_nonneg.2 hll) (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hdl : (C.P.d : ℝ) + 1 ≤ l3 := by linarith only [hd2, hUl3, hU]
  have hdm : (C.P.d : ℝ) + 1 ≤ m := by linarith only [hdl, hl3m, hl9]
  have hnR : (n : ℝ) ≤ C.P.d := by exact_mod_cast hnd
  have hΛ0 : (C.P.Λ0 : ℝ) ≤ 34 * l3 := by
    have h1 : ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) < 32 * (C.P.Λ13h : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 32 * C.P.Λ13h by
        have : (0 : ℝ) ≤ 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
        exact_mod_cast this)
      exact_mod_cast this
    have h2 : (C.P.Λ0 : ℝ) = ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) := rfl
    rw [h2]; linarith only [h1, hΛa, hΛb, hl]
  have hΛ0pos : 1 ≤ C.P.Λ0 := by
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    have : 0 < ⌈32 * C.P.Λ13h⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
      exact_mod_cast this)
    omega
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((C.P.d : ℝ) + 1) * C.P.Λ0 := ⟨_, rfl⟩
  have hΛ0r : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0pos
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    have h1 : (1 : ℝ) ≤ (C.P.d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) C.P.d]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hΛ0r), h1, hΛ0r]
  have hTpos : 0 < T := by linarith only [hT1]
  have hTle : T ≤ 34 * exp (l3 / 200) := by
    have h1 := sq_le_exp_div_200 (show (10 : ℝ) ^ 6 ≤ l3 by linarith only [hl9])
    have h2 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ l3 * (34 * l3) :=
      mul_le_mul hdl hΛ0 (Nat.cast_nonneg _) (by linarith only [hl9])
    rw [hTdef]
    have h3 : l3 * (34 * l3) = 34 * l3 ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKpos : (0 : ℝ) < K := by linarith only [hK1r]
  have hTK1 : 1 ≤ T * K := by
    have := mul_le_mul hT1 hK1r zero_le_one (by linarith only [hT1] : (0 : ℝ) ≤ T)
    linarith only [this]
  have hTKpos : 0 < T * K := by linarith only [hTK1]
  have hTKne : T * (K : ℝ) ≠ 0 := hTKpos.ne'
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have he32 : exp (-32 * ℓ ^ 2) ≤ 1 / 8 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hll) (by norm_num)
  have he32pos : 0 < exp (-32 * ℓ ^ 2) := exp_pos _
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) / (T * K) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hVdef]; exact div_nonneg (mul_nonneg hWpos.le he32pos.le) hTKpos.le
  have hVT : V * (T * K) = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := (eq_div_iff hTKne).1 hVdef
  have hV7 : exp (7 * m) ≤ V := by
    refine le_of_mul_le_mul_right ?_ hTKpos
    rw [hVT]
    have h1 : exp (7 * m) * (T * K) ≤ exp (7 * m + 33 + l3 / 200 + m / 2) := by
      have h34 : 34 * exp (l3 / 200) ≤ exp 33 * exp (l3 / 200) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (33 : ℝ)]) (exp_pos _).le
      have hTK : T * K ≤ (exp 33 * exp (l3 / 200)) * exp (m / 2) :=
        mul_le_mul (hTle.trans h34) hKe hKpos.le (by positivity)
      calc exp (7 * m) * (T * K) ≤ exp (7 * m) * ((exp 33 * exp (l3 / 200)) * exp (m / 2)) :=
            mul_le_mul_of_nonneg_left hTK (exp_pos _).le
        _ = exp (7 * m + 33 + l3 / 200 + m / 2) := by
            rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (7 * m + 33 + l3 / 200 + m / 2) ≤ exp (7.995 * m) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hl3m, hℓ2, hl9])
    have h3 : exp (7.995 * m) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_right hW he32pos.le
    linarith only [h1, h2, h3]
  have hexp7 : 7 * m + 1 ≤ exp (7 * m) := add_one_le_exp (7 * m)
  have hV2 : 2 ≤ V := by linarith only [hV7, hexp7, hm8]
  obtain ⟨W₀, hW₀def⟩ : ∃ W₀ : ℕ, W₀ = ⌊V⌋₊ := ⟨_, rfl⟩
  have hW₀le : (W₀ : ℝ) ≤ V := by rw [hW₀def]; exact Nat.floor_le hV0
  have hW₀gt : V < (W₀ : ℝ) + 1 := by rw [hW₀def]; exact Nat.lt_floor_add_one V
  have hW₀ge : V / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀gt, hV2]
  have hW₀7 : exp (7 * m) / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀ge, hV7]
  have hW₀pos : (0 : ℝ) < W₀ := by linarith only [hW₀ge, hV2]
  have hW₀1 : 1 ≤ W₀ := by
    have : (1 : ℝ) ≤ W₀ := by linarith only [hW₀ge, hV2]
    exact_mod_cast this
  -- `K W₀ ≤ W e^{−32ℓ²}`, `W e^{−32ℓ²} ≤ 2 T K W₀`
  have hKW : (K : ℝ) * W₀ ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := by
    have h1 : (K : ℝ) ≤ T * K := by
      linarith only [mul_le_mul_of_nonneg_right hT1 hKpos.le]
    have h2 : (K : ℝ) * W₀ ≤ (T * K) * V :=
      mul_le_mul h1 hW₀le hW₀pos.le hTKpos.le
    linarith only [h2, hVT]
  have hWe : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ 2 * T * K * W₀ := by
    rw [← hVT]
    linarith only [mul_le_mul_of_nonneg_right
      (show V ≤ 2 * (W₀ : ℝ) by linarith only [hW₀ge]) hTKpos.le]
  -- the point `a`
  have ha0 : (0 : ℝ) < a := by
    have : (0 : ℤ) < a := by omega
    exact_mod_cast this
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ n := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hAdnn : (0 : ℝ) ≤ (a : ℝ) ^ n := by linarith only [hAd1]
  have hmax : max |a| |-b| = a := by
    rw [abs_of_pos (by omega : (0 : ℤ) < a), abs_neg, abs_of_pos hb]
    exact max_eq_left (by omega)
  have hexpm : m + 1 ≤ exp m := add_one_le_exp m
  have hd_exp : (n : ℝ) + 1 ≤ exp m := by linarith only [hexpm, hdm, hnR]
  have ha_exp : (a : ℝ) ≤ exp m := hae.trans (exp_le_exp.2 (by linarith only [hm8]))
  have hda : 4 * (n : ℝ) * a ≤ V / 2 := by
    have h1 : (n : ℝ) ≤ exp m := by linarith only [hd_exp]
    have h3 : 4 * (n : ℝ) * a ≤ 4 * (exp m * exp m) := by
      have := mul_le_mul h1 ha_exp ha0.le (exp_pos _).le
      linarith only [this]
    have h4 : 4 * (exp m * exp m) * 2 ≤ exp (7 * m) := by
      have e1' : exp (7 * m) = exp m * exp m * exp (5 * m) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have e2' : 8 ≤ exp (5 * m) := by have := add_one_le_exp (5 * m); linarith only [this, hm8]
      rw [e1']
      linarith only [mul_le_mul_of_nonneg_left e2' (mul_pos (exp_pos m) (exp_pos m)).le]
    linarith only [h3, h4, hV7]
  obtain ⟨hRn1, hRn2⟩ := boxRn₀_neg_bounds n (by omega : (0 : ℤ) < a) hb h3 W₀
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = exp (-32 * ℓ ^ 2) * W₀ * (a : ℝ) ^ n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]; exact mul_nonneg (mul_nonneg he32pos.le hW₀pos.le) hAdnn
  obtain ⟨Rmin, hRmindef⟩ : ∃ Rmin : ℕ, Rmin = ⌊x⌋₊ := ⟨_, rfl⟩
  have hRle : (Rmin : ℝ) ≤ x := by rw [hRmindef]; exact Nat.floor_le hx0
  have hRgt : x < (Rmin : ℝ) + 1 := by rw [hRmindef]; exact Nat.lt_floor_add_one x
  have hxW : 2 ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) := by
    have h1 : exp (-m) * (exp (7 * m) / 2) ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) :=
      mul_le_mul (exp_le_exp.2 (by linarith only [hℓ2m])) hW₀7 (by positivity) (exp_pos _).le
    have h2 : exp (-m) * exp (7 * m) = exp (6 * m) := by
      rw [← exp_add]; congr 1; ring
    have h3 := add_one_le_exp (6 * m)
    linarith only [h1, h2, h3, hl3m, hl9]
  have hx2 : 2 ≤ x := by
    rw [hxdef]
    linarith only [mul_le_mul hxW hAd1 zero_le_one
      (by linarith only [hxW] : (0 : ℝ) ≤ exp (-32 * ℓ ^ 2) * W₀)]
  have hxle : x ≤ (W₀ : ℝ) * (a : ℝ) ^ n := by
    rw [hxdef]
    have h1 : exp (-32 * ℓ ^ 2) ≤ 1 := by linarith only [he32]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hW₀pos.le hAdnn)]
  have hRmin1 : 1 ≤ Rmin := by
    rw [hRmindef]; exact Nat.le_floor (by push_cast; linarith only [hx2])
  have hRminRn : Rmin ≤ boxRn₀ n a (-b) W₀ := by
    have : (Rmin : ℝ) ≤ (boxRn₀ n a (-b) W₀ : ℝ) := by linarith only [hRle, hxle, hRn1]
    exact_mod_cast this
  have h4da : 4 * (n : ℤ) * max |a| |-b| ≤ (W₀ : ℤ) := by
    rw [hmax]
    have : 4 * (n : ℝ) * a ≤ W₀ := by linarith only [hda, hW₀ge]
    exact_mod_cast this
  have hη : boxEta n a (-b) W₀ ≤ 2 * exp (-3 * m) := by
    unfold boxEta
    rw [hmax, div_le_iff₀ hW₀pos]
    have h9 : (9 : ℝ) ≤ exp m := by linarith only [hexpm, hm8]
    have h1' : (n : ℝ) ≤ exp m := by linarith only [hd_exp]
    have hA : 9 * (n : ℝ) ≤ exp m * exp m :=
      mul_le_mul h9 h1' (Nat.cast_nonneg _) (exp_pos m).le
    have hB : 9 * (n : ℝ) * ((n : ℝ) + 1) ≤ exp m * exp m * exp m :=
      mul_le_mul hA hd_exp (by positivity) (by positivity)
    have hC : 9 * (n : ℝ) * ((n : ℝ) + 1) * a ≤ exp m * exp m * exp m * exp m :=
      mul_le_mul hB ha_exp ha0.le (by positivity)
    have hexp4 : exp m * exp m * exp m * exp m = exp (-3 * m) * exp (7 * m) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linarith only [hC, hexp4, mul_le_mul_of_nonneg_left hW₀7 (exp_pos (-3 * m)).le]
  have hρ : boxRho n a (-b) W₀ Rmin ≤ exp (-32 * ℓ ^ 2) + exp (-7 * m) := by
    unfold boxRho
    rw [hmax, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hW₀pos) (pow_pos ha0 _))]
    have h2W : exp (7 * m) ≤ 2 * (W₀ : ℝ) := by linarith only [hW₀7]
    have h1 : exp (7 * m) ≤ 2 * (W₀ : ℝ) * (a : ℝ) ^ n := by
      linarith only [h2W, mul_le_mul_of_nonneg_left hAd1
        (by linarith only [hW₀pos] : (0 : ℝ) ≤ 2 * (W₀ : ℝ))]
    have hone : 1 ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ n) := by
      calc (1 : ℝ) = exp (-7 * m) * exp (7 * m) := by
            rw [← exp_add, show -7 * m + 7 * m = 0 by ring, exp_zero]
        _ ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [hxdef] at hRle
    linarith only [hRle, hone]
  have h12 : 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
    have h1 : 12 * exp (-3 * m) ≤ exp 12 * exp (-3 * m) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (12 : ℝ)]) (exp_pos _).le
    have h2 : exp 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hℓ2, hl3m, hl9])
    linarith only [h1, h2]
  have h7m : exp (-7 * m) ≤ exp (-3 * m) := exp_le_exp.2 (by linarith only [hm8])
  have h30 : 2 * exp (-32 * ℓ ^ 2) ≤ exp (-30 * ℓ ^ 2) := by
    have e1' : exp (-30 * ℓ ^ 2) = exp (2 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have e2' : 2 ≤ exp (2 * ℓ ^ 2) := by
      have := add_one_le_exp (2 * ℓ ^ 2); nlinarith only [this, hll, hsq]
    rw [e1']
    linarith only [mul_le_mul_of_nonneg_right e2' he32pos.le]
  have hbox : C.BoxGeom n a (-b) W₀ Rmin (K * W₀) sh := by
    unfold PolyCtx.BoxGeom
    refine ⟨hn1, by omega, by omega, ?_, h4da, hRmin1, hRminRn, ?_, ?_, ?_⟩
    · rw [Int.gcd_neg]; exact hg
    · unfold PolyCtx.BoxOK
      refine ⟨hsh W₀, Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
      · have : (8 : ℝ) * ((K : ℝ) * W₀) ≤ C.P.W := by
          linarith only [hKW, mul_le_mul_of_nonneg_left he32 hWpos.le]
        exact_mod_cast this
      · rw [hllN, div_le_iff₀ hWpos, ← hTdef]
        push_cast
        have h2 : exp (-32 * ℓ ^ 2) ≤ exp (-31 * ℓ ^ 2) :=
          exp_le_exp.2 (by nlinarith only [sq_nonneg ℓ])
        have h3 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-31 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hWpos.le
        have h1 : T * ((K : ℝ) * W₀) ≤ (T * K) * V := by
          have := mul_le_mul_of_nonneg_left hW₀le hTKpos.le
          linarith only [this]
        linarith only [h1, h3, hVT]
    · rw [hllN]
      linarith only [hη, hρ, h12, h7m, h30, he32pos]
    · have hL52 : L13 C.P.N (-5 / 2) = exp (-5 / 2 * l3) := rfl
      rw [hL52]
      have h1 : 2 * exp (-3 * m) ≤ exp (1 + -3 * m) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
      have h2 : exp (1 + -3 * m) ≤ exp (-5 / 2 * l3) :=
        exp_le_exp.2 (by linarith only [hl3m, hl9])
      linarith only [h1, h2, hη]
  refine ⟨W₀, Rmin, hbox, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hllN]; exact hKW
  · rw [hllN]; rw [hTdef] at hWe; exact hWe
  · rw [← hTdef]; exact ⟨hT1, hTle⟩
  · rw [hllN]; rw [hxdef] at hx2 hRgt; linarith only [hx2, hRgt]
  · intro R hR
    have hRR : (R : ℝ) ≤ (boxRn₀ n a (-b) W₀ : ℝ) := by exact_mod_cast hR
    linarith only [hRn2, hRR]


/-! #### Pair geometry: the determinant `b₂a₁ − a₂b₁`, slope bins, the shift `pairSh` -/

theorem natAbs_cast_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- A point of `R_{q₀}` lies in the lattice: `q ∣ a − r·b`. -/
theorem Params.Rq0_dvd {P : Params} {g₀ g₁ q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q) :
    (q : ℤ) ∣ w.1 - (rrat g₀ g₁ q : ℤ) * w.2 := by
  classical
  have h1 := (Finset.mem_filter.1 hw).1
  have h2 := (Finset.mem_filter.1 h1).1
  exact (Finset.mem_filter.1 h2).2

/-- `q₀ ∣ b₂a₁ − a₂b₁` for two points of `R_{q₀}`. -/
theorem Params.Rq0_det_dvd {P : Params} {g₀ g₁ q : ℕ} {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ P.Rq0 g₀ g₁ q) (hw₂ : w₂ ∈ P.Rq0 g₀ g₁ q) :
    (q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
  obtain ⟨k₁, hk₁⟩ := Params.Rq0_dvd hw₁
  obtain ⟨k₂, hk₂⟩ := Params.Rq0_dvd hw₂
  exact ⟨w₂.2 * k₁ - w₁.2 * k₂, by linear_combination w₂.2 * hk₁ - w₁.2 * hk₂⟩

/-- Sharper facts about a root: `a ≤ 8b` and `a ≤ e^{ln q₀/2 + 2Λ_{1/3} + 2}`. -/
theorem Params.root_fst_upper_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ q₀ : ℕ}
    (hq : q₀ ∈ P.goodRootPrimes g₀ g₁) {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q₀) :
    (w.1 : ℝ) ≤ 8 * w.2 ∧
      (w.1 : ℝ) ≤ exp (log (q₀ : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2) := by
  obtain ⟨hB, hg, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨h1, h2, h3, h4⟩ := box_facts hB
  obtain ⟨ha0, ha', hla1, hla2⟩ := a_log hP hL hBq hq2 hB
  exact ⟨by linarith, (log_le_iff_le_exp ha0).1 hla2⟩

/-- `M_bins ≤ e^{0.191 Λ_{1/3}}` and `M_bins > 0`. -/
theorem Params.Mbins_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (0 : ℝ) < P.Mbins ∧ (P.Mbins : ℝ) ≤ exp (0.191 * Lambda13 (P.N : ℝ)) := by
  have hw := expWin_bounds hP.Mbins_win
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  have e0 : exp (19 / 100 * (P.Λ13h : ℝ)) ≤ exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) :=
    exp_le_exp.2 (by linarith)
  have e1 : (1 : ℝ) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
  have e2 : exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) * 3 ≤ exp (0.191 * Lambda13 (P.N : ℝ)) := by
    have : exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) * exp 2 ≤
        exp (0.191 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    nlinarith [exp_pos (19 / 100 * (Lambda13 (P.N : ℝ) + 1))]
  constructor
  · have : (0 : ℝ) < P.Mbins := by
      have h4 : (4 : ℝ) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := by
        have := add_one_le_exp (19 / 100 * (P.Λ13h : ℝ)); nlinarith
      linarith [hw.1]
    exact this
  · linarith [hw.2, e0, e1, e2]

/-- Non-adjacent slope bins force a large determinant. -/
theorem le_abs_det_of_not_adjBins {b₁ b₂ r₁ r₂ M : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hM : 0 < M)
    (hr₁ : 3 ≤ r₁) (hr₂ : 3 ≤ r₂)
    (hna : ¬ (⌊(r₁ - 3) * M / 5⌋₊ ≤ ⌊(r₂ - 3) * M / 5⌋₊ + 1 ∧
      ⌊(r₂ - 3) * M / 5⌋₊ ≤ ⌊(r₁ - 3) * M / 5⌋₊ + 1)) :
    5 * (b₁ * b₂) ≤ M * |b₂ * (r₁ * b₁) - (r₂ * b₂) * b₁| := by
  have hx₁ : 0 ≤ (r₁ - 3) * M / 5 := by
    have := mul_nonneg (sub_nonneg.2 hr₁) hM.le; linarith
  have hx₂ : 0 ≤ (r₂ - 3) * M / 5 := by
    have := mul_nonneg (sub_nonneg.2 hr₂) hM.le; linarith
  have f1 := Nat.floor_le hx₁
  have f2 := Nat.floor_le hx₂
  have g1 := Nat.lt_floor_add_one ((r₁ - 3) * M / 5)
  have g2 := Nat.lt_floor_add_one ((r₂ - 3) * M / 5)
  have hbb : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
  have hdet : b₂ * (r₁ * b₁) - (r₂ * b₂) * b₁ = (b₁ * b₂) * (r₁ - r₂) := by ring
  rw [hdet, abs_mul, abs_of_pos hbb]
  have key : ∀ ρ σ : ℝ, ∀ F₁ F₂ : ℕ, F₂ + 1 < F₁ → (F₁ : ℝ) ≤ (ρ - 3) * M / 5 →
      (σ - 3) * M / 5 < (F₂ : ℝ) + 1 → 5 ≤ M * (ρ - σ) := by
    intro ρ σ F₁ F₂ h h1 h2
    have : (F₂ : ℝ) + 1 + 1 ≤ F₁ := by exact_mod_cast h
    nlinarith
  by_cases hc : ⌊(r₂ - 3) * M / 5⌋₊ + 1 < ⌊(r₁ - 3) * M / 5⌋₊
  · have := key r₁ r₂ _ _ hc f1 g2
    have h2 : 5 ≤ M * |r₁ - r₂| := by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (r₁ - r₂)) hM.le]
    nlinarith [mul_le_mul_of_nonneg_left h2 hbb.le]
  · have hc' : ⌊(r₁ - 3) * M / 5⌋₊ + 1 < ⌊(r₂ - 3) * M / 5⌋₊ := by
      by_contra h
      exact hna ⟨by omega, by omega⟩
    have h5 : 5 ≤ M * (r₂ - r₁) := by
      have := key r₂ r₁ _ _ hc' f2 g1
      nlinarith
    have h2 : 5 ≤ M * |r₁ - r₂| := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (r₁ - r₂)) hM.le]
    nlinarith [mul_le_mul_of_nonneg_left h2 hbb.le]

/-- `q₀`-free determinant data for a pair of distinct points of `R_{q₀}`: `pairM = q₀ · 3t` with
`t ≥ 1`, `3t ≤ e^{4Λ_{1/3}+4}`, and `pairM ≤ a₁a₂`. -/
theorem PolyCtx.pair_t (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    ∃ t : ℕ, 0 < t ∧ pairM w₁ w₂ = q₀ * (3 * t) ∧
      (3 * t : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) ∧
      (pairM w₁ w₂ : ℝ) ≤ (w₁.1 : ℝ) * w₂.1 ∧
      (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := by
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨-, -, hq1, hq2⟩ := Params.Rq0_facts hq hw₁
  obtain ⟨-, e1a⟩ := Params.root_fst_upper_bounds hP hL hq hw₁
  obtain ⟨-, e2a⟩ := Params.root_fst_upper_bounds hP hL hq hw₂
  have hqpos : (0 : ℝ) < q₀ := by
    have : (0 : ℝ) < C.P.Q0 := by
      have := (Params.Q0_facts hP hL).1; linarith
    have h2 : (C.P.Q0 : ℝ) < 2 * q₀ := by exact_mod_cast hq1
    linarith
  have hcross : w₁.1 * w₂.2 ≠ w₁.2 * w₂.1 := by
    intro h
    apply hne
    exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) hg1 hg2
      (by linarith)
  have hdet0 : w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
    intro h; apply hcross; linarith
  obtain ⟨k, hk⟩ := Params.Rq0_det_dvd hw₁ hw₂
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hdet0; simpa using hk
  refine ⟨k.natAbs, Int.natAbs_pos.2 hk0, ?_, ?_, ?_, ?_⟩
  · unfold pairM
    have hq0 : ((q₀ : ℤ)).natAbs = q₀ := by simp
    rw [hk, Int.natAbs_mul, hq0]; ring
  · -- `3t ≤ e^{4l+4}`
    have hrealdet : ((q₀ : ℝ)) * (k.natAbs : ℝ) = |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      have h : ((w₂.2 * w₁.1 - w₂.1 * w₁.2 : ℤ) : ℝ) = (q₀ : ℝ) * k := by
        rw [hk, Int.cast_mul, Int.cast_natCast]
      push_cast at h
      rw [h, abs_mul, abs_of_pos hqpos, natAbs_cast_eq_abs]
    have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hdb : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    have hprod : (w₁.1 : ℝ) * w₂.1 ≤ exp (log (q₀ : ℝ) + (4 * Lambda13 (C.P.N : ℝ) + 4)) := by
      have := mul_le_mul e1a e2a ha2p.le (exp_pos _).le
      rw [← exp_add] at this
      refine this.trans (le_of_eq ?_)
      congr 1; ring
    rw [exp_add, exp_log hqpos] at hprod
    have hE := exp_pos (4 * Lambda13 (C.P.N : ℝ) + 4)
    have : (q₀ : ℝ) * (3 * (k.natAbs : ℝ)) ≤ (q₀ : ℝ) * exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
      nlinarith
    exact le_of_mul_le_mul_left this hqpos
  · -- `pairM ≤ a₁a₂`
    have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hM : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    rw [hM]
    have : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    linarith
  · have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hM : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    have hdb : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    have hp : (w₁.1 : ℝ) * w₂.1 ≤ exp (Lambda23 (C.P.N : ℝ) / 4) * exp (Lambda23 (C.P.N : ℝ) / 4) :=
      mul_le_mul hae1 hae2 ha2p.le (exp_pos _).le
    rw [← exp_add] at hp
    have : exp (Lambda23 (C.P.N : ℝ) / 4 + Lambda23 (C.P.N : ℝ) / 4) =
        exp (Lambda23 (C.P.N : ℝ) / 2) := by congr 1; ring
    rw [this] at hp
    rw [hM]; linarith

/-- `‖pairSh v‖_∞ ≤ (|a₂| + |b₂|) W₀` on the box. -/
theorem PolyCtx.pairSh_linf (C : PolyCtx) (w₁ w₂ : ℤ × ℤ) (n W₀ : ℕ) :
    ∀ v ∈ boxZ n W₀, C.linf (C.pairSh w₁ w₂ n v) ≤ (w₂.1.natAbs + w₂.2.natAbs) * W₀ := by
  intro v hv
  have hq : ∀ j, (extq v j).natAbs ≤ W₀ := by
    intro j
    unfold extq
    split_ifs with h
    · have := (Fintype.mem_piFinset.1 hv) ⟨j, h⟩
      rw [Finset.mem_Icc] at this; omega
    · simp
  have hσ : (pairSign w₁ w₂).natAbs = 1 := by
    unfold pairSign; split_ifs <;> simp
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  dsimp only [PolyCtx.pairSh, PolyCtx.dirVec]
  refine le_trans (Int.natAbs_sub_le _ _) ?_
  have h1 : (if 1 ≤ (i : ℕ) then pairSign w₁ w₂ * w₂.2 * extq v ((i : ℕ) - 1) else 0).natAbs ≤
      w₂.2.natAbs * W₀ := by
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_mul, hσ, one_mul]; exact Nat.mul_le_mul_left _ (hq _)
    · simp
  have h2 : (if (i : ℕ) < n + 1 then pairSign w₁ w₂ * w₂.1 * extq v (i : ℕ) else 0).natAbs ≤
      w₂.1.natAbs * W₀ := by
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_mul, hσ, one_mul]; exact Nat.mul_le_mul_left _ (hq _)
    · simp
  calc _ ≤ w₂.2.natAbs * W₀ + w₂.1.natAbs * W₀ := Nat.add_le_add h1 h2
    _ = (w₂.1.natAbs + w₂.2.natAbs) * W₀ := by ring


/-! #### Window algebra for the pair shifts -/

/-- Window arithmetic for a general `m_AP = m`. -/
theorem ap_window_width_bounds {D ε Lm z0 R m : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hLm : 0 ≤ Lm) (hz : |z0 - D| ≤ ε * D) (hm : 0 ≤ m) (hR0 : 0 ≤ R)
    (hR : m * R ≤ ε * D / 6) (hRL : D * Lm ≤ m * R) :
    (z0 - m * R) * Lm ≤ 2 * m * R ∧ 2 * m * R ≤ (z0 - m * R) * ε := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hmR : 0 ≤ m * R := mul_nonneg hm hR0
  have hεD : ε * D ≤ D / 100 := by nlinarith [mul_le_mul_of_nonneg_right hε hD.le]
  constructor
  · have h1 : z0 * Lm ≤ (D + ε * D) * Lm := mul_le_mul_of_nonneg_right (by linarith) hLm
    have h2 : (D + ε * D) * Lm = (1 + ε) * (D * Lm) := by ring
    have h3 : (1 + ε) * (D * Lm) ≤ (1 + ε) * (m * R) :=
      mul_le_mul_of_nonneg_left hRL (by linarith)
    have h4 : ε * (m * R) ≤ 1 / 100 * (m * R) := mul_le_mul_of_nonneg_right hε hmR
    nlinarith [mul_nonneg hmR hLm]
  · have h4 : D / 2 ≤ z0 - m * R := by linarith
    have h5 : D / 2 * ε ≤ (z0 - m * R) * ε := mul_le_mul_of_nonneg_right h4 hε0
    nlinarith

/-- Upper window bound for the pair shift: `3|det|·R ≤ ε M aᵈ / 6`. -/
theorem pairSh_window_upper_numeric {a A K W0 W M e ε det R : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hK : 0 < K)
    (_hdet0 : 0 ≤ det) (hdet : 3 * det ≤ 2 * a * K) (hR : R ≤ 3 / 2 * W0 * A) (hR0 : 0 ≤ R)
    (_hW0 : 0 ≤ W0) (hKW : K * W0 ≤ W * e) (hWM : W ≤ M) (he0 : 0 ≤ e) (hM : 0 ≤ M)
    (he : 18 * e ≤ ε) : 3 * det * R ≤ ε * (M * (a * A)) / 6 := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA
  have h1 : 3 * det * R ≤ (2 * a * K) * (3 / 2 * W0 * A) :=
    mul_le_mul hdet hR hR0 (by have := mul_pos ha hK; linarith)
  have h2 : (2 * a * K) * (3 / 2 * W0 * A) = 3 * (a * A) * (K * W0) := by ring
  have h3 : 3 * (a * A) * (K * W0) ≤ 3 * (a * A) * (W * e) :=
    mul_le_mul_of_nonneg_left hKW (by linarith)
  have h4 : 3 * (a * A) * (W * e) ≤ 3 * (a * A) * (M * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWM he0) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left he (mul_nonneg haA hM)
  nlinarith

/-- Lower window bound for the pair shift: `M aᵈ L ≤ m R_min`. -/
theorem pairSh_window_lower_numeric {a A a₂ K W0 W M e T Mb E Lm m Rmin : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hK : 0 < K) (hT : 0 < T) (hMb : 0 < Mb) (_hE : 0 ≤ E)
    (hLm : 0 ≤ Lm) (he : 0 ≤ e) (hW : 0 ≤ W) (_hW0 : 0 ≤ W0) (_hm : 0 ≤ m) (hR : 0 ≤ Rmin)
    (_hM : 0 ≤ M)
    (hdet : 15 * a * a₂ ≤ 64 * Mb * m) (ha₂ : 3 * K ≤ 4 * a₂)
    (hRm : e * W0 * A ≤ 2 * Rmin) (hWe : W * e ≤ 2 * T * K * W0)
    (hMW : M ≤ 36 * E * W) (hkey : 820 * Mb * T * E * Lm ≤ e * e) :
    M * (a * A) * Lm ≤ m * Rmin := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA
  have hP : 0 ≤ a * A * Lm := mul_nonneg haA hLm
  -- S2
  have s1 : M * (a * A) * Lm ≤ 36 * E * W * (a * A) * Lm := by
    have := mul_le_mul_of_nonneg_right hMW haA
    exact mul_le_mul_of_nonneg_right (by linarith) hLm
  have s2 : 820 * Mb * T * (M * (a * A) * Lm) ≤ 36 * (a * A) * W * (e * e) := by
    have h := mul_le_mul_of_nonneg_left s1 (by have := mul_pos hMb hT; nlinarith : 0 ≤ 820 * Mb * T)
    have h' := mul_le_mul_of_nonneg_left hkey (mul_nonneg haA hW)
    nlinarith
  -- S3
  have t1 : 45 / 256 * (a * K) ≤ Mb * m := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 ha₂)]
  have t2 : T * (45 / 256 * (a * K)) * Rmin ≤ T * (Mb * m) * Rmin :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 hT.le) hR
  have t3 : T * (45 / 256 * (a * K)) * (e * W0 * A / 2) ≤ T * (45 / 256 * (a * K)) * Rmin :=
    mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hT.le (mul_nonneg (by norm_num) (mul_pos ha hK).le))
  have t4 : T * (45 / 256 * (a * K)) * (e * W0 * A / 2) =
      45 / 512 * (a * A) * e * (T * K * W0) := by ring
  have t5 : 45 / 512 * (a * A) * e * (W * e / 2) ≤ 45 / 512 * (a * A) * e * (T * K * W0) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) haA) he)
  have s3 : 36 * (a * A) * W * (e * e) ≤ 820 * Mb * T * (m * Rmin) := by
    have hPWee : 0 ≤ (a * A) * W * (e * e) := mul_nonneg (mul_nonneg haA hW) (mul_nonneg he he)
    nlinarith
  have hpos : 0 < 820 * Mb * T := by have := mul_pos hMb hT; nlinarith
  exact le_of_mul_le_mul_left (s2.trans s3) hpos


/-! #### The tuned smoothness parameter at a root: `S_bad`, size of `y`, `Q_AP` -/

/-- `m ≤ Q_AP(y, u)` from a logarithmic bound. -/
theorem le_QAP_of_log_le {y u m : ℕ} (hm : 0 < m) (hy0 : (0 : ℝ) < y)
    (h : log (m : ℝ) ≤ (u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16)) :
    m ≤ QAP y u := by
  unfold QAP x1
  apply Nat.le_floor
  have hA : ((y ^ u : ℕ) : ℝ) = (y : ℝ) ^ u := by push_cast; ring
  rw [hA, rpow_def_of_pos (pow_pos hy0 u), rpow_def_of_pos hy0, ← exp_add, log_pow]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  calc (m : ℝ) = exp (log (m : ℝ)) := (exp_log hmpos).symm
    _ ≤ _ := exp_le_exp.2 h

/-- An element of `F_bad(y, u)` for tuned `(y, u)` lies in `S_bad`. -/
theorem Params.tuned_Fbad_Sbad {P : Params} {X : ℚ} {k : ℕ} (hk : 2 ≤ k)
    (hadm : P.Admissible (P.tuned X k).2 (P.tuned X k).1) (hy : (P.tuned X k).2 ≠ 0)
    {f : ℕ} (hf : f ∈ Fbad P.N (P.tuned X k).2 (P.tuned X k).1) : f ∈ P.Sbad := by
  classical
  unfold Params.tuned at hadm hy hf
  split_ifs at hadm hy hf with hc
  · obtain ⟨-, -, -, hkJ, -, -, h0, hLg⟩ := hc
    try dsimp only at hadm hf
    have hu := hadm.2.2.2.1
    unfold Params.Sbad
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]
    refine ⟨k, ⟨hk, hkJ⟩, (P.ℓstar X k).toNat, by omega, (P.u0raw X k).toNat,
      ⟨by omega, hadm⟩, hf⟩
  all_goals (first | exact absurd rfl hy | skip)

/-- Size of the tuned `y` at a root: `0.18 Λ_{2/3} ≤ ln y` and `y < q₀`. -/
theorem PolyCtx.root_y_bounds (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    0.18 * Lambda23 (C.P.N : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) ∧ (C.tuned0 w).2 < q₀ := by
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  have hT := Params.root_case hP hL hq1 hq2 hB
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hq1 hq2
  have h3 := hT.2.2.1
  have h4 := hT.2.2.2.1
  obtain ⟨hY0, hY1, hY2⟩ := Params.Y_log hP hL (j := 2)
    (by have := Params.four_le_J hP hL; omega)
  obtain ⟨hQna, hQnb⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨hQ160, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hp : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
  rw [hp] at hY1 hY2
  have hlogy : (1 - (1 : ℝ) / 1000) * log ((C.P.Y 2 : ℕ) : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by
    have h := log_le_log (rpow_pos_of_pos hY0 _) h3
    rw [log_rpow hY0] at h
    exact h
  constructor
  · linarith
  · have hy0 : (0 : ℝ) < ((C.P.Y 2 : ℕ) : ℝ) := hY0
    have hq0 : (0 : ℝ) < q₀ := by
      have : (0 : ℝ) < C.P.B := by
        obtain ⟨-, -, hB0⟩ := Params.B_log hP hL; exact hB0
      have h2 : (C.P.B : ℝ) < q₀ := by exact_mod_cast hBq
      linarith
    have hlt : log ((C.P.Y 2 : ℕ) : ℝ) < log (q₀ : ℝ) := by linarith
    have := (log_lt_log_iff hy0 hq0).1 hlt
    have h5 : C.P.Y 2 < q₀ := by exact_mod_cast this
    exact lt_of_le_of_lt h4 h5


/-! #### `exists_pairSh_boxGeom_APAsympHyp` -/

/-- `u ln y ≥ 2Λ_{2/3} − 3` at a root. -/
theorem PolyCtx.root_u_logy (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    2 * Lambda23 (C.P.N : ℝ) - 3 ≤ ((C.tuned0 w).1 : ℝ) * log ((C.tuned0 w).2 : ℝ) := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hhalf := C.root_half hP hL hq hw
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  obtain ⟨h1, h2⟩ := abs_le.1 hhalf
  obtain ⟨-, -, h750, -, -, -⟩ := Params.root_geom hP hL hq hw
  have hκ : 0 ≤ κ0 := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have ha1 : (1 : ℝ) ≤ w.1 := by
    have : (1 : ℤ) ≤ w.1 := by omega
    exact_mod_cast this
  have hpow : 1 ≤ (w.1 : ℝ) ^ C.P.d := one_le_pow₀ ha1
  have hMpos : (0 : ℝ) < C.P.M := by linarith
  have hlogM : log (C.P.M : ℝ) ≤ log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) :=
    log_le_log hMpos (by nlinarith)
  have hu0 : 0 ≤ ((C.tuned0 w).1 : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hu0 hκ]

/-- Lemma 3.5(4)(a) hypotheses at a root for a general modulus `m`. -/
theorem PolyCtx.apAsympHyp_root (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R m : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hm : 0 < m) (hmN : m ≤ C.P.N)
    (hgcd : (Nat.gcd z0 m : ℝ) ≤ ((C.tuned0 w).2 : ℝ) ^ ((3 : ℝ) / 10))
    (hQ : m ≤ QAP (C.tuned0 w).2 (C.tuned0 w).1)
    (hF : ∀ f ∈ Fbad C.P.N (C.tuned0 w).2 (C.tuned0 w).1, ¬ f ∣ m)
    (hRu : (m : ℝ) * R ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 6)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ m * R) :
    APAsympHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 z0 R m := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds (Lm := L13 C.P.N (-1 / 5)) hD (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg m) (Nat.cast_nonneg R) hRu hRl
  unfold APAsympHyp APHyp
  refine ⟨⟨hadm, omega_le_two_log hm hmN, hgcd, C.ap_pt hP hL hq hw hz⟩, hQ, hF, ?_, ?_⟩
  · unfold APAsymp.X0 APAsymp.H
    linarith [h1]
  · unfold APAsymp.X0 APAsymp.H
    linarith [h2]

/-- Shared arithmetic of the pair modulus `m = q₀ · 3t`: `gcd(z₀, m) ≤ 3t` if `q₀ ∤ z₀`. -/
theorem gcd_le_cofactor_of_not_dvd {q t z0 m : ℕ} (hqp : q.Prime) (hMt : m = q * (3 * t))
    (ht : 0 < t)
    (hnot : ¬ q ∣ z0) : Nat.gcd z0 m ≤ 3 * t := by
  have hcop : Nat.Coprime (Nat.gcd z0 m) q := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hnot ?_)
    exact h.trans (Nat.gcd_dvd_left _ _)
  have hdv : Nat.gcd z0 m ∣ 3 * t := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [← hMt]; exact Nat.gcd_dvd_right _ _
  exact Nat.le_of_dvd (by omega) hdv

/-- `exists_pairSh_boxGeom_APAsympHyp`, case `q₀ ∤ f_c(a₁)`: the `APAsympHyp` clause. -/
theorem PolyCtx.far_clause (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂)
    {z0 R : ℕ}
    (hnot : ¬ q₀ ∣ z0)
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d))
    (hRu : (pairM w₁ w₂ : ℝ) * R ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6)
    (hRl : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ pairM w₁ w₂ * R) :
    APAsympHyp C.P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 R (pairM w₁ w₂) := by
  classical
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw₁
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hq1 hq2
  have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hu1 : 1 ≤ (C.tuned0 w₁).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by linarith
    exact_mod_cast this
  have hyS : ∀ s : ℝ, 0 ≤ s → exp (17 * Lambda13 (C.P.N : ℝ) * s) ≤
      ((C.tuned0 w₁).2 : ℝ) ^ s := by
    intro s hs
    rw [rpow_def_of_pos hy0]
    exact exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hly hs])
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hm0 : 0 < pairM w₁ w₂ := by
    rw [hMt]; exact Nat.mul_pos hqp.pos (by omega)
  have hmN : pairM w₁ w₂ ≤ C.P.N := by
    have hNpos : (0 : ℝ) < C.P.N := by
      have := hP.four_le_N
      have : (0 : ℕ) < C.P.N := by omega
      exact_mod_cast this
    have hscale := hL.scales.1
    have hU := hL.U
    have h1 : (pairM w₁ w₂ : ℝ) ≤ (C.P.N : ℝ) := by
      calc (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := hMexp
        _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hscale, hm8, hU])
        _ = C.P.N := exp_log hNpos
    exact_mod_cast h1
  have h3t : (3 * t : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) := ht3
  have hgcd : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
    have hle := gcd_le_cofactor_of_not_dvd hqp hMt ht0 hnot
    have h1 : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ 3 * t := by exact_mod_cast hle
    exact h1.trans (h3t.trans ((exp_le_exp.2 (by linarith)).trans (hyS _ (by norm_num))))
  have hmpos : (0 : ℝ) < pairM w₁ w₂ := by exact_mod_cast hm0
  have hQ : pairM w₁ w₂ ≤ QAP (C.tuned0 w₁).2 (C.tuned0 w₁).1 := by
    refine le_QAP_of_log_le hm0 hy0 ?_
    have hlogm : log (pairM w₁ w₂ : ℝ) ≤ Lambda23 (C.P.N : ℝ) / 2 :=
      (log_le_iff_le_exp hmpos).2 hMexp
    have hul := C.root_u_logy hP hL hq hw₁
    have hyQ' : (((C.tuned0 w₁).2 : ℕ) : ℝ) ≤ C.P.Q0 := by exact_mod_cast hyQ
    have hly' : log ((C.tuned0 w₁).2 : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hy0 hyQ'
    obtain ⟨hQ160, hQ1, hQ2⟩ := Params.Q0_facts hP hL
    linarith only [hlogm, hul, hly', hQ2, hm8]
  have hF : ∀ f ∈ Fbad C.P.N (C.tuned0 w₁).2 (C.tuned0 w₁).1, ¬ f ∣ pairM w₁ w₂ := by
    intro f hf hdvf
    have hy : (C.tuned0 w₁).2 ≠ 0 := by
      intro h; rw [h] at hy0; norm_num at hy0
    have hfS := Params.tuned_Fbad_Sbad (X := ((C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d)) (k := 2)
      le_rfl hadm hy hf
    have hQexc : q₀ ∉ C.P.Qexc := ((Finset.mem_filter.1 hq).2).2.1
    have hqf : ¬ q₀ ∣ f := fun hd => hQexc (Finset.mem_filter.2
      ⟨Finset.mem_Ioc.2 ⟨hBq, hq2⟩, hqp, Or.inr ⟨f, hfS, hd⟩⟩)
    have hcop : Nat.Coprime f q₀ := ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqf).symm
    have hf3 : f ∣ 3 * t := by
      refine hcop.dvd_of_dvd_mul_left ?_
      rw [← hMt]; exact hdvf
    have hfle : f ≤ 3 * t := Nat.le_of_dvd (by omega) hf3
    have h1 := (Finset.mem_filter.1 hf).1
    rw [Finset.mem_Ioc] at h1
    have h2 : ((3 * t : ℕ) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 5) := by
      push_cast
      exact h3t.trans ((exp_le_exp.2 (by linarith)).trans (hyS _ (by norm_num)))
    have h3 : 3 * t ≤ ⌊((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := Nat.le_floor h2
    omega
  exact C.apAsympHyp_root hP hL hq hw₁ hz hm0 hmN hgcd hQ hF hRu hRl


/-! #### Box and windows for the pair shift -/

/-- Adjacent-bin window: `3·1.01·D ≤ Y₃ R`. -/
theorem adjBins_window_numeric {a A K W0 W M e T E Y3 R : ℝ} (ha : 0 < a) (hA : 0 < A) (hK : 0 < K)
    (hT : 0 < T) (_hE : 0 ≤ E) (hW : 0 ≤ W) (_hW0 : 0 ≤ W0) (he : 0 ≤ e) (hY3 : 0 ≤ Y3)
    (_hM : 0 ≤ M) (hRm : e * W0 * A ≤ 2 * R) (hWe : W * e ≤ 2 * T * K * W0)
    (hMW : M ≤ 36 * E * W) (hkey : 437 * E * a * T * K ≤ Y3 * (e * e)) :
    3 * (101 / 100 * (M * (a * A))) ≤ Y3 * R := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA.le
  have hTK : 0 < 2 * T * K := by have := mul_pos hT hK; linarith
  have s1 : 3 * (101 / 100 * (M * (a * A))) ≤ 3 * (101 / 100 * (36 * E * W * (a * A))) := by
    have := mul_le_mul_of_nonneg_right hMW haA
    linarith
  have s2 : (2 * T * K) * (3 * (101 / 100 * (36 * E * W * (a * A)))) =
      218.16 * (E * a * T * K) * (W * A) := by ring
  have hWA : 0 ≤ W * A := mul_nonneg hW hA.le
  have s3 : 218.16 * (E * a * T * K) * (W * A) ≤ 218.16 * (Y3 * (e * e) / 437) * (W * A) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hWA
    linarith
  have s4 : 218.16 * (Y3 * (e * e) / 437) * (W * A) ≤ 1 / 2 * (Y3 * (e * e) * (W * A)) := by
    have : 0 ≤ Y3 * (e * e) * (W * A) :=
      mul_nonneg (mul_nonneg hY3 (mul_nonneg he he)) hWA
    nlinarith
  have t1 : (2 * T * K) * (Y3 * (e * W0 * A / 2)) ≤ (2 * T * K) * (Y3 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hY3) hTK.le
  have t2 : (2 * T * K) * (Y3 * (e * W0 * A / 2)) = Y3 * e * A * (T * K * W0) := by ring
  have t3 : Y3 * e * A * (W * e / 2) ≤ Y3 * e * A * (T * K * W0) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hY3 he) hA.le)
  have hfin : (2 * T * K) * (3 * (101 / 100 * (M * (a * A)))) ≤ (2 * T * K) * (Y3 * R) := by
    have u1 := mul_le_mul_of_nonneg_left s1 hTK.le
    nlinarith
  exact le_of_mul_le_mul_left hfin hTK


/-- Box geometry and window bounds for the pair shift `pairSh w₁ w₂ (d−1)`: `BoxGeom`; the upper
bound `m R ≤ ε M a₁ᵈ/6` on `[R_min,R_n]`; the lower bound `M a₁ᵈ L_N(1/3,−1/5) ≤ m R` for
non-adjacent bins; and `3·1.01 M a₁ᵈ ≤ (y/2)³ R` (used for adjacent bins). -/
theorem PolyCtx.pair_window (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    ∃ W₀ Δ Rmin : ℕ, C.BoxGeom (C.P.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.P.d - 1)) ∧
      (∀ R : ℕ, R ≤ boxRn₀ (C.P.d - 1) w₁.1 (-w₁.2) W₀ →
        (pairM w₁ w₂ : ℝ) * R ≤
          exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6) ∧
      (¬ AdjBins (C.P.slopeBin w₁) (C.P.slopeBin w₂) →
        ∀ R : ℕ, Rmin ≤ R →
          (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ pairM w₁ w₂ * R) ∧
      (∀ R : ℕ, Rmin ≤ R →
        3 * (101 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d)) ≤
          (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * R) := by
  classical
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨hab1, -⟩ := Params.root_fst_upper_bounds hP hL hq hw₁
  obtain ⟨hab2, -⟩ := Params.root_fst_upper_bounds hP hL hq hw₂
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  have hU := hL.U
  obtain ⟨hMb0, hMb⟩ := Params.Mbins_le hP hL
  have hMW := Params.M_le_W hP hL
  obtain ⟨hy18, -⟩ := C.root_y_bounds hP hL hq hw₁
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  have hWM : (C.P.W : ℝ) ≤ C.P.M := by
    have : C.P.W ≤ C.P.M := by unfold Params.W; exact Nat.div_le_self _ _
    exact_mod_cast this
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = w₂.1.natAbs + w₂.2.natAbs := ⟨_, rfl⟩
  have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
  have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
  have h31r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
  have h32r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
  have ha1p : (0 : ℝ) < w₁.1 := by linarith only [h31r, hb1p]
  have ha2p : (0 : ℝ) < w₂.1 := by linarith only [h32r, hb2p]
  have h7502r : (750 : ℝ) ≤ w₂.1 := by exact_mod_cast h7502
  have hKr : (K : ℝ) = (w₂.1 : ℝ) + w₂.2 := by
    rw [hKdef, Nat.cast_add, natAbs_cast_eq_abs, natAbs_cast_eq_abs, abs_of_pos ha2p,
        abs_of_pos hb2p]
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by rw [hKr]; linarith only [h7502r, hb2p]
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by rw [hKr]; linarith only [ha2p, hb2p]
  have hK34 : 3 * (K : ℝ) ≤ 4 * w₂.1 := by rw [hKr]; linarith only [h32r]
  have hKa : (w₂.1 : ℝ) ≤ K := by rw [hKr]; linarith only [hb2p]
  have hexp4 : (4 : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4) := by
    have := add_one_le_exp (Lambda23 (C.P.N : ℝ) / 4); linarith only [this, hm8]
  have hKe : (K : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := by
    have : exp (Lambda23 (C.P.N : ℝ) / 2) =
        exp (Lambda23 (C.P.N : ℝ) / 4) * exp (Lambda23 (C.P.N : ℝ) / 4) := by
      rw [← exp_add]; congr 1; ring
    rw [this]
    linarith only [mul_le_mul_of_nonneg_left hexp4 (exp_pos (Lambda23 (C.P.N : ℝ) / 4)).le,
      hK34, hae2, exp_pos (Lambda23 (C.P.N : ℝ) / 4)]
  have hd2' : 2 ≤ C.P.d := by
    have hdd := hd1
    have : (2 : ℝ) ≤ C.P.d := by linarith only [hdd, hU]
    exact_mod_cast this
  obtain ⟨W₀, Rmin, hbox, hKW, hWe, ⟨hT1, hTle⟩, hRm, hRn⟩ :=
    C.boxPar_exists hP hL hb1 h31 hg1 h7501
    hae1 (C.P.d - 1) K (by omega) (Nat.sub_le _ _) hK1 hKe (C.pairSh w₁ w₂ (C.P.d - 1))
    (fun W₀ v hv => by rw [hKdef]; exact C.pairSh_linf w₁ w₂ _ W₀ v hv)
  have hRmin1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
  have hε0 := exp_pos (-29 * C.P.llN ^ 2)
  have he0 := exp_pos (-32 * C.P.llN ^ 2)
  have he18 : 18 * exp (-32 * C.P.llN ^ 2) ≤ exp (-29 * C.P.llN ^ 2) := by
    have h32 : exp (-32 * C.P.llN ^ 2) = exp (-29 * C.P.llN ^ 2) * exp (-3 * C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3s : exp (-3 * C.P.llN ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
    rw [h32]
    linarith only [mul_le_mul_of_nonneg_left h3s hε0.le, hε0]
  have hMpos : (0 : ℝ) < C.P.M := by linarith only [hM0]
  have hA1 : (1 : ℝ) ≤ (w₁.1 : ℝ) ^ (C.P.d - 1) := by
    have : (1 : ℝ) ≤ w₁.1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ w₁.1)
    exact one_le_pow₀ this
  have hpow : (w₁.1 : ℝ) ^ C.P.d = w₁.1 * (w₁.1 : ℝ) ^ (C.P.d - 1) := by
    have hd : C.P.d = C.P.d - 1 + 1 := by omega
    conv_lhs => rw [hd]
    exact pow_succ' _ _
  have hpair_le : (pairM w₁ w₂ : ℝ) ≤ 2 * w₁.1 * K := by
    linarith only [hMle, mul_le_mul_of_nonneg_left hKa ha1p.le, mul_pos ha1p hKpos]
  have hT0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 := by linarith only [hT1]
  have hlll' : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hlll
  have hll' : 105 ≤ C.P.llN := hll
  have hl9 : (10 : ℝ) ^ 9 ≤ Lambda13 (C.P.N : ℝ) := by
    have : (10 : ℝ) ^ 4 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll']
    linarith only [hlll', this]
  have hℓ1 : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll']
  have hl3m : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]
    linarith only [mul_nonneg (sub_nonneg.2 hU)
      (by linarith only [hl] : (0 : ℝ) ≤ Lambda13 (C.P.N : ℝ))]
  have hee : exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) = exp (-64 * C.P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨W₀, K * W₀, Rmin, hbox, ?_, ?_, ?_⟩
  · -- upper bound
    intro R hR2
    have hRR : (R : ℝ) ≤ 3 / 2 * W₀ * (w₁.1 : ℝ) ^ (C.P.d - 1) := hRn R hR2
    have hup := pairSh_window_upper_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1)) (K :=
        (K : ℝ))
      (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ)) (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (ε := exp (-29 * C.P.llN ^ 2)) (det := (pairM w₁ w₂ : ℝ) / 3) (R := (R : ℝ)) ha1p
      (by linarith only [hA1]) hKpos (by positivity) (by linarith only [hpair_le]) hRR
      (Nat.cast_nonneg R)
      (Nat.cast_nonneg W₀) hKW hWM he0.le hMpos.le he18
    rw [hpow]
    linarith only [hup]
  · -- lower bound (non-adjacent bins)
    intro hna R hR
    have hna' := hna
    unfold AdjBins Params.slopeBin at hna'
    have hr1 : 3 ≤ (w₁.1 : ℝ) / w₁.2 := (le_div_iff₀ hb1p).2 (by linarith only [h31r])
    have hr2 : 3 ≤ (w₂.1 : ℝ) / w₂.2 := (le_div_iff₀ hb2p).2 (by linarith only [h32r])
    have hbins := le_abs_det_of_not_adjBins hb1p hb2p hMb0 hr1 hr2 hna'
    rw [div_mul_cancel₀ _ hb1p.ne', div_mul_cancel₀ _ hb2p.ne'] at hbins
    have hM3 : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    have hdet15 : 15 * (w₁.1 : ℝ) * w₂.1 ≤ 64 * (C.P.Mbins : ℝ) * pairM w₁ w₂ := by
      have h8 : (w₁.1 : ℝ) * w₂.1 ≤ 64 * ((w₁.2 : ℝ) * w₂.2) := by
        have := mul_le_mul hab1 hab2 ha2p.le (by linarith only [hb1p])
        linarith only [this]
      rw [hM3]
      linarith only [h8, hbins]
    have hkeyF : 820 * (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) *
        exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) ≤
        exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
      have hLm : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
      have hLm0 := (exp_pos (-1 / 5 * Lambda13 (C.P.N : ℝ))).le
      have hE0 := (exp_pos (30 * (C.P.llN + 1) ^ 2)).le
      have h1 : (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) ≤
          exp (0.191 * Lambda13 (C.P.N : ℝ)) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200)) :=
        mul_le_mul hMb hTle hT0.le (exp_pos _).le
      have h4 : (27880 : ℝ) ≤ exp 27879 := by linarith only [add_one_le_exp (27879 : ℝ)]
      have hA1 := exp_pos (0.191 * Lambda13 (C.P.N : ℝ))
      have hA2 := exp_pos (Lambda13 (C.P.N : ℝ) / 200)
      calc 820 * (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5)
          = 820 * ((C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0)) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) := by ring
        _ ≤ 820 * (exp (0.191 * Lambda13 (C.P.N : ℝ)) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) := by
            rw [hLm]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num)) hE0) hLm0
        _ = 27880 * exp (0.191 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 200) *
            exp (30 * (C.P.llN + 1) ^ 2) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := by
            rw [hLm]; ring
        _ ≤ exp 27879 * exp (0.191 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 200) *
            exp (30 * (C.P.llN + 1) ^ 2) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4 hA1.le) hA2.le) hE0) hLm0
        _ = exp (27879 + 0.191 * Lambda13 (C.P.N : ℝ) + Lambda13 (C.P.N : ℝ) / 200 +
              30 * (C.P.llN + 1) ^ 2 + -1 / 5 * Lambda13 (C.P.N : ℝ)) := by
            rw [exp_add, exp_add, exp_add, exp_add]
        _ ≤ exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
            rw [hee]
            exact exp_le_exp.2 (by linarith only [hlll', hll', sq_nonneg C.P.llN])
    have hlow := pairSh_window_lower_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1))
      (a₂ := (w₂.1 : ℝ)) (K := (K : ℝ)) (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ))
      (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (T := ((C.P.d : ℝ) + 1) * C.P.Λ0) (Mb := (C.P.Mbins : ℝ))
      (E := exp (30 * (C.P.llN + 1) ^ 2)) (Lm := L13 C.P.N (-1 / 5)) (m := (pairM w₁ w₂ : ℝ))
      (Rmin := (Rmin : ℝ)) ha1p (by linarith only [hA1]) hKpos hT0 hMb0 (exp_pos _).le
      (exp_pos _).le
      he0.le (Nat.cast_nonneg _) (Nat.cast_nonneg W₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hMpos.le hdet15 hK34 hRm hWe hMW hkeyF
    have hR' : (Rmin : ℝ) ≤ R := by exact_mod_cast hR
    have hm0 : (0 : ℝ) ≤ pairM w₁ w₂ := Nat.cast_nonneg _
    rw [hpow]
    linarith only [hlow, mul_le_mul_of_nonneg_left hR' hm0]
  · -- adjacent bins
    intro R hR
    obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
    obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
    have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := lt_of_lt_of_le (by positivity) hy2
    have hyh : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) / 2 := half_pos hy0
    have e3 : (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 =
        exp (3 * log (((C.tuned0 w₁).2 : ℝ) / 2)) := by
      rw [show (3 : ℝ) * log (((C.tuned0 w₁).2 : ℝ) / 2) =
        ((3 : ℕ) : ℝ) * log (((C.tuned0 w₁).2 : ℝ) / 2) by norm_num, exp_nat_mul,
        exp_log hyh]
    have hlog2 : log (((C.tuned0 w₁).2 : ℝ) / 2) = log ((C.tuned0 w₁).2 : ℝ) - log 2 :=
      log_div hy0.ne' (by norm_num)
    have hY3 : exp (0.54 * Lambda23 (C.P.N : ℝ) - 3) ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := by
      rw [e3]
      exact exp_le_exp.2 (by rw [hlog2]; linarith only [hy18, log_two_lt_d9])
    have hY3pos : 0 ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := by positivity
    have hKb : (K : ℝ) ≤ 4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4) := by linarith only [hK34, hae2]
    have hEpos := exp_pos (30 * (C.P.llN + 1) ^ 2)
    have hkeyA : 437 * exp (30 * (C.P.llN + 1) ^ 2) * (w₁.1 : ℝ) *
        (((C.P.d : ℝ) + 1) * C.P.Λ0) * K ≤
        (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * (exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2)) := by
      have h1 : (w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) ≤
          exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200)) :=
        mul_le_mul hae1 hTle hT0.le (exp_pos _).le
      have h2 : (w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K ≤
          (exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
            (4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4)) :=
        mul_le_mul h1 hKb hKpos.le (by positivity)
      have h4 : (19811 : ℝ) ≤ exp 19811 := by linarith only [add_one_le_exp (19811 : ℝ)]
      have hA1 := exp_pos (Lambda23 (C.P.N : ℝ) / 4)
      have hA2 := exp_pos (Lambda13 (C.P.N : ℝ) / 200)
      calc 437 * exp (30 * (C.P.llN + 1) ^ 2) * (w₁.1 : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * K
          = 437 * exp (30 * (C.P.llN + 1) ^ 2) *
            ((w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K) := by ring
        _ ≤ 437 * exp (30 * (C.P.llN + 1) ^ 2) *
            ((exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
              (4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (437 * 34 * (4 / 3)) * exp (30 * (C.P.llN + 1) ^ 2) * exp (Lambda23 (C.P.N : ℝ) / 4) *
            exp (Lambda13 (C.P.N : ℝ) / 200) * exp (Lambda23 (C.P.N : ℝ) / 4) := by ring
        _ ≤ exp 19811 * exp (30 * (C.P.llN + 1) ^ 2) * exp (Lambda23 (C.P.N : ℝ) / 4) *
            exp (Lambda13 (C.P.N : ℝ) / 200) * exp (Lambda23 (C.P.N : ℝ) / 4) := by
            have hc : (437 * 34 * (4 / 3) : ℝ) ≤ exp 19811 := by
              linarith only [add_one_le_exp (19811 : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hEpos.le) hA1.le)
              hA2.le) hA1.le
        _ = exp (19811 + 30 * (C.P.llN + 1) ^ 2 + Lambda23 (C.P.N : ℝ) / 4 +
              Lambda13 (C.P.N : ℝ) / 200 + Lambda23 (C.P.N : ℝ) / 4) := by
            rw [exp_add, exp_add, exp_add, exp_add]
        _ ≤ exp (0.54 * Lambda23 (C.P.N : ℝ) - 3) * exp (-64 * C.P.llN ^ 2) := by
            rw [← exp_add]
            exact exp_le_exp.2 (by linarith only [hlll', hl3m, hll', sq_nonneg C.P.llN, hm8])
        _ ≤ _ := by
            rw [hee]
            exact mul_le_mul_of_nonneg_right hY3 (exp_pos _).le
    have hRm' : exp (-32 * C.P.llN ^ 2) * W₀ * (w₁.1 : ℝ) ^ (C.P.d - 1) ≤ 2 * (R : ℝ) := by
      have : (Rmin : ℝ) ≤ R := by exact_mod_cast hR
      linarith only [this, hRm]
    have := adjBins_window_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1)) (K := (K : ℝ))
      (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ)) (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (T := ((C.P.d : ℝ) + 1) * C.P.Λ0) (E := exp (30 * (C.P.llN + 1) ^ 2))
      (Y3 := (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3) (R := (R : ℝ)) ha1p (by linarith only [hA1]) hKpos hT0
      hEpos.le (Nat.cast_nonneg _) (Nat.cast_nonneg W₀) he0.le hY3pos hMpos.le hRm' hWe hMW
      hkeyA
    rw [hpow]
    exact this


/-! #### Exceptional cores, and the adjacent-bin clause -/

/-- If `q₀ ∣ f_{c̃}(a₁)` then `q₀ ∣ f_{c̃+δ}(a₁)` for every pair shift `δ`, and `w̃(f) = 0`. -/
theorem PolyCtx.pair_vanish (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂)
    {c : C.Vec} (hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) (v : Fin (C.P.d - 1 + 1) → ℤ) :
    C.X0a w₁ (c + C.pairSh w₁ w₂ (C.P.d - 1) v) = 0 := by
  classical
  obtain ⟨t, ht0, hMt, -, -, -⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨-, hylt⟩ := C.root_y_bounds hP hL hq hw₁
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hd1 := (Params.d_near hP hL).1
  have hU := hL.U
  have hd : C.d = (C.P.d - 1) + 1 := by
    have : (1 : ℝ) ≤ C.P.d := by linarith
    have : 1 ≤ C.P.d := by exact_mod_cast this
    show C.P.d = (C.P.d - 1) + 1
    omega
  have hS := C.pairSh_S1 (C.P.d - 1) hd w₁ w₂ v
  have hfa := C.f_add c (C.pairSh w₁ w₂ (C.P.d - 1) v) w₁.1 w₁.2
  have hdvf : (q₀ : ℤ) ∣ C.f (c + C.pairSh w₁ w₂ (C.P.d - 1) v) w₁.1 w₁.2 := by
    rw [hfa, hS]
    refine dvd_add hdv (Dvd.dvd.mul_right ?_ _)
    rw [hMt]
    push_cast
    exact dvd_mul_right _ _
  unfold PolyCtx.X0a
  rw [wt_eq_zero_of_prime_dvd hqp hylt _ hdvf]
  simp

/-- Size, positivity and `gcd` facts for the pair modulus. -/
theorem PolyCtx.pair_gcd_N (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    0 < pairM w₁ w₂ ∧ pairM w₁ w₂ ≤ C.P.N ∧
      ∀ z0 : ℕ, ¬ q₀ ∣ z0 →
        (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
  classical
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hm0 : 0 < pairM w₁ w₂ := by
    rw [hMt]; exact Nat.mul_pos hqp.pos (by omega)
  refine ⟨hm0, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < C.P.N := by
      have := hP.four_le_N
      have : (0 : ℕ) < C.P.N := by omega
      exact_mod_cast this
    have hscale := hL.scales.1
    have hU := hL.U
    obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
    have h1 : (pairM w₁ w₂ : ℝ) ≤ (C.P.N : ℝ) := by
      calc (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := hMexp
        _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hscale, hm8, hU])
        _ = C.P.N := exp_log hNpos
    exact_mod_cast h1
  · intro z0 hnot
    have hle := gcd_le_cofactor_of_not_dvd hqp hMt ht0 hnot
    have h1 : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ 3 * t := by exact_mod_cast hle
    have hyS : exp (17 * Lambda13 (C.P.N : ℝ) * ((3 : ℝ) / 10)) ≤
        ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [rpow_def_of_pos hy0]
      exact exp_le_exp.2 (by
        linarith only [mul_le_mul_of_nonneg_right hly (by norm_num : (0 : ℝ) ≤ 3 / 10)])
    exact h1.trans (ht3.trans ((exp_le_exp.2 (by linarith)).trans hyS))

/-- `exists_pairSh_boxGeom_APHyp`, case `q₀ ∤ f_c(a₁)`: the per-`R` clause. -/
theorem PolyCtx.adj_clause (C : PolyCtx) (_hP : C.P.Spec) (hL : LargeN C.P.N) {w₁ : ℤ × ℤ}
    {z0 R m : ℕ} (hm : 0 < m)
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d))
    (hD : 0 < (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) (hR1 : 1 ≤ R)
    (hRu : (m : ℝ) * R ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6)
    (hA : 3 * (101 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d)) ≤
      (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * R) :
    1 ≤ R ∧ 6 * m * ((z0 : ℝ) / (2 * m * R : ℝ)) ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) ∧
      (2 * m * R : ℝ) ≤ z0 / 2 := by
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hεD : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) ≤
      1 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := mul_le_mul_of_nonneg_right hε hD.le
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hRpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have hm' := hmpos.ne'
  have hR' := hRpos.ne'
  refine ⟨hR1, ?_, ?_⟩
  · have e : 6 * (m : ℝ) * ((z0 : ℝ) / (2 * m * R : ℝ)) = 3 * z0 / R := by
      field_simp; ring
    rw [e, div_le_iff₀ hRpos]
    have e2 : (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) = (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := rfl
    rw [e2]
    linarith
  · linarith

/-! #### Sorried geometric inputs (paper `3083–3128`): box directions, windows and AP parameters -/

/-- `Z₀(B̃) ≠ 0` and `Z₀(L̃_N ∩ B̃) ≠ 0` (non-degeneracy of both laws). -/
theorem lemma_4_4_2_Z0_ne : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ lap : Bool,
    C.Z0 (C.U0 lap) ≠ 0 := by
  refine LN_mass.mono fun P _ h => ?_
  intro C hCP hHyp lap
  have hpos : 0 < C.Z0 C.Bt := by
    unfold PolyCtx.Z0
    exact Finset.sum_pos' (fun c _ => C.GLap_nonneg c)
      ⟨0, C.zero_mem_Bt, C.GLap_pos C.zero_mem_Bt⟩
  cases lap
  · have hU0 : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU0]
    exact hpos.ne'
  · have hU0 : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU0]
    intro h0
    have hle := h C hCP hHyp
    rw [h0, mul_zero] at hle
    linarith

/-- **Evaluation data for the transfer `P₀ → P_Lap`** (Lemma 4.2(3)(c) at `r = 0`, no conditioning):
the data `V` of Lemma 4.2(3) with evaluation points `a₁, a₂` (a single point if `a₁ = a₂`), no
special
prime, such that `V.slice 0 w = B̃`, `B̃ ∩ B̃_core ≠ ∅`, and `V.Hyp` holds (`V.Hyp`: `R ≤ 2 ≤
(J+1)/2 + 3`;
non-proportionality of distinct `a₁, a₂ ∈ B_{q₀}`; `gcd(a,b) = 1`, `3b ≤ a`, `b ≥ 1` from `B_q`;
`∏ 2a ≤ L_N(2/3, 0.80)` from `a ≤ L_N(1/3,…)`; `gcd(a g₁ − b g₀, N) = 1` since `q₀ ∤ N`-roots are
`N`-coprime). Same shape as `exists_evalData_of_nodeSetting`. -/
theorem exists_evalData_Rq0 : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀, C.RootSetting q₀ →
    ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      ∃ (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (i j : Fin V.R), V.Hyp ∧ r ≤ V.R ∧
        V.slice r w = C.Bt ∧ (V.slice r w ∩ C.Bcore).Nonempty ∧
        ∀ c, V.E c i = C.f c w₁.1 w₁.2 ∧ V.E c j = C.f c w₂.1 w₂.2 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₁ hw₁ w₂ hw₂
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨hN1, -, -⟩ := (Finset.mem_filter.1 hw₁).2
  obtain ⟨hN2, -, -⟩ := (Finset.mem_filter.1 hw₂).2
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have pt1 : Int.gcd w₁.1 w₁.2 = 1 ∧ 3 * w₁.2 ≤ w₁.1 ∧ 1 ≤ w₁.2 := ⟨hg1, h31, by omega⟩
  have pt2 : Int.gcd w₂.1 w₂.2 = 1 ∧ 3 * w₂.2 ≤ w₂.1 ∧ 1 ≤ w₂.2 := ⟨hg2, h32, by omega⟩
  have ha1 : (1 : ℝ) ≤ w₁.1 := by
    have : (1 : ℤ) ≤ w₁.1 := by omega
    exact_mod_cast this
  have ha2 : (1 : ℝ) ≤ w₂.1 := by
    have : (1 : ℤ) ≤ w₂.1 := by omega
    exact_mod_cast this
  obtain ⟨hp2, hp1⟩ := prod_two_mul_le_exp_of_le hm8 ha1 ha2 hae1 hae2
  by_cases heq : w₁ = w₂
  · have hE1 : ∀ c : C.Vec, (⟨1, fun _ => w₁, none⟩ : EvalData C).E c 0 = C.f c w₁.1 w₁.2 :=
      fun c => rfl
    refine ⟨⟨1, fun _ => w₁, none⟩, 0, fun _ => 0, (0 : Fin 1), (0 : Fin 1), ?_, Nat.zero_le _,
      ?_, ?_, fun c => ⟨hE1 c, by subst heq; exact hE1 c⟩⟩
    · refine C.evalData_Hyp (by norm_num) (fun _ => w₁)
        (fun s t hst => absurd (Subsingleton.elim s t) hst) (fun _ => pt1) ?_ (fun _ => hN1)
      rw [Fin.prod_univ_one]
      show ((2 * w₁.1 : ℤ) : ℝ) ≤ exp (0.80 * Lambda23 (C.P.N : ℝ))
      push_cast
      exact hp1
    · exact EvalData.slice_zero_none _ rfl _
    · exact EvalData.slice_zero_core _ rfl _
  · have hcross : w₁.1 * w₂.2 ≠ w₁.2 * w₂.1 := by
      intro h
      apply heq
      exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) hg1 hg2
        (by linarith)
    refine ⟨⟨2, ![w₁, w₂], none⟩, 0, fun _ => 0, (0 : Fin 2), (1 : Fin 2), ?_, Nat.zero_le _,
      ?_, ?_, fun c => ⟨rfl, rfl⟩⟩
    · refine C.evalData_Hyp (by norm_num) ![w₁, w₂] ?_
        (Fin.forall_fin_two.2 ⟨pt1, pt2⟩) ?_ (Fin.forall_fin_two.2 ⟨hN1, hN2⟩)
      · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hcross⟩,
          Fin.forall_fin_two.2 ⟨fun _ (h : w₂.1 * w₁.2 = w₂.2 * w₁.1) => hcross (by linarith),
            fun h => absurd rfl h⟩⟩
      · rw [Fin.prod_univ_two]
        show ((2 * w₁.1 * (2 * w₂.1) : ℤ) : ℝ) ≤ exp (0.80 * Lambda23 (C.P.N : ℝ))
        push_cast
        exact hp2
    · exact EvalData.slice_zero_none _ rfl _
    · exact EvalData.slice_zero_core _ rfl _

/-- **Transfer `P₀ → P_Lap`** (PDF p. 38, Lemma 4.2(3)(c)): for any `[0,1]`-valued function
of `f_{c̃}(a₁), f_{c̃}(a₂)`, `a₁, a₂ ∈ R_{q₀}` (`a₁ = a₂` allowed),
`|E_{P_Lap(·|L̃_N ∩ B̃)} − E_{P₀(·|B̃)}| ≤ 2ε E_{P₀} + 5ε`, `ε = L_N(1/3,−5)`. -/
theorem abs_E0_LNBt_sub_E0_Bt_le_of_Rq0 : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      ∀ g : ℤ → ℤ → ℝ, (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
        |C.E0 C.LNBt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
            C.E0 C.Bt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
          2 * L13 P.N (-5) * C.E0 C.Bt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
            5 * L13 P.N (-5) := by
  refine (exists_evalData_Rq0.and lemma_4_2_3).mono ?_
  rintro P hP ⟨hev, h423⟩ C hCP q₀ hR w₁ hw₁ w₂ hw₂ g hg
  obtain ⟨V, r, w, i, j, hVH, hr, hsl, hne, hE⟩ := hev C hCP q₀ hR w₁ hw₁ w₂ hw₂
  have h := (h423 C hCP hR.1 V hVH w).2.2 r hr hne (fun x => g (x i) (x j)) (fun x => hg _ _)
  have hφ : (fun x : Fin V.R → ℤ => g (x i) (x j)) ∘ V.E =
      fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2) := by
    funext c
    show g (V.E c i) (V.E c j) = g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)
    rw [(hE c).1, (hE c).2]
  rw [hφ, hsl, Finset.inter_eq_right.2 C.LNBt_subset] at h
  exact h

/-- **Box geometry for the first moment** (PDF p. 37): shifting `c̃` by `3∑ wₛ X^s(−Y)^{d−s}`,
`w ∼ Unif([−W₀,W₀]^{d+1})` (`n = d`, `sh = id`, `m_AP = 3`, `S_d(w) = ∑ wₛ aˢ(−b')^{d−s}` with
`b' = −b`): there are `W₀` (`≈ e^{−32(ln ln N)²}W/((d+1)Λ₀)`), `Δ = W₀` and
`R_min = ⌊e^{−32(ln ln N)²}W₀ aᵈ⌋` such that `BoxGeom` holds and, for every core `c̃`,
`z₀ = f_{c̃}(a) ≈ M aᵈ` and `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]` for all `R ∈ [R_min, R_n]`,
i.e.
the hypotheses of Lemma 3.5(4)(a) hold. -/
theorem exists_idShift_boxGeom_APAsympHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ W₀ Δ Rmin : ℕ,
      C.BoxGeom C.d w.1 (-w.2) W₀ Rmin Δ (fun v => v) ∧
      ∀ c ∈ C.Bcore, ∃ z0 : ℕ, (z0 : ℤ) = C.f c w.1 w.2 ∧
        (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
          APAsympHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R 3) ∧
        |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
          exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w hw
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb, h3, h750, hg, hae, -⟩ := Params.root_geom hP hL hq hw
  obtain ⟨W₀, Rmin, hbox, hwin⟩ := C.dirId_exists hP hL hb h3 hg h750 hae
  refine ⟨W₀, W₀, Rmin, hbox, ?_⟩
  intro c hc
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb h3 hc
  refine ⟨z0, hz0, ?_, hzc⟩
  intro R hR1 hR2
  obtain ⟨hRu, hRl⟩ := hwin R hR1 hR2
  exact C.apAsympHyp_root_three hP hL hq hw hzc hRu hRl

/-- **Box geometry for non-adjacent pairs** (PDF p. 37): the shift
`σ(b₂X − a₂Y)·∑ⱼ qⱼ Xʲ Y^{d−1−j}`, `q ∼ Unif([−W₀,W₀]^d)` (`n = d − 1`, `sh = pairSh`) fixes
`f(a₂)` and
moves `f(a₁)` by `m₂·S_{d−1}(q)`, `m₂ = 3|b₂a₁ − a₂b₁|` (`pairM`), which is free of `S_bad`
(`q₀ ∉ Q_exc`, `|b₂a₁ − a₂b₁|/q₀ ≤ L_N(1/3,4.01) < y_{2,a₁}`); `H/X₀ ≥ L_N(1/3,−0.195)` on `R ≥
R_min`.

**Cores with `q₀ ∣ f_{c̃}(a₁)` are excluded** (the paper treats them separately, p. 37): for them
the per-core claim is false. `q₀ ∣ pairM w₁ w₂` (both points lie in `Λ_{q₀,r}`, so
`q₀ ∣ a₁b₂ − a₂b₁`), but `APAsympHyp` asks `gcd(z₀, m_AP) ≤ y^{3/10}` for *every* core `c̃`, and
some core has `q₀ ∣ z₀ = f_{c̃}(a₁)` (take `c̃ = k e_d`, `|k| ≤ W/4`,
`3k a₁ᵈ ≡ −f₀(a₁) (mod q₀)`; `q₀ ∤ 3a₁` and `W/4 > Q₀`), where `gcd ≥ q₀ > Q₀^{3/10} ≥ y^{3/10}`.
So the per-core clause is claimed only for `¬ (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2`, and the consumer treats
`q₀ ∣ f_{c̃}(a₁)` separately: then `q₀ ∣ f_{c̃+δ}(a₁)` for every shift `δ` (as `q₀ ∣ m₂`) and
`w̃_{y,u}(n) = 0` when a prime `q₀ > y` divides `n`, so `X_{a₁}^{(0)}(c̃ + δ) = 0`. -/
theorem exists_pairSh_boxGeom_APAsympHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ →
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        ∃ W₀ Δ Rmin : ℕ,
          C.BoxGeom (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.d - 1)) ∧
          ∀ c ∈ C.Bcore,
            (¬ ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) → ∃ z0 : ℕ, (z0 : ℤ) = C.f c w₁.1 w₁.2 ∧
              (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
                APAsympHyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 R (pairM w₁ w₂)) ∧
              |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
                exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d)) ∧
            ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2 →
              ∀ v ∈ boxZ (C.d - 1) W₀, C.X0a w₁ (c + C.pairSh w₁ w₂ (C.d - 1) v) = 0) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  have hq := hR.2.2
  obtain ⟨W₀, Δ, Rmin, hbox, hU, hLw, hA⟩ := C.pair_window hP hL hq hw₁ hw₂ hne
  refine ⟨W₀, Δ, Rmin, hbox, ?_⟩
  intro c hc
  refine ⟨fun hdv => ?_, fun hdv v hv => C.pair_vanish hP hL hq hw₁ hw₂ hne hdv v⟩
  obtain ⟨hb1, h31, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb1 h31 hc
  have hnot : ¬ q₀ ∣ z0 := fun h => hdv (by
    rw [← hz0]; exact_mod_cast Int.natCast_dvd_natCast.2 h)
  refine ⟨z0, hz0, fun R hR1 hR2 => ?_, hzc⟩
  exact C.far_clause hP hL hq hw₁ hw₂ hne hnot hzc (hU R hR2) (hLw hna R hR1)

/-- **Box geometry for adjacent pairs** (PDF p. 37): as above, with the hypotheses of
Lemma 3.5(4)(b) for `u′ = 2` (`(y_{2,a₁}/2)³ ≥ L_N(2/3, 0.55) ≫ 6m₂(z₀/H)`), for all `R ∈ [R_min,
R_n]`.

**Cores with `q₀ ∣ f_{c̃}(a₁)` are excluded**, for the same reason as
`exists_pairSh_boxGeom_APAsympHyp`
(`APHyp` contains `gcd(z₀, m₂) ≤ y^{3/10}`, false for the cores with `q₀ ∣ f_{c̃}(a₁)`), and
treated the same way. -/
theorem exists_pairSh_boxGeom_APHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ →
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        ∃ W₀ Δ Rmin : ℕ,
          C.BoxGeom (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.d - 1)) ∧
          ∀ c ∈ C.Bcore,
            (¬ ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) → ∃ z0 : ℕ, (z0 : ℤ) = C.f c w₁.1 w₁.2 ∧
              APHyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) ∧
              (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
                1 ≤ R ∧
                6 * (pairM w₁ w₂) * ((z0 : ℝ) / (2 * (pairM w₁ w₂) * R : ℝ)) ≤
                  (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) ∧
                (2 * (pairM w₁ w₂) * R : ℝ) ≤ z0 / 2) ∧
              |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
                exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d)) ∧
            ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2 →
              ∀ v ∈ boxZ (C.d - 1) W₀, C.X0a w₁ (c + C.pairSh w₁ w₂ (C.d - 1) v) = 0) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₂ hw₂ w₁ hw₁
  subst hCP
  have hq := hR.2.2
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ := Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  have hne : w₁ ≠ w₂ := Finset.ne_of_mem_erase (Finset.mem_filter.1 hw₁).1
  obtain ⟨W₀, Δ, Rmin, hbox, hU, -, hA⟩ := C.pair_window hP hL hq hw₁R hw₂ hne
  obtain ⟨hm0, hmN, hgcdf⟩ := C.pair_gcd_N hP hL hq hw₁R hw₂ hne
  refine ⟨W₀, Δ, Rmin, hbox, ?_⟩
  intro c hc
  refine ⟨fun hdv => ?_, fun hdv v hv => C.pair_vanish hP hL hq hw₁R hw₂ hne hdv v⟩
  obtain ⟨hb1, h31, -⟩ := Params.root_geom hP hL hq hw₁R
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb1 h31 hc
  have hnot : ¬ q₀ ∣ z0 := fun h => hdv (by
    rw [← hz0]; exact_mod_cast Int.natCast_dvd_natCast.2 h)
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁R
  refine ⟨z0, hz0, ?_, ?_, hzc⟩
  · unfold APHyp
    exact ⟨hadm, omega_le_two_log hm0 hmN, hgcdf z0 hnot, C.ap_pt hP hL hq hw₁R hzc⟩
  · intro R hR1 hR2
    have hRm1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
    exact C.adj_clause hP hL hm0 hzc hD (hRm1.trans hR1) (hU R hR2) (hA R hR1)

open Classical in
/-- **Box geometry for `E_sk^{(0)}`** (PDF p. 37): `n = d`, `sh = id`, `m_AP = 3`, `Y_forb = 1`,
`u′ = 1`; the hypotheses of Lemma 3.6(3) hold at `z₀ = f_{c̃}(a)` for every core `c̃` and every
`R ∈ [R_min, R_n]`. -/
theorem exists_idShift_boxGeom_BadChildHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ W₀ Δ Rmin : ℕ,
      C.BoxGeom C.d w.1 (-w.2) W₀ Rmin Δ (fun v => v) ∧
      ∀ c ∈ C.Bcore, ∃ z0 : ℕ, (z0 : ℤ) = C.f c w.1 w.2 ∧
        (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
          BadChildHyp P (C.tuned0 w).2 (C.tuned0 w).1 w.1 w.2 1 z0 R 3 1) ∧
        |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
          exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w hw
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb, h3, h750, hg, hae, -⟩ := Params.root_geom hP hL hq hw
  obtain ⟨W₀, Rmin, hbox, hwin⟩ := C.dirId_exists hP hL hb h3 hg h750 hae
  refine ⟨W₀, W₀, Rmin, hbox, ?_⟩
  intro c hc
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb h3 hc
  refine ⟨z0, hz0, ?_, hzc⟩
  intro R hR1 hR2
  obtain ⟨hRu, hRl⟩ := hwin R hR1 hR2
  have hRm1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
  exact C.esk_three hP hL hq hw hzc (hRm1.trans hR1) hRu hRl

/-! #### Pure arithmetic for the box bounds and the `P_Lap` transfer -/

/-- From the box-window upper bound to a pointwise bound. -/
theorem box_up_alg {A hi H e r x : ℝ} (hx0 : 0 ≤ x) (_hx : x ≤ 1 / 100) (hhi : hi ≤ H)
    (hhi0 : 0 ≤ hi) (her : e + r ≤ x / 100) (hA : A ≤ hi * (1 + e + r) + e) :
    A ≤ H * (1 + x / 100) + e := by
  have h1 : hi * (1 + e + r) ≤ hi * (1 + x / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) hhi0
  have h2 : hi * (1 + x / 100) ≤ H * (1 + x / 100) :=
    mul_le_mul_of_nonneg_right hhi (by linarith)
  linarith

/-- From the box-window lower bound to a pointwise bound. -/
theorem box_lo_alg {A lo L e r x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hlo : L ≤ lo)
    (hL0 : 0 ≤ L) (her : e + r ≤ x / 100) (hA : lo * (1 - e - r) - e ≤ A) :
    L * (1 - x / 100) - e ≤ A := by
  have hlo0 : 0 ≤ lo := hL0.trans hlo
  have h1 : lo * (1 - x / 100) ≤ lo * (1 - e - r) :=
    mul_le_mul_of_nonneg_left (by linarith) hlo0
  have h2 : L * (1 - x / 100) ≤ lo * (1 - x / 100) :=
    mul_le_mul_of_nonneg_right hlo (by linarith)
  linarith

theorem box_coef_up {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) :
    (1 + 11 / 10 * x) * (1 + x / 100) ≤ 1 + 6 / 5 * x := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx)]

theorem box_coef_lo {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) :
    1 - 6 / 5 * x ≤ (1 - 11 / 10 * x) * (1 - x / 100) := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx)]

/-- Relative closeness of the two laws from the transfer bound. -/
theorem lap_rel_close {EL E0 ε x m : ℝ} (hx0 : 0 ≤ x) (hε1 : ε ≤ x / 10000)
    (hε2 : ε ≤ x * m / 10000) (hm : m ≤ E0) (hE0 : 0 ≤ E0)
    (h : |EL - E0| ≤ 2 * ε * E0 + 5 * ε) : |EL - E0| ≤ x / 1000 * E0 := by
  have a1 : ε * E0 ≤ x / 10000 * E0 := mul_le_mul_of_nonneg_right hε1 hE0
  have a2 : x * m ≤ x * E0 := mul_le_mul_of_nonneg_left hm hx0
  have a3 : 0 ≤ x * E0 := mul_nonneg hx0 hE0
  linarith

/-- Non-adjacent pairs under `P_Lap` from the `P₀` bound, the transfer and the first moments. -/
theorem far_lap_alg {x ε ν1 E20 A0 AL E1L E2L : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ x / 10000) (hν1 : 0 ≤ ν1) (hE20 : 0 ≤ E20)
    (h5 : 5 * ε ≤ x * (ν1 * E20) / 1000) (hA : A0 ≤ (1 + 3 * x) * ν1 * E20)
    (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε) (hE1 : (1 - 3 * x) * ν1 ≤ E1L)
    (hE2 : (1 - x / 1000) * E20 ≤ E2L) : AL ≤ (1 + 8 * x) * E1L * E2L := by
  have hQ : 0 ≤ ν1 * E20 := mul_nonneg hν1 hE20
  have hxx : x * x ≤ x / 100 := by nlinarith
  have hεx : x * ε ≤ x * (x / 10000) := mul_le_mul_of_nonneg_left hε1 hx0
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * ((1 + 3 * x) * ν1 * E20) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have hc1 : (1 + 2 * ε) * (1 + 3 * x) ≤ 1 + 31 / 10 * x := by nlinarith
  have a2 : (1 + 2 * ε) * ((1 + 3 * x) * ν1 * E20) ≤ (1 + 31 / 10 * x) * (ν1 * E20) := by
    have := mul_le_mul_of_nonneg_right hc1 hQ
    nlinarith
  have hAL' : AL ≤ (1 + 31 / 10 * x + x / 1000) * (ν1 * E20) := by nlinarith
  have b1 : 0 ≤ (1 - 3 * x) * ν1 := mul_nonneg (by linarith) hν1
  have b2 : 0 ≤ (1 - x / 1000) * E20 := mul_nonneg (by linarith) hE20
  have b3 : (1 - 3 * x) * ν1 * ((1 - x / 1000) * E20) ≤ E1L * E2L :=
    mul_le_mul hE1 hE2 b2 (b1.trans hE1)
  have hc : 1 + 31 / 10 * x + x / 1000 ≤ (1 + 8 * x) * (1 - 3 * x) * (1 - x / 1000) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx), mul_nonneg (mul_nonneg hx0 hx0) hx0]
  have b4 := mul_le_mul_of_nonneg_right hc hQ
  have b5 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ 1 + 8 * x)
  nlinarith [hAL', b4, b5]

/-- Adjacent pairs under `P_Lap` from the `P₀` bound and the transfer. -/
theorem adj_lap_alg {x ε lN ν1 E20 A0 AL E2L : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ x / 10000) (hlN : (10 : ℝ) ^ 5 ≤ lN) (hν1 : 0 ≤ ν1)
    (hE20 : 0 ≤ E20) (h5 : 5 * ε ≤ x * (ν1 * E20) / 1000)
    (hA : A0 ≤ 20000 * lN ^ 3 * (ν1 * E20)) (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε)
    (hE2 : (1 - x / 1000) * E20 ≤ E2L) : AL ≤ lN ^ 4 * (ν1 * E2L) := by
  have hlN0 : 0 ≤ lN := by linarith
  have hQ : 0 ≤ ν1 * E20 := mul_nonneg hν1 hE20
  have hl3 : 0 ≤ lN ^ 3 := pow_nonneg hlN0 3
  have h1 : 1 ≤ lN ^ 3 := one_le_pow₀ (by linarith)
  have hE2' : E20 ≤ 11 / 10 * E2L := by
    have hE2nn : 0 ≤ E2L := le_trans (mul_nonneg (by linarith) hE20) hE2
    nlinarith [mul_nonneg (sub_nonneg.2 hx) hE20]
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * (20000 * lN ^ 3 * (ν1 * E20)) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have a2 : (1 + 2 * ε) * (20000 * lN ^ 3 * (ν1 * E20)) ≤ 20001 * lN ^ 3 * (ν1 * E20) := by
    have : 2 * ε * (20000 * lN ^ 3 * (ν1 * E20)) ≤ lN ^ 3 * (ν1 * E20) := by
      have hε' : 2 * ε ≤ 1 / 20000 := by linarith
      nlinarith [mul_nonneg hl3 hQ, mul_le_mul_of_nonneg_right hε' (mul_nonneg hl3 hQ)]
    linarith
  have a3 : 5 * ε ≤ lN ^ 3 * (ν1 * E20) := by
    have : x * (ν1 * E20) / 1000 ≤ lN ^ 3 * (ν1 * E20) := by
      nlinarith [mul_nonneg hl3 hQ, mul_le_mul_of_nonneg_right h1 hQ,
        mul_le_mul_of_nonneg_right hx hQ]
    linarith
  have a4 : AL ≤ 20002 * lN ^ 3 * (ν1 * E20) := by linarith
  have a5 : ν1 * E20 ≤ 11 / 10 * (ν1 * E2L) := by
    linarith [mul_le_mul_of_nonneg_left hE2' hν1]
  have a6 : 20002 * lN ^ 3 * (ν1 * E20) ≤ 20002 * lN ^ 3 * (11 / 10 * (ν1 * E2L)) :=
    mul_le_mul_of_nonneg_left a5 (by linarith)
  have hE2L0 : 0 ≤ ν1 * E2L := by
    have : 0 ≤ E2L := le_trans (mul_nonneg (by linarith) hE20) hE2
    exact mul_nonneg hν1 this
  have a7 : 22003 * lN ^ 3 * (ν1 * E2L) ≤ lN ^ 4 * (ν1 * E2L) := by
    have : 22003 * lN ^ 3 ≤ lN ^ 4 := by nlinarith [mul_nonneg hl3 (sub_nonneg.2 hlN)]
    exact mul_le_mul_of_nonneg_right this hE2L0
  nlinarith [a4, a6, a7, mul_nonneg hl3 hE2L0]

/-- `E_sk` under `P_Lap` from the `P₀` bound and the transfer. -/
theorem esk_lap_alg {ε L9 ν A0 AL : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (h5 : 5 * ε ≤ L9 * ν / 4) (hL9ν : 0 ≤ L9 * ν) (hA : A0 ≤ L9 * ν / 2)
    (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε) : AL ≤ L9 * ν := by
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * (L9 * ν / 2) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hε1 hL9ν, a1, hAL, h5]

/-- First moment under `P_Lap` from the `P₀` first moment and the transfer. -/
theorem first_lap_alg {x ε ν E0 EL : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν : 0 ≤ ν)
    (hε1 : ε ≤ x / 10000) (hε2 : ε ≤ x * ν / 100000) (hP : |E0 - ν| ≤ 2 * x * ν)
    (ht : |EL - E0| ≤ 2 * ε * E0 + 5 * ε) : |EL - ν| ≤ 3 * x * ν := by
  have hxν : x * ν ≤ ν / 100 := by
    have := mul_le_mul_of_nonneg_right hx hν
    linarith
  have hxν0 : 0 ≤ x * ν := mul_nonneg hx0 hν
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  have hE0 : ν / 2 ≤ E0 := by linarith
  have hE00 : 0 ≤ E0 := by linarith
  have hrel := lap_rel_close hx0 hε1 (by linarith) hE0 hE00 ht
  obtain ⟨hr1, hr2⟩ := abs_le.1 hrel
  have h3 : x / 1000 * E0 ≤ x / 1000 * (2 * ν) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> linarith


/-- Lower bound `ν₂(a) ≥ L_N(1/3,−0.97)` (Lemma 3.5(3)). -/
theorem L13_le_ν0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      L13 P.N (-0.97) ≤ C.ν0 w := by
  have hL' : EvParams fun P => LargeN P.N := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL
  refine ((nu_bounds_ZP_pow_and_lower hC.pnt).and hL').mono ?_
  rintro P hP ⟨hb, hL⟩ C hCP q₀ hR w hw
  subst hCP
  obtain ⟨hadm, hX0, hz, -, -⟩ := C.root_point hP hL hR.2.2 hw
  obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hX0 hz
  exact b3.trans b4

/-- Eventual relations between the tail `ε = L_N(1/3,−5/2)` and the other scales (with room
`1000`). -/
theorem root_tail_numeric : EvParams fun P =>
    1000 * L13 P.N (-5 / 2) ≤ exp (-31 * P.llN ^ 2) * L13 P.N (-1.94) ∧
    1000 * L13 P.N (-5 / 2) ≤ L13 P.N (-0.90) * L13 P.N (-0.97) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_L13_le_exp_loglog_mul 40 (a := -5 / 2) (b := -1.94) (by norm_num),
    eventually_exp_loglog_le (a := 1) (η := 1 / 1000) (by norm_num) (by norm_num),
    eventually_const_mul_L13_le 1000 (a := -5 / 2) (b := -1.87) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN
  unfold Params.llN
  have hy0 : 0 ≤ log (log (P.N : ℝ)) ^ 2 := sq_nonneg _
  generalize log (log (P.N : ℝ)) ^ 2 = y at hy0 h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · have h9 : exp (-40 * y) = exp (-31 * y) * exp (-9 * y) := by
      rw [← exp_add]; congr 1; ring
    have h10 : exp (-9 * y) ≤ 1 / 1000 := (exp_le_exp.2 (by linarith)).trans h2
    have hL0 : 0 ≤ L13 P.N (-1.94) := (exp_pos _).le
    have e1 : exp (-40 * y) ≤ exp (-31 * y) / 1000 := by
      rw [h9]; nlinarith [mul_le_mul_of_nonneg_left h10 (exp_pos (-31 * y)).le]
    nlinarith [mul_le_mul_of_nonneg_right e1 hL0]
  · calc 1000 * L13 P.N (-5 / 2) ≤ L13 P.N (-1.87) := h3
      _ = L13 P.N (-0.90) * L13 P.N (-0.97) := by rw [L13_mul]; norm_num

/-- Continuity of `ν` from `z₀ ≈ M a^d` to the tuned density `ν₂(a)` (Lemma 3.5(3)). -/
theorem abs_nu_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 : ℕ,
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 - C.ν0 w| ≤ exp (-28 * P.llN ^ 2) * C.ν0 w := by
  have hL' : EvParams fun P => LargeN P.N := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL
  refine ((abs_nu_sub_nu_le hC.pnt).and hL').mono ?_
  rintro P hP ⟨hcont, hL⟩ C hCP q₀ hR w hw z0 hz0
  subst hCP
  obtain ⟨hadm, hX0, hz, -, -⟩ := C.root_point hP hL hR.2.2 hw
  exact hcont _ _ hadm _ hX0 hz (z0 : ℝ) hz0

/-- `avgW` is within `1.1 e^{−27(ln ln N)²} ν₂(a)` of `ν₂(a)` under the hypotheses of
Lemma 3.5(4)(a) with `z₀ ≈ M a^d`. -/
theorem abs_avgW_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 R mAP : ℕ,
      APAsympHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R mAP →
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 mAP R - C.ν0 w| ≤
        11 / 10 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_avgW_sub_nu_le hC).and ((abs_nu_sub_ν0_le hC).and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨h4a, hnu, hs1, hs2, -⟩ C hCP q₀ hR w hw z0 R mAP hA hz0
  have h1 := h4a _ _ z0 R mAP hA
  have h2 := hnu C hCP q₀ hR w hw z0 hz0
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have he28 := exp_28_le hs2
  exact close_alg (exp_pos _).le hs1 (exp_pos _).le he28 hν0 h1 h2

/-! #### The `P₀` moment bounds from the box shifts, and the transfer to `P_Lap` -/

/-- Transfer of a single first moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_X0a_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (C.X0a w) - C.E0 C.Bt (C.X0a w)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (C.X0a w) + 5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w hw
  subst hCP
  exact htr C rfl q₀ hR w hw w hw (fun m _ => (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ))
    (fun m _ => C.wt0_mem hP hL hR.2.2 hw m)

/-- Transfer of a pair moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_X0a_mul_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (fun c => C.X0a w₁ c * C.X0a w₂ c) -
          C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) + 5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w₁ hw₁ w₂ hw₂
  subst hCP
  refine htr C rfl q₀ hR w₁ hw₁ w₂ hw₂
    (fun m n => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1 m : ℝ) *
      (wt (C.tuned0 w₂).2 (C.tuned0 w₂).1 n : ℝ)) (fun m n => ?_)
  have h1 := C.wt0_mem hP hL hR.2.2 hw₁ m
  have h2 := C.wt0_mem hP hL hR.2.2 hw₂ n
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩

open Classical in
/-- Transfer of the `E_sk` moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_Esk0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (fun c => if C.Esk0 w c then C.X0a w c else 0) -
          C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) +
          5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w hw
  subst hCP
  have hg : ∀ m n : ℤ, (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) m n ∈ Set.Icc (0 : ℝ) 1 := by
    intro m n
    by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m
    · simp only [ite_eq_left h]
      exact C.wt0_mem hP hL hR.2.2 hw m
    · simp only [ite_eq_right h, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have ht := htr C rfl q₀ hR w hw w hw (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) hg
  have hfun : (fun c => (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) (C.f c w.1 w.2) (C.f c w.1 w.2)) =
      fun c => if C.Esk0 w c then C.X0a w c else 0 := by
    funext c
    by_cases h : C.Esk0 w c
    · have h' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 := h
      show (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) : ℝ) else 0) =
        if C.Esk0 w c then C.X0a w c else 0
      rw [ite_eq_left h', ite_eq_left h]
      try rfl
    · have h' : ¬ ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 := h
      show (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) : ℝ) else 0) =
        if C.Esk0 w c then C.X0a w c else 0
      rw [ite_eq_right h', ite_eq_right h]
  rw [← hfun]
  exact ht

/-- `P₀` first moment: `|E[X_a^{(0)}] − ν₂(a)| ≤ 2e^{−27(ln ln N)²}ν₂(a)` (PDF p. 37),
from the box shift along `3∑ wₛ X^s(−Y)^{d−s}` (`exists_idShift_boxGeom_APAsympHyp`,
`E0_Bt_le_of_avgBox_le/lower`),
Lemma 3.5(4)(a) and Lemma 3.5(3) pointwise on the core, `box_window` and the core tail. -/
theorem abs_E0_Bt_X0a_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.Bt (C.X0a w) - C.ν0 w| ≤ 2 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_avgW_sub_ν0_le hC).and (exists_idShift_boxGeom_APAsympHyp.and
      (E0_Bt_le_of_avgBox_le.and
    (le_E0_Bt_of_le_avgBox.and (X0a_le_one_of_mem_Rq0.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hav, hdir, hup, hlo, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR w hw
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w hw
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have hν97 := hνl C rfl q₀ hR w hw
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
  have hL194 : L13 C.P.N (-1.94) ≤ C.ν0 w :=
    (L13_mono_of_nonneg hlam (by norm_num)).trans hν97
  have hL0 : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hε_rel : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w / 100000 := by
    have a := mul_le_mul he31 hL194 hL0 (by positivity)
    linarith
  have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
    unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
  have hε_abs : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
    have a := mul_le_mul he31 hL1 hL0 (by positivity)
    linarith
  have hxν0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w := mul_nonneg hx0 hν0
  have hxν : exp (-27 * C.P.llN ^ 2) * C.ν0 w ≤ C.ν0 w / 100 := by
    have := mul_le_mul_of_nonneg_right hs1 hν0
    linarith
  have hη0 := boxEta_nonneg C.d w.1 (-w.2) W₀
  have hρ0 := boxRho_nonneg C.d w.1 (-w.2) W₀ Rmin
  have hθ' : boxEta C.d w.1 (-w.2) W₀ + boxRho C.d w.1 (-w.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  have hpt : ∀ c ∈ C.Bcore,
      (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀ ≤
        C.avgBox C.d W₀ (fun v => v) (C.X0a w) c ∧
      C.avgBox C.d W₀ (fun v => v) (C.X0a w) c ≤
        (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀ := by
    intro c hc
    obtain ⟨z0, hz0, hwin, hzz⟩ := hgood c hc
    rw [C.avgBox_X0a C.d W₀ (fun v => v) w 3 z0 c hz0 (fun v _ => C.id_S1 w v)]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
        (1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w ≤ winAvg (fun z : ℤ =>
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1
          ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R ≤
          (1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w := by
      intro R h1 h2
      have hA := abs_le.1 (hav C rfl q₀ hR w hw z0 R 3 (hwin R h1 h2) hzz)
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1
          ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 3 R := rfl
      rw [e]
      constructor <;> linarith [hA.1, hA.2]
    have hbw := box_window C.d w.1 (-w.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw _)
      ((1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w)
      ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w)
      (mul_nonneg (by linarith) hν0) hwin'
    obtain ⟨hbu, hbl⟩ := hbw
    constructor
    · have h := box_lo_alg hx0 hs1 (le_refl ((1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w))
        (mul_nonneg (by linarith) hν0) hθ' hbl
      have hc' := mul_le_mul_of_nonneg_right (box_coef_lo hx0 hs1) hν0
      linarith
    · have h := box_up_alg hx0 hs1 (le_refl ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w))
        (mul_nonneg (by linarith) hν0) hθ' hbu
      have hc' := mul_le_mul_of_nonneg_right (box_coef_up hx0 hs1) hν0
      linarith
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, C.X0a w x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨C.X0a_nonneg w x, hX1 C rfl q₀ hR w hw x⟩
  -- upper bound
  have hU := hup C rfl hR.1 C.d W₀ Δ (fun v => v) hOK (C.X0a w) hΦ
    (fun _ => (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀)
    (fun _ => add_nonneg (mul_nonneg (by linarith) hν0) hη0)
    (fun c hc => (hpt c hc).2)
  rw [C.E0_const hZ] at hU
  have hU' : C.E0 C.Bt (C.X0a w) ≤ (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
      ((1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w +
        2 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hup' := first_up_alg hx0 hs1 hν0 he31 he310 (by linarith) (by linarith) hU'
  -- lower bound
  have hk : 0 ≤ (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀ := by
    linarith
  have hLo := hlo C rfl hR.1 C.d W₀ Δ (fun v => v) hOK (C.X0a w) hΦ _ hk
    (fun c hc => (hpt c hc).1)
  have h1x : 0 ≤ 1 - 6 / 5 * exp (-27 * C.P.llN ^ 2) := by linarith
  have hk' : (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w *
        (1 - (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀)) -
        (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀) ≤
      ((1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀) *
        (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) := by
    nlinarith [mul_nonneg (mul_nonneg h1x hν0) hη0, mul_nonneg hη0 hε0]
  have hLo' := le_trans (mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤
    1 - exp (-31 * C.P.llN ^ 2))) hLo
  have hlo' := first_lo_alg hx0 hs1 hν0 he31 he310 (by linarith) (by linarith) (by linarith) hLo'
  rw [abs_le]
  constructor <;> linarith

/-- Sharp first moment under both laws: `|E[X_a^{(0)}] − ν₂(a)| ≤ 3e^{−27(ln ln N)²}ν₂(a)`
(`P₀` by `abs_E0_Bt_X0a_sub_ν0_le`, `P_Lap` by the transfer Lemma 4.2(3)(c)). -/
theorem abs_E0_U0_X0a_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 (C.U0 lap) (C.X0a w) - C.ν0 w| ≤ 3 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric)))).mono ?_
  rintro P hP ⟨h0, htr, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w hw
  subst hCP
  have hP0 := h0 C rfl q₀ hR w hw
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    have h2 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w := mul_nonneg hx0 hν0
    obtain ⟨hP1, hP2⟩ := abs_le.1 hP0
    rw [abs_le]
    constructor <;> linarith
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have ht := htr C rfl q₀ hR w hw
    have hν97 := hνl C rfl q₀ hR w hw
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL194 : L13 C.P.N (-1.94) ≤ C.ν0 w :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97
    have hL0 : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hε_rel : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w / 100000 := by
      have a := mul_le_mul he31 hL194 hL0 (by positivity)
      linarith
    have hε_abs : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0 (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    exact first_lap_alg hx0 hs1 hν0 (by linarith) (by linarith) hP0 ht

/-- **L4.4(2) step (first moment)** (PDF p. 37): shifting `c̃⁽¹⁾` by
`3∑ w_s X^s(−Y)^{d−s}` (`m_AP = 3`, `w ∼ Unif([−W₀,W₀]^{d+1})`, Proposition 2.4), Lemma 3.5(4)(a)
gives
`E[X_a^{(0)}] = (1 + O(e^{−27(ln ln N)²}))ν(M a^d; y_{2,a}, u_{2,a})`. -/
theorem E0_U0_X0a_bounds (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      (1 - exp (-26 * P.llN ^ 2)) * C.ν0 w ≤ C.E0 (C.U0 lap) (C.X0a w) ∧
      C.E0 (C.U0 lap) (C.X0a w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.ν0 w := by
  refine ((abs_E0_U0_X0a_sub_ν0_le hC).and root_moment_small_numeric).mono ?_
  rintro P hP ⟨hfs, hs1, hs2, -⟩ C hCP q₀ hR lap w hw
  have h := hfs C hCP q₀ hR lap w hw
  obtain ⟨hl, hr⟩ := abs_le.1 h
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have h27 := exp_27_le hs2
  have k := mul_le_mul_of_nonneg_right h27 hν0
  have k2 := mul_nonneg (exp_pos (-26 * P.llN ^ 2)).le hν0
  have k3 := mul_nonneg (exp_pos (-27 * P.llN ^ 2)).le hν0
  constructor <;> linarith

theorem PolyCtx.avgBox_pair_zero (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w₁ w₂ : ℤ × ℤ) (c : C.Vec) (h : ∀ v ∈ boxZ n W₀, C.X0a w₁ (c + sh v) = 0) :
    C.avgBox n W₀ sh (fun c => C.X0a w₁ c * C.X0a w₂ c) c = 0 := by
  unfold PolyCtx.avgBox
  rw [Finset.sum_eq_zero (fun v hv => by
    show C.X0a w₁ (c + sh v) * C.X0a w₂ (c + sh v) = 0
    rw [h v hv, zero_mul]), zero_div]

/-- `P₀` bound for non-adjacent pairs (PDF p. 37): shifting by `σ(b₂X − a₂Y)·Q` fixes `f(a₂)`
and moves `f(a₁)` by `m₂·S_{d−1}(q)`; Lemma 3.5(4)(a) gives `E[X_{a₁}X_{a₂}] ≤ (1 +
3x)ν₂(a₁)E[X_{a₂}]`. -/
theorem E0_Bt_X0a_mul_le_of_not_adjBins (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ →
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + 3 * exp (-27 * P.llN ^ 2)) * C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((abs_avgW_sub_ν0_le hC).and
    (exists_pairSh_boxGeom_APAsympHyp.and (E0_Bt_le_of_avgBox_le.and (X0a_le_one_of_mem_Rq0.and
    ((L13_le_ν0 hC).and (root_moment_small_numeric.and root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hf0, hav, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR
    w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hd : C.d = (C.d - 1) + 1 := by omega
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => C.X0a w₁ c * C.X0a w₂ c) x ∈ Set.Icc (0 : ℝ) 1 := fun c =>
    ⟨mul_nonneg (C.X0a_nonneg _ _) (C.X0a_nonneg _ _),
      (mul_le_of_le_one_left (C.X0a_nonneg _ _) (hX1 C rfl q₀ hR w₁ hw₁ c)).trans
        (hX1 C rfl q₀ hR w₂ hw₂ c)⟩
  have hν1 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg (C.d - 1) w₁.1 (-w₁.2) W₀
  have hθ' : boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ + boxRho (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  have hpt : ∀ c ∈ C.Bcore, C.avgBox (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1))
        (fun c => C.X0a w₁ c * C.X0a w₂ c) c ≤
      (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ * C.X0a w₂ c +
        boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
    intro c hc
    by_cases hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2
    · rw [C.avgBox_pair_zero (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ c
        ((hgood c hc).2 hdv)]
      exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) hν1) (C.X0a_nonneg _ _)) hη0
    obtain ⟨z0, hz0, hwin, hzz⟩ := (hgood c hc).1 hdv
    rw [C.avgBox_pair (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ (pairM w₁ w₂) z0 c hz0
      (fun v _ => C.pairSh_S1 (C.d - 1) hd w₁ w₂ v) (fun v _ => C.pairSh_S2 (C.d - 1) hd w₁ w₂ v)]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
        0 ≤ winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ≤
          (1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ := by
      intro R h1 h2
      have hA := abs_le.1 (hav C rfl q₀ hR w₁ hw₁ z0 R (pairM w₁ w₂) (hwin R h1 h2) hzz)
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) R := rfl
      refine ⟨winAvg_nonneg (fun z => (C.wt0_mem hP hL hR.2.2 hw₁ _).1) R, ?_⟩
      rw [e]
      linarith [hA.2]
    have hbw := box_window (C.d - 1) w₁.1 (-w₁.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw₁ _) 0
      ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁) le_rfl hwin'
    have h := box_up_alg hx0 hs1 (le_refl ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁))
      (mul_nonneg (by linarith) hν1) hθ' hbw.1
    have hc' := mul_le_mul_of_nonneg_right (box_coef_up hx0 hs1) hν1
    have hX2 := hX1 C rfl q₀ hR w₂ hw₂ c
    have hX20 := C.X0a_nonneg w₂ c
    have h' : boxEf (C.d - 1) W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * boxS (C.d - 1) w₁.1 (-w₁.2) v) : ℝ)) ≤
        (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ +
          boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h' hX20, mul_le_of_le_one_left hη0 hX2]
  have hU := hup C rfl hR.1 (C.d - 1) W₀ Δ (C.pairSh w₁ w₂ (C.d - 1)) hOK
    (fun c => C.X0a w₁ c * C.X0a w₂ c) hΦ
    (fun c => (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ * C.X0a w₂ c +
      boxEta (C.d - 1) w₁.1 (-w₁.2) W₀)
    (fun c => add_nonneg (mul_nonneg (mul_nonneg (by linarith) hν1) (C.X0a_nonneg _ _)) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_add, C.E0_const_mul, C.E0_const hZ] at hU
  have hν97₁ := hνl C rfl q₀ hR w₁ hw₁
  have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
  have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
  have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
    have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [this]
    exact mul_le_mul hν97₁ hν97₂ hL0 hν1
  have hE2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₂ ≤ C.E0 C.Bt (C.X0a w₂) := by
    have := (abs_le.1 (hf0 C rfl q₀ hR w₂ hw₂)).1
    linarith
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hT1 : 100 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2) ≤
      exp (-31 * C.P.llN ^ 2) * L13 C.P.N (-1.94) := by
    have := mul_nonneg he310 hL0'
    linarith
  have hε := eps_rel_alg hx0 hs1 he31 he310 hT1 hLL hν1 hν2 hE2
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hU' : C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        ((1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) +
          2 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hE := far_up_alg hx0 hs1 he31 he310 hQ hε (by linarith) hU'
  exact hE.trans (le_of_eq (by ring))

/-- **L4.4(2) step (non-adjacent bins)** (PDF p. 37): for distinct `a₁, a₂` with
`|α − β| ≥ 2`, `m₂ = 3|b₂a₁ − a₂b₁|` is free of `S_bad`, `H/X₀ ≥ L_N(1/3,−0.195)`, and
Lemma 3.5(4)(a) gives `E[X_{a₁}X_{a₂}] ≤ (1 + 8e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`
(`P₀` by `E0_Bt_X0a_mul_le_of_not_adjBins`; `P_Lap` by the transfer). -/
theorem E0_U0_X0a_mul_le_of_not_adjBins (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + 8 * exp (-27 * P.llN ^ 2)) * C.E0 (C.U0 lap) (C.X0a w₁) *
            C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((abs_E0_U0_X0a_sub_ν0_le hC).and
    ((E0_Bt_X0a_mul_le_of_not_adjBins hC).and (abs_E0_LNBt_sub_E0_Bt_X0a_mul_le.and
    (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and (root_tail_numeric)))))))).mono ?_
  rintro P hP ⟨hf0, hfs, hfar, htp, htx, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR
    lap w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  have hP0 := hfar C rfl q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  have hν1 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    exact le_one_add_eight_mul_of_abs_sub_le hx0 hs1 hP0 hE20 hν1 (hf0 C rfl q₀ hR w₁ hw₁)
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have h1L := hfs C rfl q₀ hR true w₁ hw₁
    rw [hU] at h1L
    have hTp := htp C rfl q₀ hR w₁ hw₁ w₂ hw₂
    have hT2 := htx C rfl q₀ hR w₂ hw₂
    have hν97₁ := hνl C rfl q₀ hR w₁ hw₁
    have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
      have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [this]
      exact mul_le_mul hν97₁ hν97₂ hL0 hν1
    have hL194₂ : L13 C.P.N (-1.94) ≤ C.ν0 w₂ :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97₂
    -- sizes of the tails
    have hεA : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ / 100000 := by
      have a := mul_le_mul he31 hL194₂ hL0' (by positivity)
      linarith
    have hεB : L13 C.P.N (-5 / 2) ≤
        exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) / 100000 := by
      have a := mul_le_mul he31 hLL hL0' (by positivity)
      linarith
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    -- the first moment of `X_{a₂}` and the relative transfer
    have hP2 := hf0 C rfl q₀ hR w₂ hw₂
    obtain ⟨hP21, hP22⟩ := abs_le.1 hP2
    have hxν2 : exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ ≤ C.ν0 w₂ / 100 := by
      have := mul_le_mul_of_nonneg_right hs1 hν2
      linarith
    have hxν20 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ := mul_nonneg hx0 hν2
    have hm : C.ν0 w₂ / 2 ≤ C.E0 C.Bt (C.X0a w₂) := by linarith
    have hrel := lap_rel_close hx0 (by linarith) (by linarith) hm hE20 hT2
    obtain ⟨hrel1, hrel2⟩ := abs_le.1 hrel
    have hE2L : (1 - exp (-27 * C.P.llN ^ 2) / 1000) * C.E0 C.Bt (C.X0a w₂) ≤
        C.E0 C.LNBt (C.X0a w₂) := by linarith
    have hE1L : (1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ ≤ C.E0 C.LNBt (C.X0a w₁) := by
      have := (abs_le.1 h1L).1
      linarith
    have hν12 : C.ν0 w₁ * C.ν0 w₂ ≤ 2 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
      have h := mul_le_mul_of_nonneg_left (show C.ν0 w₂ ≤ 2 * C.E0 C.Bt (C.X0a w₂) by linarith)
        hν1
      linarith
    have hxQ : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) :=
      mul_nonneg hx0 (mul_nonneg hν1 hν2)
    have hxQ0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg hx0 (mul_nonneg hν1 hE20)
    have h5' : 5 * L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) *
        (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) / 1000 := by
      have := mul_le_mul_of_nonneg_left hν12 hx0
      linarith
    have hAL := (abs_le.1 hTp).2
    exact far_lap_alg hx0 hs1 hε50 (by linarith) hν1 hE20 h5' hP0 (by linarith) hE1L hE2L

/-- `P₀` bound for adjacent pairs (PDF p. 37): Lemma 3.5(4)(b) with `u′ = 2` along the pair
shift gives `E[X_{a₁}X_{a₂}] ≤ 20000 (ln N)³ ν₂(a₁) E[X_{a₂}]`. -/
theorem E0_Bt_X0a_mul_le_of_adjPartners (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ →
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          20000 * (log P.N) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((lemma_3_5_4b hC.brunTitchmarsh hC.pnt).and
    ((abs_nu_sub_ν0_le hC).and (exists_pairSh_boxGeom_APHyp.and (E0_Bt_le_of_avgBox_le.and
    (X0a_le_one_of_mem_Rq0.and ((L13_le_ν0 hC).and (root_moment_small_numeric.and
    (root_tail_numeric))))))))).mono ?_
  rintro P hP ⟨hf0, h4b, hnu, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP
    q₀ hR w₂ hw₂ w₁ hw₁
  subst hCP
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ :=
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w₂ hw₂ w₁ hw₁
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hd : C.d = (C.d - 1) + 1 := by omega
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => C.X0a w₁ c * C.X0a w₂ c) x ∈ Set.Icc (0 : ℝ) 1 := fun c =>
    ⟨mul_nonneg (C.X0a_nonneg _ _) (C.X0a_nonneg _ _),
      (mul_le_of_le_one_left (C.X0a_nonneg _ _) (hX1 C rfl q₀ hR w₁ hw₁R c)).trans
        (hX1 C rfl q₀ hR w₂ hw₂ c)⟩
  have hν1 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have he28 := exp_28_le hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 / 2 := by
    have := (exp_pos (-28 * C.P.llN ^ 2)).le
    linarith
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg (C.d - 1) w₁.1 (-w₁.2) W₀
  have hθ' : boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ + boxRho (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw₁R
  have hu10 : 10 ≤ (C.tuned0 w₁).1 := by
    have := (le_max_left (10 : ℝ) _).trans hadm.2.2.1
    exact_mod_cast this
  have hu_le : ((C.tuned0 w₁).1 : ℝ) ≤ log (C.P.N : ℝ) := by
    have h4u := hadm.2.2.2.2.1
    have hU := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlog)
    linarith
  have hu1 : (1 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by
    have : (10 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by exact_mod_cast hu10
    linarith
  have hs : sqrt ((C.tuned0 w₁).1 : ℝ) ≤ log (C.P.N : ℝ) := by
    calc sqrt ((C.tuned0 w₁).1 : ℝ) ≤ sqrt (((C.tuned0 w₁).1 : ℝ) ^ 2) :=
          sqrt_le_sqrt (by nlinarith)
      _ = ((C.tuned0 w₁).1 : ℝ) := sqrt_sq (by linarith)
      _ ≤ _ := hu_le
  have hlog_y : log ((C.tuned0 w₁).2 : ℝ) ≤ log (C.P.N : ℝ) := log_le_log (by linarith) hyN
  have hlog_y0 : 0 ≤ log ((C.tuned0 w₁).2 : ℝ) := log_nonneg hy1
  have hlN0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := by linarith
  have hpt : ∀ c ∈ C.Bcore, C.avgBox (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1))
        (fun c => C.X0a w₁ c * C.X0a w₂ c) c ≤
      9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ * C.X0a w₂ c +
        boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
    intro c hc
    by_cases hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2
    · rw [C.avgBox_pair_zero (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ c
        ((hgood c hc).2 hdv)]
      exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlN0 3)) hν1)
        (C.X0a_nonneg _ _)) hη0
    obtain ⟨z0, hz0, hAP, hwin, hzz⟩ := (hgood c hc).1 hdv
    rw [C.avgBox_pair (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ (pairM w₁ w₂) z0 c hz0
      (fun v _ => C.pairSh_S1 (C.d - 1) hd w₁ w₂ v) (fun v _ => C.pairSh_S2 (C.d - 1) hd w₁ w₂ v)]
    have hnz := hnu C rfl q₀ hR w₁ hw₁R z0 hzz
    have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 := PolyCtx.nu_nonneg _ _ _
    have hnz2 : nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 ≤ 3 / 2 * C.ν0 w₁ := by
      have := (abs_le.1 hnz).2
      nlinarith [mul_nonneg (sub_nonneg.2 he28') hν1]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
        0 ≤ winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ≤
          7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ := by
      intro R h1 h2
      obtain ⟨hR1', h6, hH⟩ := hwin R h1 h2
      have hb4 := h4b _ _ z0 R (pairM w₁ w₂) 2 hAP (by norm_num) (by omega) hR1' h6 hH
      have hA9 := adj_pt_alg hb4 (sqrt_nonneg _) hs hlog_y0 hlog_y hnz0 hnz2
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) R := rfl
      refine ⟨winAvg_nonneg (fun z => (C.wt0_mem hP hL hR.2.2 hw₁R _).1) R, ?_⟩
      rw [e]
      exact hA9
    have hH0 : 0 ≤ 7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlN0 3)) hν1
    have hbw := box_window (C.d - 1) w₁.1 (-w₁.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw₁R _) 0 (7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁)
      le_rfl hwin'
    have h := box_up_alg hx0 hs1 (le_refl (7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁)) hH0 hθ' hbw.1
    have hX2 := hX1 C rfl q₀ hR w₂ hw₂ c
    have hX20 := C.X0a_nonneg w₂ c
    have hQ0 : 0 ≤ log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ := mul_nonneg (pow_nonneg hlN0 3) hν1
    have hxs : exp (-27 * C.P.llN ^ 2) / 100 ≤ 1 / 10000 := by linarith
    have h' : boxEf (C.d - 1) W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * boxS (C.d - 1) w₁.1 (-w₁.2) v) : ℝ)) ≤
        9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
      linarith only [h, mul_le_mul_of_nonneg_right hxs hH0, hQ0]
    linarith only [mul_le_mul_of_nonneg_left h' hX20, mul_le_of_le_one_left hη0 hX2]
  have hU := hup C rfl hR.1 (C.d - 1) W₀ Δ (C.pairSh w₁ w₂ (C.d - 1)) hOK
    (fun c => C.X0a w₁ c * C.X0a w₂ c) hΦ
    (fun c => 9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ * C.X0a w₂ c +
      boxEta (C.d - 1) w₁.1 (-w₁.2) W₀)
    (fun c => add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg hlN0 3)) hν1) (C.X0a_nonneg _ _)) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_add, C.E0_const_mul, C.E0_const hZ] at hU
  have hν97₁ := hνl C rfl q₀ hR w₁ hw₁R
  have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
  have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
  have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
    have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [this]
    exact mul_le_mul hν97₁ hν97₂ hL0 hν1
  have hE2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₂ ≤ C.E0 C.Bt (C.X0a w₂) := by
    have := (abs_le.1 (hf0 C rfl q₀ hR w₂ hw₂)).1
    linarith
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hT1 : 100 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2) ≤
      exp (-31 * C.P.llN ^ 2) * L13 C.P.N (-1.94) := by
    have := mul_nonneg he310 hL0'
    linarith
  have hε := eps_rel_alg hx0 hs1 he31 he310 hT1 hLL hν1 hν2 hE2
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hU' : C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        (9720 * log (C.P.N : ℝ) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) +
          2 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  exact adj_up_alg hx0 hs1 he310 he31 hQ (by linarith) hε hlog hU'

/-- **L4.4(2) step (adjacent bins)** (PDF p. 37): for distinct `a₁, a₂` in adjacent
bins, Lemma 3.5(4)(b) with `u′ = 2` gives `E[X_{a₁}X_{a₂}] ≤ (ln N)^4 ν₂(a₁) E[X_{a₂}]`. -/
theorem E0_U0_X0a_mul_le_of_adjPartners (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (log P.N) ^ 4 * C.ν0 w₁ * C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((E0_Bt_X0a_mul_le_of_adjPartners hC).and
    (abs_E0_LNBt_sub_E0_Bt_X0a_mul_le.and (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and (root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hf0, hadj, htp, htx, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w₂ hw₂
    w₁ hw₁
  subst hCP
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ :=
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  have hP0 := hadj C rfl q₀ hR w₂ hw₂ w₁ hw₁
  have hν1 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hlN : (10 : ℝ) ^ 5 ≤ log (C.P.N : ℝ) := hlog
  have hlN0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := by linarith
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    have h3 : 0 ≤ log (C.P.N : ℝ) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg (pow_nonneg hlN0 3) hQ
    have h4 : 20000 * log (C.P.N : ℝ) ^ 3 ≤ log (C.P.N : ℝ) ^ 4 := by
      nlinarith [mul_nonneg (pow_nonneg hlN0 3) (sub_nonneg.2 hlN), pow_nonneg hlN0 3]
    have := mul_le_mul_of_nonneg_right h4 hQ
    nlinarith [hP0, this]
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have hTp := htp C rfl q₀ hR w₁ hw₁R w₂ hw₂
    have hT2 := htx C rfl q₀ hR w₂ hw₂
    have hν97₁ := hνl C rfl q₀ hR w₁ hw₁R
    have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
      have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [this]
      exact mul_le_mul hν97₁ hν97₂ hL0 hν1
    have hL194₂ : L13 C.P.N (-1.94) ≤ C.ν0 w₂ :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97₂
    have hεA : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ / 100000 := by
      have a := mul_le_mul he31 hL194₂ hL0' (by positivity)
      linarith
    have hεB : L13 C.P.N (-5 / 2) ≤
        exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) / 100000 := by
      have a := mul_le_mul he31 hLL hL0' (by positivity)
      linarith
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    have hP2 := hf0 C rfl q₀ hR w₂ hw₂
    obtain ⟨hP21, hP22⟩ := abs_le.1 hP2
    have hxν2 : exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ ≤ C.ν0 w₂ / 100 := by
      have := mul_le_mul_of_nonneg_right hs1 hν2
      linarith
    have hxν20 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ := mul_nonneg hx0 hν2
    have hm : C.ν0 w₂ / 2 ≤ C.E0 C.Bt (C.X0a w₂) := by linarith
    have hrel := lap_rel_close hx0 (by linarith) (by linarith) hm hE20 hT2
    obtain ⟨hrel1, hrel2⟩ := abs_le.1 hrel
    have hE2L : (1 - exp (-27 * C.P.llN ^ 2) / 1000) * C.E0 C.Bt (C.X0a w₂) ≤
        C.E0 C.LNBt (C.X0a w₂) := by linarith
    have hν12 : C.ν0 w₁ * C.ν0 w₂ ≤ 2 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
      have h := mul_le_mul_of_nonneg_left (show C.ν0 w₂ ≤ 2 * C.E0 C.Bt (C.X0a w₂) by linarith)
        hν1
      linarith
    have hxQ0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg hx0 (mul_nonneg hν1 hE20)
    have h5' : 5 * L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) *
        (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) / 1000 := by
      have := mul_le_mul_of_nonneg_left hν12 hx0
      linarith
    have hAL := (abs_le.1 hTp).2
    have := adj_lap_alg hx0 hs1 hε50 (by linarith) hlN hν1 hE20 h5' hP0 (by linarith) hE2L
    exact this.trans (le_of_eq (by ring))

open Classical in
/-- `P₀` bound for `E_sk^{(0)}` (PDF p. 37): Lemma 3.6(3) with `u′ = 1` along the box shift
gives `E[X_a 1_{E_sk}] ≤ L_N(1/3,−0.90)ν₂(a)/2`. -/
theorem E0_Bt_Esk0_X0a_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 P.N (-0.90) * C.ν0 w / 2 := by
  refine ((lemma_3_6_3 hC).and ((abs_nu_sub_ν0_le hC).and (exists_idShift_boxGeom_BadChildHyp.and
    (E0_Bt_le_of_avgBox_le.and (X0a_le_one_of_mem_Rq0.and
    ((L13_le_ν0 hC).and (root_moment_small_numeric.and (root_esk_numeric.and
    root_tail_numeric)))))))).mono ?_
  rintro P hP ⟨h36, hnu, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, ⟨hn1, hn2⟩, htn1, htn2⟩
    C hCP q₀ hR w hw
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w hw
  obtain ⟨hn1', ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => if C.Esk0 w c then C.X0a w c else 0) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro c
    by_cases h : C.Esk0 w c
    · show (if C.Esk0 w c then C.X0a w c else 0) ∈ Set.Icc (0 : ℝ) 1
      rw [ite_eq_left h]
      exact ⟨C.X0a_nonneg w c, hX1 C rfl q₀ hR w hw c⟩
    · show (if C.Esk0 w c then C.X0a w c else 0) ∈ Set.Icc (0 : ℝ) 1
      rw [ite_eq_right h]
      exact ⟨le_rfl, zero_le_one⟩
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he28 := exp_28_le hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 / 2 := by
    have := (exp_pos (-28 * C.P.llN ^ 2)).le
    linarith
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg C.d w.1 (-w.2) W₀
  have hθ' : boxEta C.d w.1 (-w.2) W₀ + boxRho C.d w.1 (-w.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw
  have hlog_y : log ((C.tuned0 w).2 : ℝ) ≤ log (C.P.N : ℝ) := log_le_log (by linarith) hyN
  have hlog_y0 : 0 ≤ log ((C.tuned0 w).2 : ℝ) := log_nonneg hy1
  have hL93 : 0 ≤ L13 C.P.N (-0.93) := (exp_pos _).le
  have hT0 : (0 : ℝ) ≤ log (C.P.N : ℝ) + 1 := by linarith
  have hpt : ∀ c ∈ C.Bcore, C.avgBox C.d W₀ (fun v => v)
        (fun c => if C.Esk0 w c then C.X0a w c else 0) c ≤
      12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀ := by
    intro c hc
    obtain ⟨z0, hz0, hwin, hzz⟩ := hgood c hc
    rw [C.avgBox_esk C.d W₀ (fun v => v) w 3 z0 c hz0 (fun v _ => C.id_S1 w v)]
    have hnz := hnu C rfl q₀ hR w hw z0 hzz
    have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 := PolyCtx.nu_nonneg _ _ _
    have hnz2 : nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 ≤ 3 / 2 * C.ν0 w := by
      have := (abs_le.1 hnz).2
      nlinarith [mul_nonneg (sub_nonneg.2 he28') hν0]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
        0 ≤ winAvg (fun z : ℤ =>
          (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
            (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0)) R ∧
        winAvg (fun z : ℤ =>
          (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
            (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0)) R ≤
          9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w := by
      intro R h1 h2
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17⟩ :=
        hwin R h1 h2
      have h := h36 hR.1.1.1 _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
        k16 k17
      have hS := esk_pt_alg (T := log (C.P.N : ℝ) + 1) hlog_y0 (by linarith only [hlog_y]) hL93
        hnz0 h hnz2
      refine ⟨winAvg_nonneg (fun z => ?_) R, ?_⟩
      · by_cases hc' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z
        · simp only [ite_eq_left hc']
          exact (C.wt0_mem hP hL hR.2.2 hw _).1
        · simp only [ite_eq_right hc', le_refl]
      · exact hS
    have hH0 : 0 ≤ 9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hL93) hν0
    have hbw := box_window C.d w.1 (-w.2) W₀ hn1' ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ =>
        (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0))
      (fun z => by
        by_cases hc' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z
        · simp only [ite_eq_left hc']
          exact C.wt0_mem hP hL hR.2.2 hw _
        · simp only [ite_eq_right hc', Set.mem_Icc, le_refl, zero_le_one, and_self]) 0
      (9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w) le_rfl hwin'
    have h := box_up_alg hx0 hs1
      (le_refl (9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w)) hH0 hθ' hbw.1
    have hxs : exp (-27 * C.P.llN ^ 2) / 100 ≤ 1 / 10000 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hxs hH0]
  have hU := hup C rfl hR.1 C.d W₀ Δ (fun v => v) hOK
    (fun c => if C.Esk0 w c then C.X0a w c else 0) hΦ
    (fun _ => 12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w +
      boxEta C.d w.1 (-w.2) W₀)
    (fun _ => add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hL93) hν0) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_const hZ] at hU
  have hν97 := hνl C rfl q₀ hR w hw
  have hε : 100 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2) ≤
      L13 C.P.N (-0.90) * C.ν0 w := by
    have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
    have := mul_le_mul_of_nonneg_left hν97 hL9
    linarith
  have hU' : C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        (12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w +
          2 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hT0' : (0 : ℝ) ≤ log (C.P.N : ℝ) + 1 := hT0
  exact esk_up_alg hT0' hL93 hν0 he310 (by linarith) (by linarith) hn1 hε hU'

open Classical in
/-- **L4.4(2) step (`E_sk^{(0)}`)** (PDF p. 37): Lemma 3.6(3) with `u′ = 1` gives
`E[X_a^{(0)} 1_{E_sk^{(0)}(a)}] ≤ L_N(1/3,−0.90)ν₂(a)` (`P₀` by `E0_Bt_Esk0_X0a_le`, `P_Lap` by the
transfer). -/
theorem E0_U0_Esk0_X0a_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      C.E0 (C.U0 lap) (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 P.N (-0.90) * C.ν0 w := by
  refine ((E0_Bt_Esk0_X0a_le hC).and (abs_E0_LNBt_sub_E0_Bt_Esk0_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric)))).mono ?_
  rintro P hP ⟨hesk, htr, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w hw
  subst hCP
  have hP0 := hesk C rfl q₀ hR w hw
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
  have hL9ν : 0 ≤ L13 C.P.N (-0.90) * C.ν0 w := mul_nonneg hL9 hν0
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    linarith
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have ht := htr C rfl q₀ hR w hw
    have hν97 := hνl C rfl q₀ hR w hw
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    have hεν : 1000 * L13 C.P.N (-5 / 2) ≤ L13 C.P.N (-0.90) * C.ν0 w := by
      have := mul_le_mul_of_nonneg_left hν97 hL9
      linarith
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    exact esk_lap_alg hε50 (by linarith) (by linarith) hL9ν hP0 (by linarith [(abs_le.1 ht).2])


/-- **L4.4(2) step (numerics)**: the constants of the variance bound and Chebyshev's inequality
close. In the assembly:
`Pr[Z^{(0)} < μ/2] ≤ 288e^{−27(ln ln N)²} + 18/μ + 36(ln N)^{14}L_N(1/3,−0.18)`. -/
theorem root_concentration_numeric : EvParams fun P =>
    exp (-26 * P.llN ^ 2) ≤ 1 / 6 ∧
    288 * exp (-27 * P.llN ^ 2) + 18 * L13 P.N (-2.80) +
      36 * ((log P.N) ^ 14 * L13 P.N (-0.18)) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.90) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 26) (η := 1 / 6) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 288 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 3 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 2.80) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 36 14 26 (ε := 0.18) (by norm_num),
    eventually_L13_mono (a := -0.90) (b := -0.4) (by norm_num), eventually_log_ge 0]
    with N h0 h1 h2 h3 h5 h6 h7 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨h0, ?_, h6⟩
  simp only [pow_zero, mul_one] at h3
  have hp : log (P.N : ℝ) ^ 14 ≤ (log (P.N : ℝ) + 1) ^ 14 :=
    pow_le_pow_left₀ h7 (by linarith) 14
  have hL : 0 ≤ L13 P.N (-0.18) := (exp_pos _).le
  have h5' : 36 * (log (P.N : ℝ) ^ 14 * L13 P.N (-0.18)) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_right hp hL]
  nlinarith

/-! ### Assembly -/

/-- Summing a function of the bin over a set whose bins lie in `[0, M)`. -/
theorem sum_bins {R : Finset (ℤ × ℤ)} {bin : ℤ × ℤ → ℕ} {M : ℕ} (h : ∀ w ∈ R, bin w < M)
    (f : ℕ → ℝ) :
    ∑ w ∈ R, f (bin w) = ∑ α ∈ Finset.range M, ((R.filter fun w => bin w = α).card : ℝ) * f α := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.range M)
    (fun w hw => Finset.mem_range.2 (h w hw))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const,
    nsmul_eq_mul]

/-- The number of ordered pairs in adjacent bins, from the rational goodness of `q₀`. -/
theorem sum_adjPartners_le {P : Params} {g₀ g₁ q₀ : ℕ} (hg : P.RationallyGood g₀ g₁ q₀)
    (hb : ∀ w ∈ P.Rq0 g₀ g₁ q₀, P.slopeBin w < P.Mbins) :
    ∑ w₂ ∈ P.Rq0 g₀ g₁ q₀, ((P.adjPartners g₀ g₁ q₀ w₂).card : ℝ) ≤
      L13 P.N (-0.18) * ((P.Rq0 g₀ g₁ q₀).card : ℝ) ^ 2 := by
  set R := P.Rq0 g₀ g₁ q₀
  set Nb : ℕ → ℝ := fun α => ((R.filter fun w => P.slopeBin w = α).card : ℝ)
  have h1 : ∀ w₂ ∈ R, ((P.adjPartners g₀ g₁ q₀ w₂).card : ℝ) ≤
      ∑ w₁ ∈ R, (if AdjBins (P.slopeBin w₁) (P.slopeBin w₂) then (1 : ℝ) else 0) := by
    intro w₂ _
    rw [Finset.sum_boole]
    have : P.adjPartners g₀ g₁ q₀ w₂ ⊆
        R.filter fun w₁ => AdjBins (P.slopeBin w₁) (P.slopeBin w₂) := by
      intro w hw
      unfold Params.adjPartners at hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hw1).2, hw2⟩
    exact_mod_cast Finset.card_le_card this
  refine (Finset.sum_le_sum h1).trans (le_of_eq_of_le ?_ hg.2.2.2)
  have h2 : ∀ w₂ ∈ R, ∑ w₁ ∈ R, (if AdjBins (P.slopeBin w₁) (P.slopeBin w₂) then (1 : ℝ) else 0)
      = ∑ α ∈ Finset.range P.Mbins, Nb α *
          (if AdjBins α (P.slopeBin w₂) then (1 : ℝ) else 0) := fun w₂ _ =>
    sum_bins hb (fun α => if AdjBins α (P.slopeBin w₂) then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum, sum_bins hb (fun β => if AdjBins α β then (1 : ℝ) else 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold AdjBins
  split_ifs <;> simp [Nb, Params.binCount, R, mul_comm]

theorem mul_sq_mul_two_div_sq_eq {L r K4 K5 μ : ℝ} (hr : r ≠ 0) :
    (L * r ^ 2) * (K4 * (K5 * μ / r) * (2 * (K5 * μ / r))) = 2 * (K4 * K5 ^ 2 * L) * μ ^ 2 := by
  field_simp

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
open Classical in
/-- **L4.4(2)** level-0 rational roots, under `P_Lap` (`lap = true`) and `P₀` (`lap = false`). -/
theorem lemma_4_4_2 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      L13 P.N 2.80 ≤ C.μroot q₀ ∧
      ∀ lap : Bool,
        let U := if lap then C.LNBt else C.Bt
        (∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, C.E0 U (C.X0a w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.ν0 w) ∧
        C.E0 U (fun c => if ∑ w ∈ P.Rq0 C.g₀ C.g₁ q₀, C.X0a w c < C.μroot q₀ / 2 then 1 else 0)
          ≤ exp (-25 * P.llN ^ 2) ∧
        C.E0 U (fun c => ∑ w ∈ P.Rq0 C.g₀ C.g₁ q₀, if C.Esk0 w c then C.X0a w c else 0) ≤
          L13 P.N (-0.4) * C.μroot q₀ := by
  have H := ((X0a_le_one_of_mem_Rq0.and (L13_le_μroot_and_ν0_comparable hC)).and
    (slopeBin_lt_Mbins.and (E0_U0_X0a_bounds hC))).and
    (((E0_U0_X0a_mul_le_of_not_adjBins hC).and (E0_U0_X0a_mul_le_of_adjPartners hC)).and
      ((E0_U0_Esk0_X0a_le hC).and root_concentration_numeric))
  refine H.mono fun P _ ⟨⟨⟨hXa, hmu⟩, hbins, hfirst⟩, ⟨hfar, hadj⟩, hesk, hnum⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀
  subst hCP
  have hset : C.RootSetting q₀ := ⟨hHyp, hg, hq₀⟩
  obtain ⟨hμ, hcmp⟩ := hmu C rfl q₀ hset
  refine ⟨hμ, fun lap => ?_⟩
  suffices key : (∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.E0 (C.U0 lap) (C.X0a w) ≤
        (1 + exp (-26 * C.P.llN ^ 2)) * C.ν0 w) ∧
      C.E0 (C.U0 lap) (fun c =>
          if ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.X0a w c < C.μroot q₀ / 2 then 1 else 0) ≤
        exp (-25 * C.P.llN ^ 2) ∧
      C.E0 (C.U0 lap) (fun c =>
          ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 C.P.N (-0.4) * C.μroot q₀ from key
  set U := C.U0 lap
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  set x := exp (-27 * C.P.llN ^ 2) with hx
  set y := exp (-26 * C.P.llN ^ 2) with hy
  obtain ⟨n1, n2, n3⟩ := hnum
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hy0 : 0 ≤ y := (exp_pos _).le
  have hX0 : ∀ w c, 0 ≤ C.X0a w c := fun w c => by
    unfold PolyCtx.X0a wt; split_ifs <;> positivity
  have hX1 := hXa C rfl q₀ hset
  have hν0 : ∀ w, 0 ≤ C.ν0 w := fun w => PolyCtx.nu_nonneg _ _ _
  set e : ℤ × ℤ → ℝ := fun w => C.E0 U (C.X0a w) with he_def
  have he0 : ∀ w, 0 ≤ e w := fun w => C.E0_nonneg fun _ _ => hX0 w _
  have hfst := hfirst C rfl q₀ hset lap
  have hμpos : 0 < C.μroot q₀ := lt_of_lt_of_le (exp_pos _) hμ
  refine ⟨fun w hw => (hfst w hw).2, ?_, ?_⟩
  swap
  · -- `E_sk`
    rw [C.E0_sum]
    have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
    calc _ ≤ ∑ w ∈ R, L13 C.P.N (-0.90) * C.ν0 w :=
          Finset.sum_le_sum fun w hw => hesk C rfl q₀ hset lap w hw
      _ = L13 C.P.N (-0.90) * C.μroot q₀ := by rw [← Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right n3 hμpos.le
  -- Chebyshev
  set μ := C.μroot q₀ with hμdef
  have hμR : μ = ∑ w ∈ R, C.ν0 w := rfl
  set m := C.E0 U (C.Zroot q₀) with hm_def
  have hm_eq : m = ∑ w ∈ R, e w := by
    rw [hm_def]; unfold PolyCtx.Zroot; exact C.E0_sum R U (fun w => C.X0a w)
  have hm_up : m ≤ 2 * μ := by
    rw [hm_eq, hμR]
    calc ∑ w ∈ R, e w ≤ ∑ w ∈ R, (1 + y) * C.ν0 w := Finset.sum_le_sum fun w hw => (hfst w hw).2
      _ = (1 + y) * ∑ w ∈ R, C.ν0 w := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ w ∈ R, C.ν0 w := by
          have h0 := Finset.sum_nonneg fun w (_ : w ∈ R) => hν0 w
          linarith only [mul_nonneg (sub_nonneg.2 n1) h0, h0]
  have hm_lo : 5 / 6 * μ ≤ m := by
    rw [hm_eq]
    calc 5 / 6 * μ ≤ (1 - y) * μ := by
          linarith only [mul_nonneg (sub_nonneg.2 n1) hμpos.le]
      _ = ∑ w ∈ R, (1 - y) * C.ν0 w := by rw [hμR, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun w hw => (hfst w hw).1
  have hm0 : 0 ≤ m := by linarith only [hm_lo, hμpos]
  have hZ : C.Z0 U ≠ 0 := by
    intro h
    have : m = 0 := C.E0_of_Z0_eq_zero h _
    linarith only [this, hm_lo, hμpos]
  set t := m - μ / 2 with ht_def
  have ht : μ / 3 ≤ t := by linarith only [hm_lo, ht_def]
  have htpos : 0 < t := by linarith only [ht, hμpos]
  have hev : (fun c => if ∑ w ∈ R, C.X0a w c < μ / 2 then (1 : ℝ) else 0) =
      fun c => if C.Zroot q₀ c < m - t then 1 else 0 := by
    funext c; unfold PolyCtx.Zroot; congr 2; ring
  rw [hev]
  refine (C.E0_cheb hZ (C.Zroot q₀) htpos).trans ?_
  rw [← hm_def]
  -- second moment
  have hZ2 : C.E0 U (fun c => C.Zroot q₀ c ^ 2) =
      ∑ w₁ ∈ R, ∑ w₂ ∈ R, C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) := by
    have : (fun c => C.Zroot q₀ c ^ 2) = fun c => ∑ w₁ ∈ R, ∑ w₂ ∈ R, C.X0a w₁ c * C.X0a w₂ c := by
      funext c; unfold PolyCtx.Zroot; rw [sq, Finset.sum_mul_sum]
    rw [this, C.E0_sum]
    exact Finset.sum_congr rfl fun w₁ _ => C.E0_sum R U (fun w₂ c => C.X0a w₁ c * C.X0a w₂ c)
  set K4 := (log (C.P.N : ℝ)) ^ 4
  set K5 := (log (C.P.N : ℝ)) ^ 5
  have hlog0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := log_natCast_nonneg _
  have hK4 : 0 ≤ K4 := by positivity
  have hK5 : 0 ≤ K5 := by positivity
  set B : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    (1 + 8 * x) * e w₁ * e w₂ + PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) +
      PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂) with hB
  have hpair : ∀ w₁ ∈ R, ∀ w₂ ∈ R,
      C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤ B w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have t0 : 0 ≤ (1 + 8 * x) * e w₁ * e w₂ :=
      mul_nonneg (mul_nonneg (by linarith only [hx0]) (he0 w₁)) (he0 w₂)
    have t1 := PolyCtx.iv_nonneg (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (he0 w₁)
    have t2 := PolyCtx.iv_nonneg (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂)
      (mul_nonneg (mul_nonneg hK4 (hν0 w₁)) (he0 w₂))
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]
      have : C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤ e w₁ :=
        C.E0_mono fun c _ => mul_le_of_le_one_right (hX0 w₁ c) (hX1 w₂ hw₂ c)
      linarith only [this, t0, t2]
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases hab : AdjBins (C.P.slopeBin w₁) (C.P.slopeBin w₂)
    · have hmem : w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hab⟩
      rw [PolyCtx.iv_of hmem]
      have := hadj C rfl q₀ hset lap w₂ hw₂ w₁ hmem
      linarith only [this, t0, t1]
    · have := hfar C rfl q₀ hset lap w₁ hw₁ w₂ hw₂ hne hab
      linarith only [this, t1, t2]
  -- counting
  have hRpos : (0 : ℝ) < R.card := by
    have : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : μ = 0 := by rw [hμR, h, Finset.sum_empty]
      linarith only [this, hμpos]
    exact_mod_cast this.card_pos
  set Cm := K5 * μ / R.card
  have hCm : 0 ≤ Cm := div_nonneg (mul_nonneg hK5 hμpos.le) hRpos.le
  have hνmax : ∀ w ∈ R, C.ν0 w ≤ Cm := by
    intro w hw
    rw [le_div_iff₀ hRpos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ R) => hcmp w hw w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    rw [hμR]; linarith only [h]
  have hemax : ∀ w ∈ R, e w ≤ 2 * Cm := by
    intro w hw
    have h1 := (hfst w hw).2; have h2 := hνmax w hw; have h3 := hν0 w
    linarith only [h1, h2, h3, hCm, mul_nonneg (sub_nonneg.2 n1) h3]
  have hcount := sum_adjPartners_le (Finset.mem_filter.1 hq₀).2 (hbins C rfl q₀ hset)
  have s0 : ∑ w₁ ∈ R, ∑ w₂ ∈ R, (1 + 8 * x) * e w₁ * e w₂ = (1 + 8 * x) * m ^ 2 := by
    rw [hm_eq, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ => by ring
  have s1 : ∑ w₁ ∈ R, ∑ w₂ ∈ R, PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]
    have : ((R ∩ {w₁}).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right : R ∩ {w₁} ⊆ {w₁})
      rw [Finset.card_singleton] at this; exact_mod_cast this
    nlinarith only [mul_nonneg (sub_nonneg.2 this) (he0 w₁)]
  have s2 : ∑ w₁ ∈ R, ∑ w₂ ∈ R,
      PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂) ≤
      2 * (K4 * K5 ^ 2 * L13 C.P.N (-0.18)) * μ ^ 2 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ w₂ ∈ R, ((C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ) * (K4 * Cm * (2 * Cm)) := by
          refine Finset.sum_le_sum fun w₂ hw₂ => ?_
          calc ∑ w₁ ∈ R, PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂)
              ≤ ∑ w₁ ∈ R, PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂)
                  (K4 * Cm * (2 * Cm)) := by
                refine Finset.sum_le_sum fun w₁ hw₁ => ?_
                by_cases h : w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂
                · rw [PolyCtx.iv_of h, PolyCtx.iv_of h]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hνmax w₁ hw₁) hK4)
                    (hemax w₂ hw₂) (he0 w₂) (mul_nonneg hK4 hCm)
                · unfold PolyCtx.iv; rw [ite_eq_right h, ite_eq_right h]
            _ = ((R ∩ C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ) * (K4 * Cm * (2 * Cm)) :=
                PolyCtx.sum_iv_mem _ _ _
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      _ = (∑ w₂ ∈ R, ((C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ)) * (K4 * Cm * (2 * Cm)) := by
          rw [Finset.sum_mul]
      _ ≤ (L13 C.P.N (-0.18) * (R.card : ℝ) ^ 2) * (K4 * Cm * (2 * Cm)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := mul_sq_mul_two_div_sq_eq hRpos.ne'
  -- variance bound
  set K := K4 * K5 ^ 2 * L13 C.P.N (-0.18) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hK4 (sq_nonneg _)) (exp_pos _).le
  have hsumB : ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ ≤ (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 := by
    simp only [hB, Finset.sum_add_distrib]
    linarith only [s0, s1, s2]
  have hE2 : C.E0 U (fun c => C.Zroot q₀ c ^ 2) ≤ ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ := by
    rw [hZ2]
    exact Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpair w₁ hw₁ w₂ hw₂
  set V := 32 * x * μ ^ 2 + 2 * μ + 2 * K * μ ^ 2 with hV
  have hvar : C.E0 U (fun c => C.Zroot q₀ c ^ 2) - m ^ 2 ≤ V := by
    have h1 : 8 * x * m ^ 2 ≤ 32 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 8 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith only [h]
    have e1 : (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 - m ^ 2 =
        8 * x * m ^ 2 + m + 2 * K * μ ^ 2 := by ring
    linarith only [hE2, hsumB, e1, h1, hV, hm_up]
  have hV0 : 0 ≤ V := by
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) (sq_nonneg μ)
    have h2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hx0) (sq_nonneg μ)
    linarith only [h1, h2, hμpos, hV]
  have hμ3 : 0 < μ / 3 := div_pos hμpos (by norm_num)
  have ht2 : (μ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hμ3.le ht 2
  have hinv : 1 / μ ≤ L13 C.P.N (-2.80) := by
    rw [div_le_iff₀ hμpos]
    have h1 : L13 C.P.N (-2.80) * L13 C.P.N 2.80 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    rw [← h1]; exact mul_le_mul_of_nonneg_left hμ (exp_pos _).le
  have hK14 : K = (log (C.P.N : ℝ)) ^ 14 * L13 C.P.N (-0.18) := by rw [hK]; ring
  calc _ ≤ V / t ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg t)
    _ ≤ V / (μ / 3) ^ 2 := div_le_div_of_nonneg_left hV0 (pow_pos hμ3 2) ht2
    _ = 288 * x + 18 * (1 / μ) + 18 * K := by
        rw [hV]; field_simp; ring
    _ ≤ 288 * x + 18 * L13 C.P.N (-2.80) + 36 * K := by linarith only [hinv, hK0]
    _ ≤ _ := by rw [hK14]; exact n2

end IntegerFactorization
