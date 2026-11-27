import IntegerFactorization.Sec4.Lemma441
import IntegerFactorization.Sec3.Lemma354a

/-!
# Lemma 4.4(2) — level-0 rational roots (`paper.txt:2911–2933, 3080–3128`), item L4.4(2)

Depth 1 (D9): `lemma_4_4_2` is proved from sorried skeleton steps `lemma_4_4_2_step_*`. The
assembly classifies the pairs of `R_{q₀}²` (diagonal, adjacent slope bins counted by the
rational goodness of `q₀` (Lemma 4.3), non-adjacent bins), bounds the variance, applies
Chebyshev's inequality, and sums the `E_sk^{(0)}` bound. As in L4.4(1), the moment steps are
stated under both laws, with the `P₀ → P_Lap` transfer (`paper.txt:3125–3128`) inside.
-/

namespace IntegerFactorization

open Real

/-! ### Algebra of the one-sided expectation `E0` -/

namespace PolyCtx

variable (C : PolyCtx)

theorem E0_mono {U : Finset C.Vec} {φ ψ : C.Vec → ℝ} (h : ∀ c ∈ U, φ c ≤ ψ c) :
    C.E0 U φ ≤ C.E0 U ψ := by
  unfold E0
  apply div_le_div_of_nonneg_right _ (C.Z0_nonneg U)
  exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) (C.GLap_nonneg c)

theorem E0_add (U : Finset C.Vec) (φ ψ : C.Vec → ℝ) :
    C.E0 U (fun c => φ c + ψ c) = C.E0 U φ + C.E0 U ψ := by
  unfold E0; simp only [mul_add, Finset.sum_add_distrib, add_div]

theorem E0_const_mul (U : Finset C.Vec) (a : ℝ) (φ : C.Vec → ℝ) :
    C.E0 U (fun c => a * φ c) = a * C.E0 U φ := by
  unfold E0
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

theorem E0_sum {ι : Type} (s : Finset ι) (U : Finset C.Vec) (φ : ι → C.Vec → ℝ) :
    C.E0 U (fun c => ∑ i ∈ s, φ i c) = ∑ i ∈ s, C.E0 U (φ i) := by
  unfold E0
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem E0_zero_fun (U : Finset C.Vec) : C.E0 U (fun _ => 0) = 0 := by unfold E0; simp

theorem E0_nonneg {U : Finset C.Vec} {φ : C.Vec → ℝ} (h : ∀ c ∈ U, 0 ≤ φ c) :
    0 ≤ C.E0 U φ := by
  rw [← C.E0_zero_fun U]; exact C.E0_mono h

theorem E0_of_Z0_eq_zero {U : Finset C.Vec} (h : C.Z0 U = 0) (φ : C.Vec → ℝ) :
    C.E0 U φ = 0 := by
  unfold E0; simp [h]

theorem E0_one {U : Finset C.Vec} (hU : C.Z0 U ≠ 0) : C.E0 U (fun _ => 1) = 1 := by
  unfold E0; simp only [mul_one]; exact div_self hU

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

/-! ### Skeleton steps of Lemma 4.4(2) (Pass 1, D9) -/

/-- **L4.4(2) step (`X_a^{(0)} ≤ 1`)**: Lemma 3.5(1). -/
theorem lemma_4_4_2_step_X0a : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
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
      by_contra h; unfold wt at h0; rw [if_neg h] at h0; exact lt_irrefl _ h0
    have e : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn.le).symm
    rw [e] at h0 ⊢
    exact (lemma_3_5_1 y u n.toNat hy100 hu10 h0).2.2.2.1
  exact_mod_cast hq


/-- **L4.4(2) step (`μ_root`)** (`paper.txt:3080–3083`): "`|R_{q₀}| ≥ L_N(1/3,3.80)` and
`ν₂(a) ≥ L_N(1/3,−0.47)` (Lemmas 2.8(4) and 3.5(3)) give `μ_root(q₀) ≥ L_N(1/3,3.30) > L_N(1/3,2.80)`,
with `(ln N)^5` comparability across `B_{q₀}`." -/
theorem lemma_4_4_2_step_mu (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ q₀, C.RootSetting q₀ →
      L13 P.N 2.80 ≤ C.μroot q₀ ∧
      ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w' ∈ P.Rq0 C.g₀ C.g₁ q₀, C.ν0 w ≤ (log P.N) ^ 5 * C.ν0 w' := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_comparability hC.pnt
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
    unfold PolyCtx.ν0 PolyCtx.tuned0
    push_cast at this ⊢
    exact this


/-- **L4.4(2) step (slope bins)**: every `a ∈ R_{q₀}` has `a/b ∈ [3, 8)`, so its slope bin is
`< M_bins` (`a/b = 8` would force `b = 1`). -/
theorem lemma_4_4_2_step_bins : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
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

theorem avgW_nonneg (y u z0 m R : ℕ) : 0 ≤ avgW y u z0 m R := by
  unfold avgW
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  unfold wt; split_ifs <;> positivity

theorem PolyCtx.X0a_nonneg (C : PolyCtx) (w : ℤ × ℤ) (c : C.Vec) : 0 ≤ C.X0a w c := by
  unfold PolyCtx.X0a wt; split_ifs <;> positivity

/-- Pure arithmetic: closeness of `avgW` to `ν₀` from `|avgW − ν(z₀)| ≤ e ν(z₀)` and
`|ν(z₀) − ν₀| ≤ (e/100) ν₀`. -/
theorem close_alg {a nz ν e e28 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (h28 : 0 ≤ e28)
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

/-- Pure arithmetic for the non-adjacent pairs. -/
theorem far_alg {E E1 E2 ν A e e30 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (h30 : 0 ≤ e30)
    (h30e : e30 ≤ e) (hE : E ≤ (1 + e30) * A * E2 + e30 * ν * E2) (hA : A ≤ (1 + 2 * e) * ν)
    (hA0 : 0 ≤ A) (hE2 : 0 ≤ E2) (hν : 0 ≤ ν) (hE1 : |E1 - ν| ≤ 2 * e * ν) :
    E ≤ (1 + 8 * e) * E1 * E2 := by
  have a1 : (1 + e30) * A ≤ (1 + e) * ((1 + 2 * e) * ν) :=
    mul_le_mul (by linarith) hA hA0 (by linarith)
  have a2 := mul_le_mul_of_nonneg_right a1 hE2
  have a3 := mul_le_mul_of_nonneg_right h30e (mul_nonneg hν hE2)
  have hE1l : (1 - 2 * e) * ν ≤ E1 := by have := (abs_le.1 hE1).1; linarith
  have k1 : (1 + 8 * e) * ((1 - 2 * e) * ν) * E2 ≤ (1 + 8 * e) * E1 * E2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1l (by linarith)) hE2
  have hc : (1 + e) * (1 + 2 * e) + e ≤ (1 + 8 * e) * (1 - 2 * e) := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 he)]
  have k2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hν hE2)
  nlinarith

/-- Pure arithmetic for the adjacent pairs (`(ln N)^4` bound). -/
theorem adj_alg {E A E2 ν nz e30 s ℓ lN : ℝ} (he30 : 0 ≤ e30) (he30' : e30 ≤ 1)
    (hE : E ≤ (1 + e30) * A * E2 + e30 * ν * E2) (hA0 : 0 ≤ A)
    (hA : A ≤ 20 * s * (((2 : ℕ) : ℝ) + 1) * (3 * (((2 : ℕ) : ℝ) + 1) * ℓ) ^ 2 * nz)
    (hs0 : 0 ≤ s) (hs : s ≤ lN) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ lN) (hnz0 : 0 ≤ nz) (hnz : nz ≤ 2 * ν)
    (hν : 0 ≤ ν) (hE2 : 0 ≤ E2) (hlN : (10 : ℝ) ^ 5 ≤ lN) :
    E ≤ lN ^ 4 * ν * E2 := by
  have hA' : A ≤ 4860 * s * ℓ ^ 2 * nz := by
    have h := hA; push_cast at h; linarith
  have hlN0 : 0 ≤ lN := by linarith
  have b1 : s * ℓ ^ 2 ≤ lN * lN ^ 2 :=
    mul_le_mul hs (pow_le_pow_left₀ hℓ0 hℓ 2) (by positivity) hlN0
  have b2 : A ≤ 4860 * (lN * lN ^ 2) * (2 * ν) := by
    have c1 : 4860 * s * ℓ ^ 2 * nz ≤ 4860 * (lN * lN ^ 2) * nz := by
      nlinarith [mul_le_mul_of_nonneg_right b1 hnz0]
    have c2 : 4860 * (lN * lN ^ 2) * nz ≤ 4860 * (lN * lN ^ 2) * (2 * ν) :=
      mul_le_mul_of_nonneg_left hnz (by positivity)
    linarith
  have b3 : (1 + e30) * A ≤ 2 * (4860 * (lN * lN ^ 2) * (2 * ν)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he30') hA0]
  have b4 := mul_le_mul_of_nonneg_right b3 hE2
  have b5 : e30 * ν * E2 ≤ ν * E2 := by
    nlinarith [mul_le_mul_of_nonneg_right he30' (mul_nonneg hν hE2)]
  have h3 : 1 ≤ lN ^ 3 := one_le_pow₀ (by linarith)
  have b6 : 19440 * (lN * lN ^ 2) + 1 ≤ lN ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg hlN0 3) (sub_nonneg.2 hlN)]
  have b7 := mul_le_mul_of_nonneg_right b6 (mul_nonneg hν hE2)
  nlinarith

/-- Pure arithmetic for `E_sk^{(0)}`. -/
theorem esk_alg {E S ℓ T L93 Ls L9 nz ν e30 : ℝ} (he30 : 0 ≤ e30) (he30' : e30 ≤ 1)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ T) (hL93 : 0 ≤ L93) (hnz0 : 0 ≤ nz) (hν : 0 ≤ ν)
    (hE : E ≤ (1 + e30) * S + Ls * ν)
    (hS : S ≤ (3 * (((1 : ℕ) : ℝ) + 1) * ℓ) ^ 1 * L93 * nz) (hnz : nz ≤ 2 * ν)
    (h1 : 48 * T ^ 1 * L93 ≤ L9) (h2 : 2 * Ls ≤ L9) : E ≤ L9 * ν := by
  have hS' : S ≤ 6 * ℓ * L93 * nz := by
    have h := hS; push_cast at h; linarith
  have a1 : (1 + e30) * S ≤ (1 + e30) * (6 * ℓ * L93 * nz) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have p0 : 0 ≤ 6 * ℓ * L93 * nz := by positivity
  have a2 : (1 + e30) * (6 * ℓ * L93 * nz) ≤ 2 * (6 * ℓ * L93 * nz) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he30') p0]
  have hT0 : 0 ≤ T := le_trans hℓ0 hℓ
  have a3 : 6 * ℓ * L93 * nz ≤ 6 * T * L93 * (2 * ν) := by
    have : ℓ * nz ≤ T * (2 * ν) := mul_le_mul hℓ hnz hnz0 hT0
    nlinarith [mul_le_mul_of_nonneg_left this hL93]
  have a4 : 48 * T ^ 1 * L93 * ν ≤ L9 * ν := mul_le_mul_of_nonneg_right h1 hν
  have a5 : 2 * Ls * ν ≤ L9 * ν := mul_le_mul_of_nonneg_right h2 hν
  nlinarith

/-- Eventual numerics for `E_sk^{(0)}`: `48(ln N + 1)L_N(1/3,−0.93) ≤ L_N(1/3,−0.90)` and
`2L_N(1/3,−3) ≤ L_N(1/3,−0.90)`. -/
theorem lemma_4_4_2_num_esk : EvParams fun P =>
    48 * (log (P.N : ℝ) + 1) ^ 1 * L13 P.N (-0.93) ≤ L13 P.N (-0.90) ∧
      2 * L13 P.N (-3) ≤ L13 P.N (-0.90) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_mul_L13_le 48 1 (a := -0.93) (b := -0.90) (by norm_num),
    eventually_const_mul_L13_le 2 (a := -3) (b := -0.90) (by norm_num)] with N h1 h2 P hPN _
  subst hPN
  exact ⟨h1, h2⟩

/-- Eventual smallness: `e^{−27(ln ln N)²} ≤ 1/100`, `e^{−(ln ln N)²} ≤ 1/100`, `N` large and
`10⁵ ≤ ln N`. -/
theorem lemma_4_4_2_small : EvParams fun P =>
    exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧ exp (-1 * P.llN ^ 2) ≤ 1 / 100 ∧ LargeN P.N ∧
      (10 : ℝ) ^ 5 ≤ log (P.N : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_exp_loglog_le (a := 1) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_LargeN, eventually_log_ge ((10 : ℝ) ^ 5)] with N h1 h2 hL h3 P hPN _
  subst hPN
  exact ⟨h1, h2, hL, h3⟩

/-- Facts at a root `a ∈ R_{q₀}` (as in `lemma_4_4_2_step_mu`): admissibility of the tuned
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
    exact_mod_cast hyQ.trans (Params.Q0_le_N (P := C.P))
  have key : |4 * ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).1 : ℝ) *
      (log ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 2 := by
    have := hT.2.2.2.2.2.2.2.1
    push_cast at this
    linarith
  exact ⟨hadm, hX0', key, hy1, hyN⟩

/-- **L4.4(2) shift bridge, one point** (`paper.txt:3083–3086`, Lemma 4.2(4) with the shift
`3∑ w_s X^s(−Y)^{d−s}`, `m_AP = 3`): there are `z₀ ≈ M a^d` and `R` obeying the hypotheses of
Lemma 3.5(4)(a) with `|E[X_a^{(0)}] − avgW(y_{2,a}, u_{2,a}; z₀, 3, R)| ≤ e^{−30(ln ln N)²}ν₂(a)`
(the transfer `P₀ → P_Lap` of `paper.txt:3125–3128` included). -/
theorem lemma_4_4_2_shift_one : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ z0 R : ℕ,
      AP4aHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R 3 ∧
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) ∧
      |C.E0 (C.U0 lap) (C.X0a w) - avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 3 R| ≤
        exp (-30 * P.llN ^ 2) * C.ν0 w := by
  sorry

/-- **L4.4(2) shift bridge, non-adjacent pair** (`paper.txt:3087–3093`): `m₂ = 3q₀(|b₂a₁ − a₂b₁|/q₀)`
is free of `S_bad`, `H/X₀ ≥ L_N(1/3,−0.195)`; shifting along the direction fixing `f(a₂)`,
`E[X_{a₁}X_{a₂}] ≤ (1 + e^{−30(ln ln N)²}) avgW(a₁) E[X_{a₂}] + e^{−30(ln ln N)²}ν₂(a₁)E[X_{a₂}]`
with Lemma 3.5(4)(a)'s hypotheses. -/
theorem lemma_4_4_2_shift_far : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ lap,
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) → ∃ z0 R mAP : ℕ,
          AP4aHyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 R mAP ∧
          |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
            exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d) ∧
          C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
            (1 + exp (-30 * P.llN ^ 2)) *
                avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 mAP R * C.E0 (C.U0 lap) (C.X0a w₂) +
              exp (-30 * P.llN ^ 2) * C.ν0 w₁ * C.E0 (C.U0 lap) (C.X0a w₂) := by
  sorry

/-- **L4.4(2) shift bridge, adjacent pair** (`paper.txt:3093–3096`): same as the non-adjacent
bridge, but with the hypotheses of Lemma 3.5(4)(b) for `u′ = 2`
(`(y_{2,a₁}/2)³ ≥ L_N(2/3, 0.55) ≫ 6m₂(z₀/H)`). -/
theorem lemma_4_4_2_shift_adj : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ lap,
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂, ∃ z0 R mAP : ℕ,
        AP4Hyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 mAP ∧ 1 ≤ R ∧
        6 * mAP * ((z0 : ℝ) / (2 * mAP * R : ℝ)) ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) ∧
        (2 * mAP * R : ℝ) ≤ z0 / 2 ∧
        |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
          exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d) ∧
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + exp (-30 * P.llN ^ 2)) *
              avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 mAP R * C.E0 (C.U0 lap) (C.X0a w₂) +
            exp (-30 * P.llN ^ 2) * C.ν0 w₁ * C.E0 (C.U0 lap) (C.X0a w₂) := by
  sorry

/-- The hypotheses of Lemma 3.6(3), in the order of `lemma_3_6_3`. -/
def Esk36Hyp (P : Params) (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ) : Prop :=
  P.Admissible y₁ u₀ ∧ 1 ≤ a ∧ a ≤ P.N ∧ 1 ≤ b ∧ b ≤ P.N ∧ Int.gcd a b = 1 ∧
    sqrt y₁ ≤ max a b ∧ 1 ≤ Yforb ∧ (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) ∧
    (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) ∧
    |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 ∧ 1 ≤ mAP ∧ 1 ≤ R ∧ (2 * mAP * R : ℝ) ≤ z₀ / 2 ∧
    1 ≤ u' ∧ u' ≤ 2 * u₀ ∧ 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u'

open Classical in
/-- **L4.4(2) shift bridge, `E_sk^{(0)}`** (`paper.txt:3086`, `3125–3128`): with `Y_forb = 1`,
`u′ = 1`, the hypotheses of Lemma 3.6(3) hold for some `z₀ ≈ M a^d`, `R`, `m_AP = 3`, and
`E[X_a 1_{E_sk}] ≤ (1 + e^{−30(ln ln N)²}) · (the Lemma 3.6(3) average) + L_N(1/3,−3)ν₂(a)`. -/
theorem lemma_4_4_2_shift_esk : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ z0 R mAP : ℕ,
      Esk36Hyp P (C.tuned0 w).2 (C.tuned0 w).1 w.1 w.2 1 z0 R mAP 1 ∧
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) ∧
      C.E0 (C.U0 lap) (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        (1 + exp (-30 * P.llN ^ 2)) *
            (1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
              (if ∃ p ∈ P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ z0 + mAP * t then
                (wt (C.tuned0 w).2 (C.tuned0 w).1 (z0 + mAP * t) : ℝ) else 0)) +
          L13 P.N (-3) * C.ν0 w := by
  sorry

/-- Lemma 3.5(4)(a) in the form used here (`AP4aHyp` bundled). -/
theorem lemma_4_4_2_4a_of (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y u z0 R mAP : ℕ, AP4aHyp P y u z0 R mAP →
      |avgW y u z0 mAP R - nu (z0 : ℝ) y u| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) y u :=
  (lemma_3_5_4a hC).mono fun P _ h y u z0 R mAP hA =>
    h y u z0 R mAP hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2

/-- Continuity of `ν` from `z₀ ≈ M a^d` to the tuned density `ν₂(a)` (Lemma 3.5(3)). -/
theorem lemma_4_4_2_nu_close (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 : ℕ,
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 - C.ν0 w| ≤ exp (-28 * P.llN ^ 2) * C.ν0 w := by
  have hL' : EvParams fun P => LargeN P.N := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL
  refine ((lemma_3_5_3_continuity_nu hC.pnt).and hL').mono ?_
  rintro P hP ⟨hcont, hL⟩ C hCP q₀ hR w hw z0 hz0
  subst hCP
  obtain ⟨hadm, hX0, hz, -, -⟩ := C.root_point hP hL hR.2.2 hw
  exact hcont _ _ hadm _ hX0 hz (z0 : ℝ) hz0

/-- `avgW` is within `1.1 e^{−27(ln ln N)²} ν₂(a)` of `ν₂(a)` under the hypotheses of
Lemma 3.5(4)(a) with `z₀ ≈ M a^d`. -/
theorem lemma_4_4_2_avg_close (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 R mAP : ℕ,
      AP4aHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R mAP →
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 mAP R - C.ν0 w| ≤
        11 / 10 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((lemma_4_4_2_4a_of hC).and ((lemma_4_4_2_nu_close hC).and lemma_4_4_2_small)).mono ?_
  rintro P hP ⟨h4a, hnu, hs1, hs2, -⟩ C hCP q₀ hR w hw z0 R mAP hA hz0
  have h1 := h4a _ _ z0 R mAP hA
  have h2 := hnu C hCP q₀ hR w hw z0 hz0
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have he28 := exp_28_le hs2
  exact close_alg (exp_pos _).le hs1 (exp_pos _).le he28 hν0 h1 h2

/-- Sharp first moment: `|E[X_a^{(0)}] − ν₂(a)| ≤ 2e^{−27(ln ln N)²}ν₂(a)` (`paper.txt:3083–3086`). -/
theorem lemma_4_4_2_first_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 (C.U0 lap) (C.X0a w) - C.ν0 w| ≤ 2 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((lemma_4_4_2_avg_close hC).and (lemma_4_4_2_shift_one.and lemma_4_4_2_small)).mono ?_
  rintro P hP ⟨hav, hsh, hs1, hs2, -⟩ C hCP q₀ hR lap w hw
  obtain ⟨z0, R, hA, hz0, hE⟩ := hsh C hCP q₀ hR lap w hw
  have h1 := hav C hCP q₀ hR w hw z0 R 3 hA hz0
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have he30 := exp_30_le (sq_nonneg P.llN) hs2
  have he0 := (exp_pos (-27 * P.llN ^ 2)).le
  have hh := abs_sub_le (C.E0 (C.U0 lap) (C.X0a w)) (avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 3 R)
    (C.ν0 w)
  have k := mul_le_mul_of_nonneg_right he30 hν0
  nlinarith [mul_nonneg he0 hν0]

/-- **L4.4(2) step (first moment)** (`paper.txt:3083–3086`): shifting `c̃⁽¹⁾` by
`3∑ w_s X^s(−Y)^{d−s}` (`m_AP = 3`), Lemma 3.5(4)(a) gives
`E[X_a^{(0)}] = (1 + O(e^{−27(ln ln N)²}))ν(M a^d; y_{2,a}, u_{2,a})`. -/
theorem lemma_4_4_2_step_first (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      (1 - exp (-26 * P.llN ^ 2)) * C.ν0 w ≤ C.E0 (C.U0 lap) (C.X0a w) ∧
      C.E0 (C.U0 lap) (C.X0a w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.ν0 w := by
  refine ((lemma_4_4_2_first_sharp hC).and lemma_4_4_2_small).mono ?_
  rintro P hP ⟨hfs, hs1, hs2, -⟩ C hCP q₀ hR lap w hw
  have h := hfs C hCP q₀ hR lap w hw
  obtain ⟨hl, hr⟩ := abs_le.1 h
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have h27 := exp_27_le hs2
  have k := mul_le_mul_of_nonneg_right h27 hν0
  have k2 := mul_nonneg (exp_pos (-26 * P.llN ^ 2)).le hν0
  constructor <;> nlinarith

/-- **L4.4(2) step (non-adjacent bins)** (`paper.txt:3087–3093`): for distinct `a₁, a₂` with
`|α − β| ≥ 2`, `m₂ = 3q₀(|b₂a₁ − a₂b₁|/q₀)` is free of `S_bad`, `H/X₀ ≥ L_N(1/3,−0.195)`, and
Lemma 3.5(4)(a) gives `E[X_{a₁}X_{a₂}] ≤ (1 + 8e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`. -/
theorem lemma_4_4_2_step_far (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + 8 * exp (-27 * P.llN ^ 2)) * C.E0 (C.U0 lap) (C.X0a w₁) *
            C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((lemma_4_4_2_avg_close hC).and ((lemma_4_4_2_first_sharp hC).and
    (lemma_4_4_2_shift_far.and lemma_4_4_2_small))).mono ?_
  rintro P hP ⟨hav, hfs, hsh, hs1, hs2, -⟩ C hCP q₀ hR lap w₁ hw₁ w₂ hw₂ hne hna
  obtain ⟨z0, R, mAP, hA, hz0, hE⟩ := hsh C hCP q₀ hR lap w₁ hw₁ w₂ hw₂ hne hna
  have h1 := hav C hCP q₀ hR w₁ hw₁ z0 R mAP hA hz0
  have hν0 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have he0 := (exp_pos (-27 * P.llN ^ 2)).le
  have he30 := exp_30_le (sq_nonneg P.llN) hs2
  exact far_alg he0 hs1 (exp_pos _).le (by linarith) hE
    (by have := (abs_le.1 h1).2; nlinarith [mul_nonneg he0 hν0])
    (avgW_nonneg _ _ _ _ _) (C.E0_nonneg fun _ _ => C.X0a_nonneg _ _) hν0
    (hfs C hCP q₀ hR lap w₁ hw₁)

/-- **L4.4(2) step (adjacent bins)** (`paper.txt:3093–3096`): for distinct `a₁, a₂` in adjacent
bins, Lemma 3.5(4)(b) with `u′ = 2` gives `E[X_{a₁}X_{a₂}] ≤ (ln N)^4 ν₂(a₁) E[X_{a₂}]`. -/
theorem lemma_4_4_2_step_adj (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (log P.N) ^ 4 * C.ν0 w₁ * C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((lemma_3_5_4b hC.brunTitchmarsh hC.pnt).and ((lemma_4_4_2_nu_close hC).and
    (lemma_4_4_2_shift_adj.and lemma_4_4_2_small))).mono ?_
  rintro P hP ⟨h4b, hnu, hsh, hs1, hs2, hL, hlog⟩ C hCP q₀ hR lap w₂ hw₂ w₁ hw₁
  subst hCP
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ :=
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  obtain ⟨z0, R, mAP, hAP, hR1, h6, hH, hz0, hE⟩ := hsh C rfl q₀ hR lap w₂ hw₂ w₁ hw₁
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw₁R
  have hu10 : 10 ≤ (C.tuned0 w₁).1 := by
    have := (le_max_left (10 : ℝ) _).trans hadm.2.2.1
    exact_mod_cast this
  have hb := h4b _ _ z0 R mAP 2 hAP (by norm_num) (by omega) hR1 h6 hH
  have hnz := hnu C rfl q₀ hR w₁ hw₁R z0 hz0
  have hν0 : 0 ≤ C.ν0 w₁ := PolyCtx.nu_nonneg _ _ _
  have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 := PolyCtx.nu_nonneg _ _ _
  have he0 := (exp_pos (-27 * C.P.llN ^ 2)).le
  have he28 := exp_28_le hs2
  have he30 := exp_30_le (sq_nonneg C.P.llN) hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 := by linarith
  have hnz2 : nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 ≤ 2 * C.ν0 w₁ := by
    have := (abs_le.1 hnz).2
    nlinarith [mul_nonneg (sub_nonneg.2 he28') hν0]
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
  exact adj_alg (exp_pos _).le (by linarith) hE (avgW_nonneg _ _ _ _ _) hb (sqrt_nonneg _) hs
    hlog_y0 hlog_y hnz0 hnz2 hν0 (C.E0_nonneg fun _ _ => C.X0a_nonneg _ _) hlog

open Classical in
/-- **L4.4(2) step (`E_sk^{(0)}`)** (`paper.txt:3086`): Lemma 3.6(3) with `u′ = 1` gives
`E[X_a^{(0)} 1_{E_sk^{(0)}(a)}] ≤ L_N(1/3,−0.90)ν₂(a)`. -/
theorem lemma_4_4_2_step_esk (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      C.E0 (C.U0 lap) (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 P.N (-0.90) * C.ν0 w := by
  refine ((lemma_3_6_3 hC).and ((lemma_4_4_2_nu_close hC).and (lemma_4_4_2_shift_esk.and
    (lemma_4_4_2_small.and lemma_4_4_2_num_esk)))).mono ?_
  rintro P hP ⟨h36, hnu, hsh, ⟨hs1, hs2, hL, hlog⟩, hn1, hn2⟩ C hCP q₀ hR lap w hw
  subst hCP
  obtain ⟨z0, R, mAP, hyp, hz0, hE⟩ := hsh C rfl q₀ hR lap w hw
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17⟩ := hyp
  have h := h36 hR.1.1.1 _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
    k16 k17
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw
  have hnz := hnu C rfl q₀ hR w hw z0 hz0
  have hν0 : 0 ≤ C.ν0 w := PolyCtx.nu_nonneg _ _ _
  have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 := PolyCtx.nu_nonneg _ _ _
  have he0 := (exp_pos (-27 * C.P.llN ^ 2)).le
  have he28 := exp_28_le hs2
  have he30 := exp_30_le (sq_nonneg C.P.llN) hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 := by linarith
  have hnz2 : nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 ≤ 2 * C.ν0 w := by
    have := (abs_le.1 hnz).2
    nlinarith [mul_nonneg (sub_nonneg.2 he28') hν0]
  have hlog_y : log ((C.tuned0 w).2 : ℝ) ≤ log (C.P.N : ℝ) := log_le_log (by linarith) hyN
  have hlog_y0 : 0 ≤ log ((C.tuned0 w).2 : ℝ) := log_nonneg hy1
  exact esk_alg (exp_pos _).le (by linarith) hlog_y0 (by linarith) (exp_pos _).le hnz0 hν0 hE h
    hnz2 hn1 hn2

/-- **L4.4(2) step (numerics)**: the constants of the variance bound and Chebyshev's inequality
close. In the assembly:
`Pr[Z^{(0)} < μ/2] ≤ 288e^{−27(ln ln N)²} + 18/μ + 36(ln N)^{14}L_N(1/3,−0.18)`. -/
theorem lemma_4_4_2_step_numeric : EvParams fun P =>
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

theorem cancel_aux2 {L r K4 K5 μ : ℝ} (hr : r ≠ 0) :
    (L * r ^ 2) * (K4 * (K5 * μ / r) * (2 * (K5 * μ / r))) = 2 * (K4 * K5 ^ 2 * L) * μ ^ 2 := by
  field_simp

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
set_option maxHeartbeats 400000 in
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
  have H := ((lemma_4_4_2_step_X0a.and (lemma_4_4_2_step_mu hC)).and
    (lemma_4_4_2_step_bins.and (lemma_4_4_2_step_first hC))).and
    (((lemma_4_4_2_step_far hC).and (lemma_4_4_2_step_adj hC)).and
      ((lemma_4_4_2_step_esk hC).and lemma_4_4_2_step_numeric))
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
          have := Finset.sum_nonneg fun w (_ : w ∈ R) => hν0 w
          nlinarith
  have hm_lo : 5 / 6 * μ ≤ m := by
    rw [hm_eq]
    calc 5 / 6 * μ ≤ (1 - y) * μ := by nlinarith
      _ = ∑ w ∈ R, (1 - y) * C.ν0 w := by rw [hμR, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun w hw => (hfst w hw).1
  have hm0 : 0 ≤ m := by linarith
  have hZ : C.Z0 U ≠ 0 := by
    intro h
    have : m = 0 := C.E0_of_Z0_eq_zero h _
    linarith
  set t := m - μ / 2 with ht_def
  have ht : μ / 3 ≤ t := by linarith
  have htpos : 0 < t := by linarith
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
    have t0 : 0 ≤ (1 + 8 * x) * e w₁ * e w₂ := by have := he0 w₁; have := he0 w₂; positivity
    have t1 := PolyCtx.iv_nonneg (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (he0 w₁)
    have t2 := PolyCtx.iv_nonneg (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂)
      (mul_nonneg (mul_nonneg hK4 (hν0 w₁)) (he0 w₂))
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]
      have : C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤ e w₁ :=
        C.E0_mono fun c _ => mul_le_of_le_one_right (hX0 w₁ c) (hX1 w₂ hw₂ c)
      linarith
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases hab : AdjBins (C.P.slopeBin w₁) (C.P.slopeBin w₂)
    · have hmem : w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hab⟩
      rw [PolyCtx.iv_of hmem]
      have := hadj C rfl q₀ hset lap w₂ hw₂ w₁ hmem
      linarith
    · have := hfar C rfl q₀ hset lap w₁ hw₁ w₂ hw₂ hne hab
      linarith
  -- counting
  have hRpos : (0 : ℝ) < R.card := by
    have : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : μ = 0 := by rw [hμR, h, Finset.sum_empty]
      linarith
    exact_mod_cast this.card_pos
  set Cm := K5 * μ / R.card
  have hCm : 0 ≤ Cm := by positivity
  have hνmax : ∀ w ∈ R, C.ν0 w ≤ Cm := by
    intro w hw
    rw [le_div_iff₀ hRpos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ R) => hcmp w hw w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    rw [hμR]; linarith
  have hemax : ∀ w ∈ R, e w ≤ 2 * Cm := by
    intro w hw
    have := (hfst w hw).2; have := hνmax w hw; have := hν0 w
    nlinarith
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
    nlinarith [he0 w₁]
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
                · unfold PolyCtx.iv; rw [if_neg h, if_neg h]
            _ = ((R ∩ C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ) * (K4 * Cm * (2 * Cm)) :=
                PolyCtx.sum_iv_mem _ _ _
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      _ = (∑ w₂ ∈ R, ((C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ)) * (K4 * Cm * (2 * Cm)) := by
          rw [Finset.sum_mul]
      _ ≤ (L13 C.P.N (-0.18) * (R.card : ℝ) ^ 2) * (K4 * Cm * (2 * Cm)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := cancel_aux2 hRpos.ne'
  -- variance bound
  set K := K4 * K5 ^ 2 * L13 C.P.N (-0.18) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hK4 (sq_nonneg _)) (exp_pos _).le
  have hsumB : ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ ≤ (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 := by
    simp only [hB, Finset.sum_add_distrib]
    linarith
  have hE2 : C.E0 U (fun c => C.Zroot q₀ c ^ 2) ≤ ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ := by
    rw [hZ2]
    exact Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpair w₁ hw₁ w₂ hw₂
  set V := 32 * x * μ ^ 2 + 2 * μ + 2 * K * μ ^ 2 with hV
  have hvar : C.E0 U (fun c => C.Zroot q₀ c ^ 2) - m ^ 2 ≤ V := by
    have h1 : 8 * x * m ^ 2 ≤ 32 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 8 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith
    have e1 : (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 - m ^ 2 =
        8 * x * m ^ 2 + m + 2 * K * μ ^ 2 := by ring
    linarith
  have hV0 : 0 ≤ V := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) (sq_nonneg μ)
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hx0) (sq_nonneg μ)
    linarith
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
    _ ≤ 288 * x + 18 * L13 C.P.N (-2.80) + 36 * K := by linarith
    _ ≤ _ := by rw [hK14]; exact n2

end IntegerFactorization
