module

public import IntegerFactorization.Sec6.TreeRoot
public import IntegerFactorization.Sec6.TreeCancel
public import IntegerFactorization.Sec6.Lemma46

@[expose] public section

/-!
# Lemma 4.6(1): the size estimates

Every integer evaluated in `DescentTree(q₀)` is at most `N^{1/10}` for large `N` (PDF p. 39:
`f_ι(a) ≤ 2 M E_{Q₀}^d = N^{1/12+o(1)}`, `n_rat ≤ L_N(2/3, 3)`, `Δ_t ≤ E_{Q₀}² ≤ L_N(2/3, 0.35)`).
-/

namespace IntegerFactorization

open Real

/-- `3 exp x ≤ N^{1/10}` when `x ≤ ln N / 11` (`N^{1/110} ≥ 3`). -/
theorem Params.exp_le_rpow_tenth {P : Params} (hL : LargeN P.N) {x : ℝ}
    (hx : x ≤ log (P.N : ℝ) / 11) : 3 * exp x ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  have hN := hL.N_pos
  have hlog := hL.logN
  have h1 : (P.N : ℝ) ^ ((1 : ℝ) / 10) = exp (log (P.N : ℝ) / 10) := by
    rw [rpow_def_of_pos hN]; congr 1; ring
  have h3 : (3 : ℝ) ≤ exp (log (P.N : ℝ) / 110) := by
    have := add_one_le_exp (log (P.N : ℝ) / 110)
    linarith
  calc 3 * exp x ≤ exp (log (P.N : ℝ) / 110) * exp (log (P.N : ℝ) / 11) :=
        mul_le_mul h3 (exp_le_exp.2 hx) (exp_pos _).le (exp_pos _).le
    _ = exp (log (P.N : ℝ) / 10) := by rw [← exp_add]; congr 1; ring
    _ = _ := h1.symm

/-- `ln(M a^d) ≤ ln N / 11` for `a` the first coordinate of a point of `B_q`, `B < q ≤ Q₀`
(`M a^d ≤ N^{1/12+o(1)}`, PDF p. 39). -/
theorem Params.alg_X_eleventh {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    (hBq : P.B < q) (hq2 : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    log ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) ≤ log (P.N : ℝ) / 11 := by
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
  rw [log_mul (by linarith) (by positivity), log_pow]
  set U := Ups (P.N : ℝ)
  set A := Lambda23 (P.N : ℝ)
  set l := Lambda13 (P.N : ℝ)
  set n := log (P.N : ℝ)
  have hla : log (w.1 : ℝ) ≤ (1 / 6 + 1 / 1000) * A + 2 * l + 2 := by linarith
  have hlw : 0 ≤ log (w.1 : ℝ) := by linarith
  have hdla : (P.d : ℝ) * log (w.1 : ℝ) ≤ (U / 2 + 2) * ((1 / 6 + 1 / 1000) * A + 2 * l + 2) :=
    mul_le_mul hd2 hla hlw (by linarith)
  have key : (U / 2 + 2) * ((1 / 6 + 1 / 1000) * A + 2 * l + 2) =
      (1 / 12 + 1 / 2000) * n + A + U + 2 * (1 / 6 + 1 / 1000) * A + 4 * l + 4 := by
    linear_combination (-(1 / 12 + 1 / 2000) : ℝ) * e1 + (-1 : ℝ) * e2
  have hnA : 10 ^ 6 * A ≤ n := by rw [e1]; nlinarith
  have hlA : l ≤ A := by rw [e2]; nlinarith
  linarith

theorem PolyCtx.f_le_tenth (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hC : C.Hyp)
    {q : ℕ} (hBq : C.P.B < q) (hqQ : q ≤ C.P.Q0) {w : ℤ × ℤ} (hw : w ∈ C.P.Bq q) {c : C.Vec}
    (hc : c ∈ C.Bt) : ((C.f c w.1 w.2 : ℤ) : ℝ) ≤ (C.P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  obtain ⟨b1, b2, b3, b4⟩ := Params.box_facts hw
  obtain ⟨hw1, hw2⟩ := Params.Bq_nonneg hw
  obtain ⟨-, ha0, -, -⟩ := Params.a_log hP hL hBq hqQ hw
  have hab : 3 * w.2 ≤ w.1 := by
    have : 3 * (w.2 : ℝ) ≤ w.1 := by linarith
    exact_mod_cast this
  obtain ⟨-, hhi⟩ := C.f_bounds_real hC hc hw2 hab
  have h6W : (6 : ℝ) * C.P.W ≤ C.P.M := by exact_mod_cast C.six_W_le_M
  have hM3 : (3 : ℝ) ≤ C.P.M := by
    have hm := (Params.m_facts hP hL).1
    obtain ⟨hM1, -, -⟩ := Params.M_log hP hL
    have h1 : (3 : ℝ) ≤ log (C.P.M : ℝ) := by linarith
    have h2 : (C.P.M : ℝ) = exp (log (C.P.M : ℝ)) := (exp_log (by
      have := (Params.M_log hP hL).2.2; linarith)).symm
    rw [h2]; linarith [add_one_le_exp (log (C.P.M : ℝ))]
  have hW0 : (0 : ℝ) ≤ C.P.W := by positivity
  have hMa0 : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by positivity
  have hX := Params.alg_X_eleventh hP hL hBq hqQ hw
  have hMa : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ≤ exp (log (C.P.N : ℝ) / 11) := by
    rw [← exp_log hMa0]; exact exp_le_exp.2 hX
  have hF : ((C.f c w.1 w.2 : ℤ) : ℝ) ≤ 3 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) := by
    have h3 : (C.P.M : ℝ) + 15 / 2 * C.P.W + 2 ≤ 3 * C.P.M := by linarith
    calc ((C.f c w.1 w.2 : ℤ) : ℝ) ≤ ((C.P.M : ℝ) + 15 / 2 * C.P.W + 2) * (w.1 : ℝ) ^ C.d := hhi
      _ ≤ (3 * C.P.M) * (w.1 : ℝ) ^ C.d :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 3 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) := by ring
  calc ((C.f c w.1 w.2 : ℤ) : ℝ) ≤ 3 * exp (log (C.P.N : ℝ) / 11) := by linarith
    _ ≤ _ := Params.exp_le_rpow_tenth hL le_rfl

/-- `Q₀ ≤ exp (0.334 Λ_{2/3})`. -/
theorem Params.Q0_le_exp {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.Q0 : ℝ) ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) := by
  obtain ⟨h160, -, h2⟩ := Params.Q0_facts hP hL
  rw [← exp_log (show (0 : ℝ) < P.Q0 by linarith)]
  exact exp_le_exp.2 h2

theorem Params.Q0sq_le_tenth {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    ((P.Q0 * P.Q0 : ℕ) : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hnA : 10 ^ 6 * Lambda23 (P.N : ℝ) ≤ log (P.N : ℝ) := by rw [e1]; nlinarith
  have h1 := Params.Q0_le_exp hP hL
  have h0 : (0 : ℝ) ≤ P.Q0 := Nat.cast_nonneg _
  push_cast
  calc (P.Q0 : ℝ) * P.Q0 ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) *
        exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) := mul_le_mul h1 h1 h0 (exp_pos _).le
    _ = exp (2 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ))) := by rw [← exp_add]; congr 1; ring
    _ ≤ 3 * exp (2 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ))) := by
        linarith [exp_pos (2 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)))]
    _ ≤ _ := Params.exp_le_rpow_tenth hL (by linarith)

theorem Params.nrat_le_tenth {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ : ℕ}
    (hg₁ : g₁ ≤ 2 * P.G) {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) {w : ℤ × ℤ}
    (hw : w ∈ P.Bq q) :
    (((w.1 * (g₁ : ℤ) - w.2 * (g₀ : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  obtain ⟨hw1, hw2⟩ := Params.Bq_nonneg hw
  obtain ⟨-, b2, -, -⟩ := Params.box_facts hw
  have hEq := Params.Efun_lt hP hL hBq hqQ
  have hwQ : w.1 ≤ P.Q0 := by
    have : (w.1 : ℝ) ≤ P.Q0 := by
      have : (q : ℝ) ≤ P.Q0 := by exact_mod_cast hqQ
      linarith
    exact_mod_cast this
  have hq0 : (0 : ℤ) < q := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hBq
    exact_mod_cast this
  have hnum : (w.1 * (g₁ : ℤ) - w.2 * (g₀ : ℤ)) / (q : ℤ) ≤ (P.Q0 : ℤ) * (2 * P.G) := by
    have h1 : w.1 * (g₁ : ℤ) ≤ (P.Q0 : ℤ) * (2 * P.G) :=
      mul_le_mul hwQ (by exact_mod_cast hg₁) (by positivity) (by positivity)
    have h2 : 0 ≤ w.2 * (g₀ : ℤ) := mul_nonneg hw2 (by positivity)
    rcases le_or_gt 0 (w.1 * (g₁ : ℤ) - w.2 * (g₀ : ℤ)) with h | h
    · exact (Int.ediv_le_self _ h).trans (by linarith)
    · have := Int.ediv_neg_of_neg_of_pos h hq0
      have : (0 : ℤ) ≤ (P.Q0 : ℤ) * (2 * P.G) := by positivity
      linarith
  have hnumR : (((w.1 * (g₁ : ℤ) - w.2 * (g₀ : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤
      (P.Q0 : ℝ) * (2 * P.G) := by exact_mod_cast hnum
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hnA : 10 ^ 6 * Lambda23 (P.N : ℝ) ≤ log (P.N : ℝ) := by rw [e1]; nlinarith
  obtain ⟨-, hG2, hG0⟩ := Params.G_log hP hL
  have hQ := Params.Q0_le_exp hP hL
  have hGe : (P.G : ℝ) ≤ exp (3 * Lambda23 (P.N : ℝ) + 5) := by
    rw [← exp_log hG0]; exact exp_le_exp.2 hG2
  have h2e : (2 : ℝ) ≤ exp 1 := e_ge_2
  have hQ0 : (0 : ℝ) ≤ P.Q0 := Nat.cast_nonneg _
  have hprod : (P.Q0 : ℝ) * (2 * P.G) ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) *
      (exp 1 * exp (3 * Lambda23 (P.N : ℝ) + 5)) :=
    mul_le_mul hQ (mul_le_mul h2e hGe hG0.le (exp_pos _).le) (by positivity) (exp_pos _).le
  calc _ ≤ (P.Q0 : ℝ) * (2 * P.G) := hnumR
    _ ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) + (1 + (3 * Lambda23 (P.N : ℝ) + 5))) := by
        rw [exp_add, exp_add]; linarith
    _ ≤ 3 * exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) + (1 + (3 * Lambda23 (P.N : ℝ) + 5))) := by
        linarith [exp_pos ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) +
          (1 + (3 * Lambda23 (P.N : ℝ) + 5)))]
    _ ≤ _ := Params.exp_le_rpow_tenth hL (by linarith)

end IntegerFactorization
