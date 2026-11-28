import IntegerFactorization.Sec6.DescentLawRec
import IntegerFactorization.Sec6.TreeInvBase
import IntegerFactorization.Sec6.DescentTraceBound

/-!
# Numeric ingredients of the closeness bound (program-semantics work, Sec. 6)

The pieces of `capData_numeric` (Sec6/DescentLawProg.lean): the number of children of an accepted
trial (at most `⌊log₂ N⌋ ≤ 2 ln N`), the trial counts `T_try` (at most `N²`), and the arithmetic
`Tm · 2δ + Km · err(J) ≤ exp(-(ln N)²)`.
-/

namespace IntegerFactorization

open Real Polynomial

/-- The cap error per elementary draw: `exp(-6 (ln N)²)`. -/
noncomputable def capDelta (N : ℕ) : ℝ := exp (-6 * log N ^ 2)

/-- `2^k ≤ N` gives `k ≤ 2 ln N`. -/
theorem le_two_log_of_two_pow_le {k N : ℕ} (hN : 1 ≤ N) (h : 2 ^ k ≤ N) :
    (k : ℝ) ≤ 2 * log N := by
  have h1 : ((2 : ℝ) ^ k) ≤ N := by exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := half_lt_log2
  have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith only [h2, h3, h4]

theorem natLog_le_two_log {N : ℕ} (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) ≤ 2 * log N :=
  le_two_log_of_two_pow_le hN (Nat.pow_log_le_self 2 (by omega))

namespace DescCtx

variable (X : DescCtx)

theorem kidsOf_length_le {ι : Side} {q j : ℕ} {w : ℤ × ℤ} (h1 : 1 ≤ X.fs ι w / q)
    (h2 : X.fs ι w / q ≤ (X.C.P.sqrtHalf : ℤ)) (h3 : 1 ≤ X.fs ι.other w)
    (h4 : X.fs ι.other w ≤ (X.C.P.sqrtHalf : ℤ)) :
    (X.kidsOf ι q j w).length ≤ Nat.log 2 X.C.P.N := by
  unfold kidsOf
  rw [List.length_append, List.length_map, List.length_map]
  rw [X.Cside_self, X.Cside_other]
  have e1 : (X.fs ι w / q).natAbs ≤ X.C.P.sqrtHalf := by
    generalize X.fs ι w / (q : ℤ) = A at h1 h2
    omega
  have e2 : (X.fs ι.other w).natAbs ≤ X.C.P.sqrtHalf := by
    generalize X.fs ι.other w = A at h3 h4
    omega
  exact children_count_le (N := X.C.P.N) h1 h3 ((Nat.mul_le_mul e1 e2).trans (sqrtHalf_mul_le _))
    _ _ _ _

/-- An accepted node trial has all four child-count bounds. -/
theorem nodeTrial_cs (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All (TAcc fun w =>
      1 ≤ X.fs ι w / q ∧ X.fs ι w / q ≤ (X.C.P.sqrtHalf : ℤ) ∧ 1 ≤ X.fs ι.other w ∧
        X.fs ι.other w ≤ (X.C.P.sqrtHalf : ℤ)) := by
  classical
  unfold nodeTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure trivial) fun _ => ?_
  refine Dist.all_bind_uniform fun w hw => ?_
  split_ifs
  all_goals first
    | exact Dist.all_pure trivial
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · trivial
  · assumption

/-- An accepted root trial has a bounded `n_alg`. -/
theorem rootTrial_cs (q₀ : ℕ) :
    (X.rootTrial q₀).All (TAcc fun x : (ℤ × ℤ) × ℤ =>
      1 ≤ X.fs .one x.1 ∧ X.fs .one x.1 ≤ (X.C.P.sqrtHalf : ℤ)) := by
  classical
  unfold rootTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure trivial) fun _ => ?_
  refine Dist.all_bind_uniform fun w hw => ?_
  split_ifs
  all_goals first
    | exact Dist.all_pure trivial
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · trivial
  · show _ ∧ _
    tauto

end DescCtx

theorem eventually_polylog_le :
    ∀ᶠ N : ℕ in Filter.atTop, 40 * (log (N : ℝ) + 2) ^ 3 ≤ N := by
  have h := (isLittleO_pow_log_id_atTop (n := 3)).bound (show (0 : ℝ) < 1 / 320 by norm_num)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h', eventually_log_ge 2] with N hN hL
  simp only [id, Real.norm_eq_abs] at hN
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)] at hN
  have h2 : (log (N : ℝ) + 2) ^ 3 ≤ (2 * log (N : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hL]) 3
  nlinarith only [hN, h2]

/-- The trial counts are at most `N²`. -/
theorem Ttry_le_sq {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hpoly : 40 * (log (P.N : ℝ) + 2) ^ 3 ≤ P.N) {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0)
    {κ : ℝ} (hκ : κ = 2 ∨ κ = 2.75) : ((P.Ttry q κ : ℕ) : ℝ) ≤ (P.N : ℝ) ^ 2 := by
  have hW := (hP.Ttry_win q hBq hqQ κ hκ).2
  have hW' : (P.Ttry q κ : ℝ) ≤ 2 * (P.TtryLo q κ : ℝ) := by exact_mod_cast hW
  have hlam := hL.lam
  have hΛ : (0 : ℝ) ≤ P.Λ13h := by
    have := (abs_le.1 hP.Λ13h_near).1
    linarith only [this, hlam]
  have hκ0 : 0 ≤ κ := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have hexp : 1 ≤ exp (κ * P.Λ13h) := Real.one_le_exp (mul_nonneg hκ0 hΛ)
  have hL13 : 1 ≤ L13 P.N 6.9 := Real.one_le_exp (mul_nonneg (by norm_num)
    (by linarith only [hlam]))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqN : (q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans Params.Q0_le_N
  have hE := Params.E_le hP hL hBq hqQ
  have hE1 : (P.Efun q : ℝ) ≤ q := hE.trans (div_le_self hq0.le hL13)
  have hE0 : (0 : ℝ) ≤ P.Efun q := Nat.cast_nonneg _
  have hK1 : (P.Efun q : ℝ) ^ 2 / (31 * q) ≤ q / 31 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hE1, hE0, hq0]
  have hKc : ((⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℕ) : ℝ) ≤ 2 * P.N := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) by positivity)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hN1 : (1 : ℝ) ≤ P.N := hq1.trans hqN
    linarith only [this, hK1, hqN, hN1]
  have hKc0 : (0 : ℝ) ≤ (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℕ) := Nat.cast_nonneg _
  have hL1 : (P.L1h : ℝ) + 1 ≤ log P.N + 2 := by
    have := (abs_le.1 hP.L1h_near).2
    linarith only [this]
  have hL10 : (0 : ℝ) ≤ (P.L1h : ℝ) + 1 := by
    have := (abs_le.1 hP.L1h_near).1
    linarith only [this, hL.logN]
  have hLo : (P.TtryLo q κ : ℝ) ≤ 8 * ((P.L1h : ℝ) + 1) ^ 3 *
      (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 * ((P.L1h : ℝ) + 1) ^ 3 *
      (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * P.Λ13h) by positivity)
    have h2 : 8 * ((P.L1h : ℝ) + 1) ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) /
        exp (κ * P.Λ13h) ≤ 8 * ((P.L1h : ℝ) + 1) ^ 3 *
        (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) :=
      div_le_self (by positivity) hexp
    unfold Params.TtryLo
    linarith only [h1, h2]
  have hcube : ((P.L1h : ℝ) + 1) ^ 3 ≤ (log P.N + 2) ^ 3 := pow_le_pow_left₀ hL10 hL1 3
  have hbig : 8 ≤ (log (P.N : ℝ) + 2) ^ 3 * P.N := by
    have h1 : (4 : ℝ) ≤ P.N := by exact_mod_cast hP.four_le_N
    have h2 : (2 : ℝ) ≤ log P.N := by linarith only [hL.logN]
    have : (8 : ℝ) ≤ (log P.N + 2) ^ 3 :=
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 3
    nlinarith only [this, h1]
  have hN0 : (0 : ℝ) ≤ P.N := Nat.cast_nonneg _
  calc (P.Ttry q κ : ℝ) ≤ 2 * (P.TtryLo q κ : ℝ) := hW'
    _ ≤ 2 * (8 * (log P.N + 2) ^ 3 * (2 * P.N) + 1) := by
      refine mul_le_mul_of_nonneg_left (hLo.trans ?_) (by norm_num)
      have := mul_le_mul hcube hKc hKc0 (by positivity)
      nlinarith only [this]
    _ ≤ 40 * (log P.N + 2) ^ 3 * P.N := by nlinarith only [hbig]
    _ ≤ P.N * P.N := mul_le_mul_of_nonneg_right hpoly hN0
    _ = (P.N : ℝ) ^ 2 := by ring

/-- The recursion `capErr` is at most `Tm · 2δ · (Km + 1)^f`. -/
theorem capErr_le_pow {Tm Km δ : ℝ} (hT : 0 ≤ Tm) (hK : 0 ≤ Km) (hδ : 0 ≤ δ) :
    ∀ f, capErr Tm Km δ f ≤ Tm * (2 * δ) * (Km + 1) ^ f
  | 0 => by simp only [capErr, pow_zero, mul_one]; exact mul_nonneg hT (by linarith only [hδ])
  | f + 1 => by
    have ih := capErr_le_pow hT hK hδ f
    have ha : 0 ≤ Tm * (2 * δ) := mul_nonneg hT (by linarith only [hδ])
    have h1 : (1 : ℝ) ≤ (Km + 1) ^ f := one_le_pow₀ (by linarith only [hK])
    simp only [capErr]
    calc Tm * (2 * δ) + Km * capErr Tm Km δ f
        ≤ Tm * (2 * δ) * 1 + Km * (Tm * (2 * δ) * (Km + 1) ^ f) := by
          rw [mul_one]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hK)
      _ ≤ Tm * (2 * δ) * (Km + 1) ^ f + Km * (Tm * (2 * δ) * (Km + 1) ^ f) := by
          have := mul_le_mul_of_nonneg_left h1 ha
          linarith only [this]
      _ = Tm * (2 * δ) * (Km + 1) ^ (f + 1) := by ring

/-- The total error is at most `Tm · 2δ · (Km + 1)^{J+1}`. -/
theorem total_le_pow {Tm Km δ : ℝ} (hT : 0 ≤ Tm) (hK : 0 ≤ Km) (hδ : 0 ≤ δ) (J : ℕ) :
    Tm * (2 * δ) + Km * capErr Tm Km δ J ≤ Tm * (2 * δ) * (Km + 1) ^ (J + 1) := by
  have ha : 0 ≤ Tm * (2 * δ) := mul_nonneg hT (by linarith only [hδ])
  have h1 : (1 : ℝ) ≤ (Km + 1) ^ J := one_le_pow₀ (by linarith only [hK])
  have h2 := mul_le_mul_of_nonneg_left (capErr_le_pow hT hK hδ J) hK
  calc Tm * (2 * δ) + Km * capErr Tm Km δ J
      ≤ Tm * (2 * δ) * 1 + Km * (Tm * (2 * δ) * (Km + 1) ^ J) := by
        rw [mul_one]; exact add_le_add le_rfl h2
    _ ≤ Tm * (2 * δ) * (Km + 1) ^ J + Km * (Tm * (2 * δ) * (Km + 1) ^ J) := by
        have := mul_le_mul_of_nonneg_left h1 ha
        linarith only [this]
    _ = Tm * (2 * δ) * (Km + 1) ^ (J + 1) := by ring

/-- **The arithmetic.** With `Tm = N²`, `Km = 2 ln N`, `δ = exp(-6 (ln N)²)`, `J ≤ 1.2 ln ln N`. -/
theorem total_small {N J : ℕ} (hL : 10 ^ 4 ≤ log (N : ℝ)) (hJ : (J : ℝ) ≤ 1.2 * log (log N)) :
    (N : ℝ) ^ 2 * (2 * capDelta N) + 2 * log N * capErr ((N : ℝ) ^ 2) (2 * log N) (capDelta N) J
      ≤ descentCapLoss N := by
  set L := log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith only [hL]
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [hLdef, this, Real.log_zero] at hL0
    exact lt_irrefl _ hL0
  have hδ : 0 ≤ capDelta N := (exp_pos _).le
  refine (total_le_pow (sq_nonneg _) (by linarith only [hL0]) hδ J).trans ?_
  set t := log L with ht
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith only [hL])
  have htL : t ≤ L := by linarith only [Real.log_le_sub_one_of_pos hL0]
  have hN2 : (N : ℝ) ^ 2 = exp (2 * L) := by
    rw [hLdef, show 2 * log (N : ℝ) = ((2 : ℕ) : ℝ) * log N by norm_num, Real.exp_nat_mul,
      Real.exp_log hN0]
  have hKm : 2 * L + 1 ≤ L ^ 2 := by nlinarith only [hL]
  have hL2 : L ^ 2 = exp (2 * t) := by
    rw [show 2 * t = ((2 : ℕ) : ℝ) * t by norm_num, Real.exp_nat_mul, ht, Real.exp_log hL0]
  have hpow : (2 * L + 1) ^ (J + 1) ≤ exp (((J + 1 : ℕ) : ℝ) * (2 * t)) := by
    calc (2 * L + 1) ^ (J + 1) ≤ (L ^ 2) ^ (J + 1) :=
        pow_le_pow_left₀ (by linarith only [hL0]) hKm _
      _ = _ := by rw [hL2, ← Real.exp_nat_mul]
  have hJ' : ((J + 1 : ℕ) : ℝ) * (2 * t) ≤ 2.4 * L ^ 2 + 2 * L := by
    push_cast
    nlinarith only [hJ, ht0, htL, hL0]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hδe : capDelta N = exp (-6 * L ^ 2) := rfl
  calc (N : ℝ) ^ 2 * (2 * capDelta N) * (2 * L + 1) ^ (J + 1)
      ≤ exp (2 * L) * (exp 1 * exp (-6 * L ^ 2)) * exp (2.4 * L ^ 2 + 2 * L) := by
        rw [hN2, hδe]
        gcongr
        exact hpow.trans (Real.exp_le_exp.2 hJ')
    _ = exp (1 + (2 * L + (-6 * L ^ 2) + (2.4 * L ^ 2 + 2 * L))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ descentCapLoss N := by
        unfold descentCapLoss
        refine Real.exp_le_exp.2 ?_
        nlinarith only [hL]

end IntegerFactorization
