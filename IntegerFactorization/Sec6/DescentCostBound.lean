module

public import IntegerFactorization.Sec6.DescentCostRoot
public import IntegerFactorization.Sec6.DescentCostNum
public import IntegerFactorization.Sec6.CharCostL
public import IntegerFactorization.Sec6.DescentNodeBound

@[expose] public section

/-!
# The numbers of Lemma 4.6(1) and of Steps 2 and 4 for one `DescentTree` (PDF pp. 40, 47, 49)

Step 4 (PDF p. 49): "each visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at
most `T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N`
integers in `[2, N^{1/10}]` per trial"; the rest of a node is `(ln N)^{O(1)}`. The counts of
`cst_descentTreeC` (units `V = Vu C (lg N)`, a power of `lg N`) are therefore at most
`exp(O((ln ln N)²)) (ln N)^{O(1)} L_N(1/3, 2.05) ≤ L_N(1/3, 2.1)` (time, `Factor` calls), and the
space count, `ρ_max + 1` frames of `exp(O((ln ln N)²))` units, is `≤ L_N(1/3, 0.1)`.
-/

namespace IntegerFactorization

open Real

/-- The operand bound of the count: `16 (C + 3) (lg N)²` bits. -/
def Bop (C n : ℕ) : ℕ := (C + 3) * (16 * n ^ 2)

/-- The unit of the count: `(C + 7) (B + 1)² (lg N)^C`. -/
def Vu (C n : ℕ) : ℕ := (C + 7) * (Bop C n + 1) ^ 2 * n ^ C

/-- The trial cap of the count: `⌊L_N(1/3, 2.05)⌋`. -/
noncomputable def Tmax (N : ℕ) : ℕ := ⌊L13 N 2.05⌋₊


theorem lg_le_two_log {N : ℕ} (hN : 1 ≤ N) : (lg N : ℝ) ≤ 2 * (log N + 1) := by
  have hlg := lg_le_log N hN
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  refine hlg.trans ?_
  have h2 : (0 : ℝ) < log 2 := by linarith
  have e : log (N : ℝ) / log 2 + 1 = (log N + log 2) / log 2 := by field_simp
  rw [e, div_le_iff₀ h2]
  have hl2' : log 2 < (1 : ℝ) := by have := Real.log_two_lt_d9; linarith
  nlinarith only [mul_nonneg hlN (by linarith : (0 : ℝ) ≤ 2 * log 2 - 1), h2, hl2']

open Filter in
/-- The real half: a count `n ≤ K (T+1) (Z+1) (lg N)^k` with `T ≤ L_N(1/3, a)` and
`Z ≤ exp((ln ln N)²)` is at most `L_N(1/3, a + 0.02)`, for large `N`. -/
theorem evBound (K : ℝ) (hK : 0 ≤ K) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (T Z : ℝ), 0 ≤ T → T ≤ L13 N a → 0 ≤ Z →
      Z ≤ exp (log (log (N : ℝ)) ^ 2) → (n : ℝ) ≤ K * (T + 1) * (Z + 1) * (lg N : ℝ) ^ k →
      (n : ℝ) ≤ L13 N (a + 0.02) := by
  filter_upwards [polylog_le_L13 (4 * K * 2 ^ k) k (show (0 : ℝ) < 0.01 by norm_num),
    eventually_exp_loglog_sq_le_L13 1 (show (0 : ℝ) < 0.01 by norm_num),
    eventually_const_le_L13 1 ha, eventually_gt_atTop 1] with N h1 h2 h3 hN1
  intro n T Z hT hTa hZ hZe hn
  have hN : (1 : ℕ) ≤ N := hN1.le
  have hl := lg_le_two_log hN
  have hlg0 : (0 : ℝ) ≤ lg N := Nat.cast_nonneg _
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have hlk : (lg N : ℝ) ^ k ≤ 2 ^ k * (log N + 1) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlg0 hl k
  have hT1 : T + 1 ≤ 2 * L13 N a := by linarith
  have hZ1 : Z + 1 ≤ 2 * exp (log (log (N : ℝ)) ^ 2) := by
    have : 1 ≤ exp (log (log (N : ℝ)) ^ 2) := Real.one_le_exp (sq_nonneg _)
    linarith
  have h2' : exp (log (log (N : ℝ)) ^ 2) ≤ L13 N 0.01 := by simpa using h2
  have hLa : 0 ≤ L13 N a := (exp_pos _).le
  have hE := (exp_pos (log (log (N : ℝ)) ^ 2)).le
  have hP : 0 ≤ (log N + 1) ^ k := by positivity
  calc (n : ℝ) ≤ K * (T + 1) * (Z + 1) * (lg N : ℝ) ^ k := hn
    _ ≤ K * (2 * L13 N a) * (2 * exp (log (log (N : ℝ)) ^ 2)) * (2 ^ k * (log N + 1) ^ k) := by
        gcongr
    _ = L13 N a * exp (log (log (N : ℝ)) ^ 2) * ((4 * K * 2 ^ k) * (log N + 1) ^ k) := by ring
    _ ≤ L13 N a * L13 N 0.01 * exp (0.01 * Lambda13 N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2' hLa) h1 (by positivity)
          (mul_nonneg hLa (exp_pos _).le)
    _ = L13 N (a + 0.02) := by
        unfold L13; rw [← exp_add, ← exp_add]; congr 1; ring


namespace DescCtx

theorem nodeCnt_lt_pow {L : ℕ} (hL : 2 ≤ L) (m : ℕ) : nodeCnt L m + 1 ≤ L ^ (m + 1) := by
  induction m with
  | zero => simpa [nodeCnt] using hL
  | succ m ih =>
    simp only [nodeCnt, pow_succ] at ih ⊢
    nlinarith


theorem five_le_log {X : DescCtx} (hX : X.Num) : 5 ≤ Nat.log 2 X.C.N := by
  have h1 := hX.four_le_J
  have h2 := hX.J_le
  have h3 : 6 ≤ (X.C.N).size := by
    have : 6 ≤ max 1 (X.C.N).size := by unfold lg at h2; omega
    omega
  have h4 : 32 ≤ X.C.N := by
    by_contra hc
    have : X.C.N < 2 ^ 5 := by omega
    have := Nat.size_le.2 this
    omega
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem log_le_lg' {X : DescCtx} (hX : X.Num) : Nat.log 2 X.C.N ≤ lg X.C.N := by
  have h4 : X.C.N ≠ 0 := by
    have := five_le_log hX
    intro h; rw [h] at this; simp at this
  have := Nat.log_lt_of_lt_pow h4 (Nat.lt_size_self X.C.N)
  exact (Nat.le_max_right _ _).trans' this.le

theorem Z_le {X : DescCtx} (hX : X.Num) (hd : X.C.P.descentNodes ≤ exp (X.C.P.llN ^ 2)) :
    ((Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) : ℕ) : ℝ) ≤
      exp (log (log (X.C.N : ℝ)) ^ 2) := by
  have hL := five_le_log hX
  have hJ := hX.four_le_J
  set L := Nat.log 2 X.C.N with hLd
  have h1 : L * nodeCnt L ((X.C.P.J - 2) / 2) ≤ nodeCnt L (X.C.P.J / 2) := by
    rw [show X.C.P.J / 2 = (X.C.P.J - 2) / 2 + 1 by omega]
    simp only [nodeCnt]; omega
  have h2 := nodeCnt_lt_pow (show 2 ≤ L by omega) (X.C.P.J / 2)
  have h3 : L ^ (X.C.P.J / 2 + 1) ≤ L ^ ((X.C.P.J + 1) / 2 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : L * nodeCnt L ((X.C.P.J - 2) / 2) ≤ L ^ ((X.C.P.J + 1) / 2 + 1) := by omega
  have h5 : ((L * nodeCnt L ((X.C.P.J - 2) / 2) : ℕ) : ℝ) ≤
      (L : ℝ) ^ ((X.C.P.J + 1) / 2 + 1) := by
    exact_mod_cast h4
  refine h5.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_le_logb _ _) _).trans hd)


theorem Vu_le (C : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Vu C ℓ ≤ (C + 7) * ((C + 3) * 17) ^ 2 * ℓ ^ (C + 4) := by
  unfold Vu Bop
  have h1 : (C + 3) * (16 * ℓ ^ 2) + 1 ≤ (C + 3) * 17 * ℓ ^ 2 := by
    have : 1 ≤ (C + 3) * ℓ ^ 2 := Nat.mul_pos (by omega) (by positivity)
    nlinarith
  have h2 : ((C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 ≤ ((C + 3) * 17) ^ 2 * ℓ ^ 4 := by
    calc _ ≤ ((C + 3) * 17 * ℓ ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = _ := by ring
  calc (C + 7) * ((C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 * ℓ ^ C
      ≤ (C + 7) * (((C + 3) * 17) ^ 2 * ℓ ^ 4) * ℓ ^ C :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

theorem facA_le {ℓ h : ℕ} (hℓ : 1 ≤ ℓ) (hh : h ≤ ℓ) : facA ℓ h ≤ 17 * ℓ ^ 3 := by
  unfold facA
  have h1 : (h + 1) * (h * 4) ≤ 8 * ℓ ^ 2 := by nlinarith
  have h2 : ℓ * ((h + 1) * (h * 4) + 1) ≤ ℓ * (8 * ℓ ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have h4 : ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith
  nlinarith

theorem ancA_le {ℓ h : ℕ} (hℓ : 1 ≤ ℓ) (hh : h ≤ ℓ) : ancA ℓ h ≤ 26 * ℓ ^ 3 := by
  have := facA_le hℓ hh
  unfold ancA
  have h3 : ℓ ≤ ℓ ^ 3 := by nlinarith [Nat.pow_le_pow_right hℓ (show 1 ≤ 3 by norm_num)]
  have h4 : 1 ≤ ℓ ^ 3 := Nat.one_le_pow _ _ hℓ
  omega

/-- The time unit of a node besides the trials' own count: `E_q`/`T_try` and, per trial, the two
tuned evaluations. -/
noncomputable def nodeUnitT (C ℓ : ℕ) : ℕ := EqTtry.unitTime C ℓ + 2 * Tuned.unitTime C ℓ

/-- The space unit of a frame: `E_q`/`T_try` and the tuned evaluations. -/
noncomputable def nodeUnitS (C ℓ : ℕ) : ℕ := EqTtry.unitSpace C ℓ + Tuned.unitSpace C ℓ

theorem trialA_le (prim : Primitives) {X : DescCtx} (hX : X.Num) {h : ℕ} (hh : h ≤ lg X.C.N) :
    X.trialA prim h ≤ 10 ^ 7 * lg X.C.N ^ 4 + 2 * Tuned.unitTime prim.C (lg X.C.N) := by
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have ha := ancA_le hℓ hh
  have hT := hX.Tbox_le
  have hd := hX.d_le
  unfold trialA
  set ℓ := lg X.C.N
  have h1 : h * ancA ℓ h ≤ ℓ * (26 * ℓ ^ 3) := Nat.mul_le_mul hh ha
  have h3 : ℓ ≤ ℓ ^ 3 := by nlinarith [Nat.pow_le_pow_right hℓ (show 1 ≤ 3 by norm_num)]
  have h5 : ℓ ^ 3 ≤ ℓ ^ 4 := Nat.pow_le_pow_right hℓ (by norm_num)
  have h6 : 1 ≤ ℓ ^ 3 := Nat.one_le_pow _ _ hℓ
  have h7 : ℓ * (26 * ℓ ^ 3) = 26 * ℓ ^ 4 := by ring
  show X.C.P.Tbox + 9 * X.C.d + 30 + 2 * Tuned.unitTime prim.C ℓ + h * ancA ℓ h ≤ _
  have : X.C.d = X.C.P.d := rfl
  nlinarith


theorem nodeU_le (prim : Primitives) {X : DescCtx} (hX : X.Num) (Tm : ℕ) :
    X.nodeU prim Tm ≤ (Tm + 1) * (10 ^ 7 * lg X.C.N ^ 4 + nodeUnitT prim.C (lg X.C.N)) := by
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have hJ := hX.J_le
  have hL := log_le_lg' hX
  have ht := trialA_le prim hX (h := X.C.P.J + 1) (by omega)
  unfold nodeU
  set ℓ := lg X.C.N
  set J := X.C.P.J
  have h1 : (J + 2) * ((J + 1) * 4) ≤ 4 * ℓ ^ 2 := by nlinarith
  have h2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have h3 : ℓ ^ 2 ≤ ℓ ^ 4 := Nat.pow_le_pow_right hℓ (by norm_num)
  have h4 : Tm * X.trialA prim (J + 1) ≤ Tm * (10 ^ 7 * ℓ ^ 4 + 2 * Tuned.unitTime prim.C ℓ) :=
    Nat.mul_le_mul_left _ ht
  have hnu : nodeUnitT prim.C ℓ = EqTtry.unitTime prim.C ℓ + 2 * Tuned.unitTime prim.C ℓ := rfl
  have h4' : Tm * (10 ^ 7 * ℓ ^ 4 + 2 * Tuned.unitTime prim.C ℓ) ≤
      Tm * (10 ^ 7 * ℓ ^ 4 + nodeUnitT prim.C ℓ) := Nat.mul_le_mul_left _ (by omega)
  have h4'' : Tm * (10 ^ 7 * ℓ ^ 4 + nodeUnitT prim.C ℓ) =
      Tm * (10 ^ 7 * ℓ ^ 4) + Tm * nodeUnitT prim.C ℓ := Nat.mul_add _ _ _
  have h5 : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ hℓ
  have h6 : 60 * ℓ ^ 2 ≤ 60 * ℓ ^ 4 := by omega
  have h7 : (Tm + 1) * (10 ^ 7 * ℓ ^ 4) = Tm * (10 ^ 7 * ℓ ^ 4) + 10 ^ 7 * ℓ ^ 4 := by ring
  have hU : nodeUnitT prim.C ℓ ≤ (Tm + 1) * nodeUnitT prim.C ℓ :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h8 : (Tm + 1) * (10 ^ 7 * ℓ ^ 4 + nodeUnitT prim.C ℓ) =
      (Tm + 1) * (10 ^ 7 * ℓ ^ 4) + (Tm + 1) * nodeUnitT prim.C ℓ :=
    Nat.mul_add _ _ _
  nlinarith

theorem descA_le (prim : Primitives) {X : DescCtx} (hX : X.Num) (Tm : ℕ) :
    X.descA prim Tm ≤
      (Tm + 1) * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) + 1) *
        (10 ^ 8 * lg X.C.N ^ 4 + nodeUnitT prim.C (lg X.C.N)) := by
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have hL := log_le_lg' hX
  have hU := nodeU_le prim hX Tm
  have hT := hX.Tbox_le
  have hd := hX.d_le
  unfold descA
  set ℓ := lg X.C.N
  set Z := Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) with hZ
  have hmid : Nat.log 2 X.C.N * (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) *
      X.nodeU prim Tm + 6) =
      Z * X.nodeU prim Tm + Nat.log 2 X.C.N * 6 := by rw [Nat.mul_add, hZ, mul_assoc]
  rw [hmid]
  have hdd : X.C.d = X.C.P.d := rfl
  have h1 : ℓ ≤ ℓ ^ 3 := by nlinarith [Nat.pow_le_pow_right hℓ (show 1 ≤ 3 by norm_num)]
  have h5 : ℓ ^ 3 ≤ ℓ ^ 4 := Nat.pow_le_pow_right hℓ (by norm_num)
  have h6 : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ hℓ
  have h7 : Z * X.nodeU prim Tm ≤
      Z * ((Tm + 1) * (10 ^ 7 * ℓ ^ 4 + nodeUnitT prim.C ℓ)) :=
    Nat.mul_le_mul_left _ hU
  have h7' : Z * ((Tm + 1) * (10 ^ 7 * ℓ ^ 4 + nodeUnitT prim.C ℓ)) =
      Z * ((Tm + 1) * (10 ^ 7 * ℓ ^ 4)) + Z * ((Tm + 1) * nodeUnitT prim.C ℓ) := by
    rw [Nat.mul_add, Nat.mul_add]
  have hnu : nodeUnitT prim.C ℓ = EqTtry.unitTime prim.C ℓ + 2 * Tuned.unitTime prim.C ℓ := rfl
  have h8a : X.C.P.Tbox + 9 * X.C.d + 20 ≤ 2 * 10 ^ 6 * ℓ ^ 4 := by
    have hdℓ : X.C.P.d ≤ ℓ := by omega
    have h9d : 9 * X.C.d ≤ 9 * ℓ := Nat.mul_le_mul_left _ hdℓ
    have h9ℓ : 9 * ℓ + 20 ≤ 10 ^ 6 * ℓ ^ 4 := by
      have : ℓ ≤ ℓ ^ 4 := le_trans h1 h5
      nlinarith
    nlinarith [hT, h5]
  have h8 : Tm * (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C ℓ) ≤
      Tm * (2 * 10 ^ 6 * ℓ ^ 4) + Tm * nodeUnitT prim.C ℓ := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h9 : 15 * ℓ + 42 + Nat.log 2 X.C.N * 6 ≤ 63 * ℓ ^ 4 := by nlinarith
  have hR : Z * ((Tm + 1) * (10 ^ 7 * ℓ ^ 4)) + Tm * (2 * 10 ^ 6 * ℓ ^ 4) + 63 * ℓ ^ 4 ≤
      (Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4) := by
    nlinarith [Nat.zero_le (Tm * Z * ℓ ^ 4), Nat.zero_le (Tm * ℓ ^ 4), Nat.zero_le (Z * ℓ ^ 4)]
  have hU1 : nodeUnitT prim.C ℓ ≤
      (Tm + 1) * (Z + 1) * nodeUnitT prim.C ℓ := by
    have hz1 : 1 ≤ Z + 1 := by omega
    have hz2 : 1 ≤ Tm + 1 := by omega
    calc
      nodeUnitT prim.C ℓ ≤ (Tm + 1) * nodeUnitT prim.C ℓ :=
        Nat.le_mul_of_pos_left _ hz2
      _ ≤ (Tm + 1) * ((Z + 1) * nodeUnitT prim.C ℓ) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz1)
      _ = _ := by ac_rfl
  have hU2 : Z * ((Tm + 1) * nodeUnitT prim.C ℓ) ≤
      (Tm + 1) * (Z + 1) * nodeUnitT prim.C ℓ := by
    calc
      Z * ((Tm + 1) * nodeUnitT prim.C ℓ) =
          (Tm + 1) * (Z * nodeUnitT prim.C ℓ) := by ac_rfl
      _ ≤ (Tm + 1) * ((Z + 1) * nodeUnitT prim.C ℓ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ac_rfl
  have h7'' : Z * X.nodeU prim Tm ≤
      Z * ((Tm + 1) * (10 ^ 7 * ℓ ^ 4)) + Z * ((Tm + 1) * nodeUnitT prim.C ℓ) :=
    h7.trans_eq h7'
  have hR' : (Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) =
      (Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4) +
        (Tm + 1) * (Z + 1) * nodeUnitT prim.C ℓ := by rw [Nat.mul_add]
  rw [hR']
  have hsum : nodeUnitT prim.C ℓ + Tm * nodeUnitT prim.C ℓ +
      Z * ((Tm + 1) * nodeUnitT prim.C ℓ) ≤ (Tm + 1) * (Z + 1) * nodeUnitT prim.C ℓ :=
    le_of_eq (by ring)
  have hE : EqTtry.unitTime prim.C ℓ ≤ nodeUnitT prim.C ℓ := by omega
  nlinarith [Nat.zero_le (Tm * Z * ℓ ^ 4), Nat.zero_le (Tm * ℓ ^ 4),
    Nat.zero_le (Z * ℓ ^ 4), Nat.zero_le (Tm * Z * nodeUnitT prim.C ℓ),
    Nat.zero_le (Z * nodeUnitT prim.C ℓ),
    Nat.zero_le (Tm * nodeUnitT prim.C ℓ)]

theorem descK_le {X : DescCtx} (hX : X.Num) (Tm : ℕ) :
    X.descK Tm ≤ (Tm + 1) * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) + 1) *
      (5 * lg X.C.N) := by
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have hJ := hX.J_le
  unfold descK nodeK
  set ℓ := lg X.C.N
  set Z := Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) with hZ
  have hmid : Nat.log 2 X.C.N * (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) *
      (Tm * (X.C.P.J + 3))) = Z * (Tm * (X.C.P.J + 3)) := by rw [hZ, mul_assoc]
  rw [hmid]
  have h1 : Z * (Tm * (X.C.P.J + 3)) ≤ Z * (Tm * (2 * ℓ)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hR : Tm * 2 + 1 + Z * (Tm * (2 * ℓ)) ≤ (Tm + 1) * (Z + 1) * (5 * ℓ) := by
    nlinarith [Nat.zero_le (Tm * Z * ℓ), Nat.zero_le (Tm * ℓ), Nat.zero_le (Z * ℓ)]
  omega

theorem descN_le (prim : Primitives) {X : DescCtx} (hX : X.Num) :
    X.descN prim ≤ (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) + 1) *
      (184 * lg X.C.N + nodeUnitS prim.C (lg X.C.N)) := by
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have hJ := hX.J_le
  have hL := five_le_log hX
  have hJ4 := hX.four_le_J
  unfold descN nodeFr
  set ℓ := lg X.C.N
  set L := Nat.log 2 X.C.N with hLd
  set NC := nodeCnt L ((X.C.P.J - 2) / 2) with hNC
  have hc : nodeCnt L (X.C.P.J / 2) = 1 + L * NC := by
    rw [show X.C.P.J / 2 = (X.C.P.J - 2) / 2 + 1 by omega]; rfl
  rw [hc]
  have hNC1 := one_le_nodeCnt L ((X.C.P.J - 2) / 2)
  have hNCZ : NC ≤ L * NC := Nat.le_mul_of_pos_left _ (by omega)
  set Z := L * NC with hZ
  have h1 : ((X.C.P.J - 2) / 2 + 1) * (12 * (1 + Z) + 80) ≤ ℓ * (12 * (1 + Z) + 80) :=
    Nat.mul_le_mul_right _ (by omega)
  have hm : (X.C.P.J - 2) / 2 + 1 ≤ Z := by
    have hsize : X.C.N.size = L + 1 := by
      rw [show L = Nat.log 2 X.C.N by rw [hLd]]
      apply le_antisymm
      · rw [Nat.size_le]
        exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X.C.N
      · rw [Nat.succ_le_iff]
        exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by
          intro h
          rw [hLd] at hL
          rw [h] at hL
          norm_num at hL))
    have hJℓ : X.C.P.J + 2 ≤ X.C.N.size := by
      rw [show ℓ = lg X.C.N by rfl] at hJ
      unfold lg at hJ
      omega
    have hJ' : X.C.P.J ≤ L := by
      rw [hsize] at hJℓ
      omega
    have hLZ : L ≤ Z := Nat.le_mul_of_pos_right L (by omega : 0 < NC)
    have hJ2 : (X.C.P.J - 2) / 2 + 1 ≤ X.C.P.J := by omega
    omega
  have hnS : EqTtry.unitSpace prim.C ℓ + Tuned.unitSpace prim.C ℓ = nodeUnitS prim.C ℓ := rfl
  have hUs : Tuned.unitSpace prim.C ℓ ≤ nodeUnitS prim.C ℓ := by rw [← hnS]; omega
  rw [hnS]
  have hU : ((X.C.P.J - 2) / 2 + 1) * nodeUnitS prim.C ℓ ≤
      Z * nodeUnitS prim.C ℓ := Nat.mul_le_mul_right _ hm
  have hR : (Z + 1) * (184 * ℓ + nodeUnitS prim.C ℓ) =
      (Z + 1) * (184 * ℓ) + (Z + 1) * nodeUnitS prim.C ℓ := by rw [Nat.mul_add]
  rw [hR]
  nlinarith [Nat.zero_le (Z * ℓ), Nat.zero_le (ℓ * nodeUnitS prim.C ℓ),
    Nat.zero_le (Z * nodeUnitS prim.C ℓ)]

set_option maxHeartbeats 4000000 in
/-- **The numbers**, for large `N`. -/
theorem desc_numeric (prim : Primitives) : ∃ N₁ : ℕ,
    ∀ X : DescCtx, X.C.P.Spec → N₁ ≤ X.C.N → X.Num →
    ((X.descA prim (Tmax X.C.N) * Vu prim.C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 2.1 ∧
    ((X.descK (Tmax X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 2.1 ∧
    ((X.descN prim * Vu prim.C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 0.1 ∧
    (((4 * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)) + 10) *
      Vu prim.C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 0.1 := by
  obtain ⟨N₀, h₀⟩ := descentNodes_le_exp
  set KC : ℕ := (prim.C + 7) * ((prim.C + 3) * 17) ^ 2 with hKC
  have hKC0 : (0 : ℝ) ≤ KC := Nat.cast_nonneg _
  have e1 := evBound (((10 ^ 8 + (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2) * KC : ℕ) : ℝ)
    (Nat.cast_nonneg _) (prim.C + 10) (a := 2.05) (by norm_num)
  have e2 := evBound ((5 : ℕ) : ℝ) (Nat.cast_nonneg _) 1 (a := 2.05) (by norm_num)
  have e3 := evBound (((184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2) * KC : ℕ) : ℝ)
    (Nat.cast_nonneg _) (prim.C + 8) (a := 0.05) (by norm_num)
  have e4 := evBound ((10 * KC : ℕ) : ℝ) (Nat.cast_nonneg _) (prim.C + 4) (a := 0.05) (by norm_num)
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and
    eventually_Lambda13_nonneg))))
  refine ⟨max N₀ N₂, fun X hS hN hX => ?_⟩
  obtain ⟨f1, f2, f3, f4, hΛ⟩ := h₂ X.C.N (le_trans (le_max_right _ _) hN)
  have hd := h₀ X.C.P hS (le_trans (le_max_left _ _) hN)
  have hZ := Z_le hX hd
  have hℓ : 1 ≤ lg X.C.N := Nat.le_max_left _ _
  have hV := Vu_le prim.C hℓ
  set Z := Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) with hZd
  set ℓ := lg X.C.N with hℓd
  set Tm := Tmax X.C.N with hTm
  have hT : (Tm : ℝ) ≤ L13 X.C.N 2.05 := Nat.floor_le (exp_pos _).le
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hmono : ∀ {a b : ℝ}, a ≤ b → L13 X.C.N a ≤ L13 X.C.N b :=
    fun hab => L13_mono_of_nonneg hΛ hab
  have hVr : (Vu prim.C ℓ : ℝ) ≤ KC * (ℓ : ℝ) ^ (prim.C + 4) := by exact_mod_cast hV
  have hVn : 0 ≤ (Vu prim.C ℓ : ℝ) := Nat.cast_nonneg _
  have hB2 : ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 ≤ ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 := by
    have h1 : (prim.C + 3) * (16 * ℓ ^ 2) + 1 ≤ (prim.C + 3) * 17 * ℓ ^ 2 := by
      have : 1 ≤ (prim.C + 3) * ℓ ^ 2 := Nat.mul_pos (by omega) (by positivity)
      nlinarith
    calc _ ≤ ((prim.C + 3) * 17 * ℓ ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = _ := by ring
  have hℓ1 : ℓ ≤ ℓ ^ 6 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 6 := Nat.pow_le_pow_right hℓ (by norm_num)
  have hℓ5 : ℓ ^ 5 ≤ ℓ ^ 6 := Nat.pow_le_pow_right hℓ (by norm_num)
  have hUTe : EqTtry.unitTime prim.C ℓ ≤ 1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 5 := by
    unfold EqTtry.unitTime
    have h80 : 800 * (ℓ + 1) ≤ 1600 * ℓ := by nlinarith
    calc
      800 * (ℓ + 1) * (2 ^ 64 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2) =
          (800 * (ℓ + 1)) * (2 ^ 64 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2) := by ac_rfl
      _ ≤ (1600 * ℓ) * (2 ^ 64 * (((prim.C + 3) * 17) ^ 2 * ℓ ^ 4)) :=
        Nat.mul_le_mul h80 (Nat.mul_le_mul_left _ hB2)
      _ = 1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * (ℓ * ℓ ^ 4) := by ac_rfl
      _ = 1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 5 := by
        rw [show ℓ * ℓ ^ 4 = ℓ ^ 5 by
          rw [show ℓ ^ 5 = ℓ ^ 4 * ℓ by
            rw [show 5 = 4 + 1 by norm_num, pow_succ]]
          ac_rfl]
  have hUTt : Tuned.unitTime prim.C ℓ ≤ 2 ^ 76 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := by
    unfold Tuned.unitTime
    have hl2 : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    calc
      2 ^ 74 * (ℓ + 1) ^ 2 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 =
          2 ^ 74 * ((ℓ + 1) ^ 2 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2) := by ac_rfl
      _ ≤ 2 ^ 74 * ((4 * ℓ ^ 2) * (((prim.C + 3) * 17) ^ 2 * ℓ ^ 4)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hl2 hB2)
      _ = 2 ^ 76 * ((prim.C + 3) * 17) ^ 2 * (ℓ ^ 2 * ℓ ^ 4) := by ring
      _ = 2 ^ 76 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := by rw [← pow_add]
  have hUT : nodeUnitT prim.C ℓ ≤ (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := by
    unfold nodeUnitT
    have h1 : 1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 5 ≤
        1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := Nat.mul_le_mul_left _ hℓ5
    have h2 : 2 * (2 ^ 76 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6) =
        2 ^ 77 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := by ring
    have h3 : (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 =
        1600 * 2 ^ 64 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 +
          2 ^ 77 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6 := by ring
    omega
  have hUSe : EqTtry.unitSpace prim.C ℓ ≤ 85 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 := by
    unfold EqTtry.unitSpace EqTtry.operandE
    calc
      85 * (2 ^ 30 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2) =
          85 * 2 ^ 30 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 := by ac_rfl
      _ ≤ 85 * 2 ^ 30 * (((prim.C + 3) * 17) ^ 2 * ℓ ^ 4) := Nat.mul_le_mul_left _ hB2
      _ = _ := by ac_rfl
  have hUSt : Tuned.unitSpace prim.C ℓ ≤ 100 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 := by
    unfold Tuned.unitSpace EqTtry.operandE
    calc
      100 * (2 ^ 30 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2) =
          100 * 2 ^ 30 * ((prim.C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 := by ac_rfl
      _ ≤ 100 * 2 ^ 30 * (((prim.C + 3) * 17) ^ 2 * ℓ ^ 4) := Nat.mul_le_mul_left _ hB2
      _ = _ := by ac_rfl
  have hUS : nodeUnitS prim.C ℓ ≤ 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 := by
    unfold nodeUnitS
    have h3 : 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 =
        85 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 +
          100 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4 := by ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn := Nat.mul_le_mul (descA_le prim hX Tm) hV
    rw [← hℓd, ← hZd, ← hKC] at hn
    refine (hmono (show (2.05 + 0.02 : ℝ) ≤ 2.1 by norm_num)).trans' (f1 _ _ _ (Nat.cast_nonneg _)
      hT hZ0 hZ ?_)
    have hn' : ((X.descA prim Tm * Vu prim.C ℓ : ℕ) : ℝ) ≤
        ((((Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) *
          (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ)) := by exact_mod_cast hn
    refine hn'.trans ?_
    have hA : (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) * (KC * ℓ ^ (prim.C + 4)) ≤
        (10 ^ 8 + (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2) * KC * ℓ ^ (prim.C + 10) := by
      have hp1 : ℓ ^ 4 * ℓ ^ (prim.C + 4) = ℓ ^ (prim.C + 8) := by
        rw [← pow_add]
        congr 1
        omega
      have hp2 : ℓ ^ 6 * ℓ ^ (prim.C + 4) = ℓ ^ (prim.C + 10) := by
        rw [← pow_add]
        congr 1
        omega
      have hp3 : ℓ ^ (prim.C + 8) ≤ ℓ ^ (prim.C + 10) := Nat.pow_le_pow_right hℓ (by omega)
      have hp1' : ℓ ^ (prim.C + 4) * ℓ ^ 4 = ℓ ^ (prim.C + 8) := by
        simpa [mul_comm] using hp1
      have hp2' : ℓ ^ (prim.C + 4) * ℓ ^ 6 = ℓ ^ (prim.C + 10) := by
        simpa [mul_comm] using hp2
      calc
        (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) * (KC * ℓ ^ (prim.C + 4)) =
            ℓ ^ (prim.C + 4) * (KC * (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ)) := by ac_rfl
        _ = ℓ ^ (prim.C + 4) * (KC * (10 ^ 8 * ℓ ^ 4)) +
            ℓ ^ (prim.C + 4) * (KC * nodeUnitT prim.C ℓ) := by rw [Nat.mul_add, Nat.mul_add]
        _ ≤ ℓ ^ (prim.C + 8) * (KC * 10 ^ 8) + ℓ ^ (prim.C + 10) * (KC *
            ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := by
          have h1 : ℓ ^ (prim.C + 4) * (KC * (10 ^ 8 * ℓ ^ 4)) ≤
              ℓ ^ (prim.C + 8) * (KC * 10 ^ 8) := by
            rw [show ℓ ^ (prim.C + 4) * (KC * (10 ^ 8 * ℓ ^ 4)) =
                ℓ ^ (prim.C + 4) * ℓ ^ 4 * (KC * 10 ^ 8) by ac_rfl]
            rw [hp1']
          have h2 : ℓ ^ (prim.C + 4) * (KC * nodeUnitT prim.C ℓ) ≤
              ℓ ^ (prim.C + 10) * (KC * ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := by
            rw [show ℓ ^ (prim.C + 4) * (KC * nodeUnitT prim.C ℓ) =
                ℓ ^ (prim.C + 4) * KC * nodeUnitT prim.C ℓ by ac_rfl]
            calc
              ℓ ^ (prim.C + 4) * KC * nodeUnitT prim.C ℓ ≤
                  ℓ ^ (prim.C + 4) * KC *
                    ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 6) :=
                Nat.mul_le_mul_left (ℓ ^ (prim.C + 4) * KC) hUT
              _ = ℓ ^ (prim.C + 4) * ℓ ^ 6 *
                  (KC * ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := by
                ac_rfl
              _ = ℓ ^ (prim.C + 10) *
                  (KC * ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := by
                rw [hp2']
          exact Nat.add_le_add h1 h2
        _ ≤ ℓ ^ (prim.C + 10) * (KC * 10 ^ 8) + ℓ ^ (prim.C + 10) * (KC *
            ((1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := Nat.add_le_add
          (Nat.mul_le_mul_right (KC * 10 ^ 8) hp3) le_rfl
        _ = ℓ ^ (prim.C + 10) *
            (KC * (10 ^ 8 + (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2)) := by
          ring_nf
        _ = (10 ^ 8 + (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2) * KC *
            ℓ ^ (prim.C + 10) := by ac_rfl

    have hA' : (((Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) *
        (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) ≤
        ((10 ^ 8 + (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2) * KC : ℕ) * (Tm + 1) *
          (Z + 1) * (lg X.C.N : ℝ) ^ (prim.C + 10) := by
      rw [← hℓd]
      have hA''' : (((Tm + 1) * (Z + 1) * (10 ^ 8 * ℓ ^ 4 + nodeUnitT prim.C ℓ) *
          (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) ≤
          (((Tm + 1) * (Z + 1) * (((10 ^ 8 +
            (1600 * 2 ^ 64 + 2 ^ 77) * ((prim.C + 3) * 17) ^ 2) * KC *
            ℓ ^ (prim.C + 10))) : ℕ) : ℝ) := by
        exact_mod_cast (by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left ((Tm + 1) * (Z + 1)) hA)
      refine hA'''.trans ?_
      push_cast
      exact le_of_eq (by ac_rfl)
    exact hA'
  · have hn := descK_le hX Tm
    refine (hmono (show (2.05 + 0.02 : ℝ) ≤ 2.1 by norm_num)).trans' (f2 _ _ _ (Nat.cast_nonneg _)
      hT hZ0 hZ ?_)
    have hn' : ((X.descK Tm : ℕ) : ℝ) ≤ (((Tm + 1) * (Z + 1) * (5 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hn
    refine hn'.trans (le_of_eq ?_)
    push_cast; ring
  · have hn := Nat.mul_le_mul (descN_le prim hX) hV
    rw [← hℓd, ← hZd, ← hKC] at hn
    refine (hmono (show (0.05 + 0.02 : ℝ) ≤ 0.1 by norm_num)).trans' (f3 _ 0 _ le_rfl
      (exp_pos _).le hZ0 hZ ?_)
    have hn' : ((X.descN prim * Vu prim.C ℓ : ℕ) : ℝ) ≤
        ((((Z + 1) * (184 * ℓ + nodeUnitS prim.C ℓ) : ℕ) *
          (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) := by
      exact_mod_cast hn
    refine hn'.trans ?_
    have hA : (184 * ℓ + nodeUnitS prim.C ℓ) * (KC * ℓ ^ (prim.C + 4)) ≤
        (184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2) * KC * ℓ ^ (prim.C + 8) := by
      have hp1 : ℓ * ℓ ^ (prim.C + 4) = ℓ ^ (prim.C + 5) := by
        rw [show ℓ ^ (prim.C + 5) = ℓ ^ (prim.C + 4) * ℓ by
          rw [show prim.C + 5 = prim.C + 4 + 1 by omega, pow_succ]]
        ac_rfl
      have hp2 : ℓ ^ 4 * ℓ ^ (prim.C + 4) = ℓ ^ (prim.C + 8) := by
        rw [← pow_add]
        congr 1
        omega
      have hp3 : ℓ ^ (prim.C + 5) ≤ ℓ ^ (prim.C + 8) := Nat.pow_le_pow_right hℓ (by omega)
      have hp2' : ℓ ^ (prim.C + 4) * ℓ ^ 4 = ℓ ^ (prim.C + 8) := by
        simpa [mul_comm] using hp2
      calc
        (184 * ℓ + nodeUnitS prim.C ℓ) * (KC * ℓ ^ (prim.C + 4)) =
            ℓ ^ (prim.C + 4) * (KC * (184 * ℓ + nodeUnitS prim.C ℓ)) := by ac_rfl
        _ = ℓ ^ (prim.C + 4) * (KC * (184 * ℓ)) +
            ℓ ^ (prim.C + 4) * (KC * nodeUnitS prim.C ℓ) := by
          rw [Nat.mul_add, Nat.mul_add]
        _ ≤ ℓ ^ (prim.C + 8) * (KC * 184) + ℓ ^ (prim.C + 8) * (KC *
            (185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2)) := by
          have h1 : ℓ ^ (prim.C + 4) * (KC * (184 * ℓ)) ≤ ℓ ^ (prim.C + 8) * (KC * 184) := by
            rw [show ℓ ^ (prim.C + 4) * (KC * (184 * ℓ)) =
                ℓ ^ (prim.C + 4) * ℓ * (KC * 184) by ac_rfl]
            rw [show ℓ ^ (prim.C + 4) * ℓ = ℓ ^ (prim.C + 5) by
              rw [mul_comm, hp1]]
            exact Nat.mul_le_mul_right (KC * 184) hp3
          have h2 : ℓ ^ (prim.C + 4) * (KC * nodeUnitS prim.C ℓ) ≤
              ℓ ^ (prim.C + 8) * (KC * (185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2)) := by
            rw [show ℓ ^ (prim.C + 4) * (KC * nodeUnitS prim.C ℓ) =
                ℓ ^ (prim.C + 4) * KC * nodeUnitS prim.C ℓ by ac_rfl]
            calc
              ℓ ^ (prim.C + 4) * KC * nodeUnitS prim.C ℓ ≤
                  ℓ ^ (prim.C + 4) * KC * (185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2 * ℓ ^ 4) :=
                Nat.mul_le_mul_left (ℓ ^ (prim.C + 4) * KC) hUS
              _ = ℓ ^ (prim.C + 4) * ℓ ^ 4 * (KC * (185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2)) := by
                ac_rfl
              _ = ℓ ^ (prim.C + 8) * (KC * (185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2)) := by
                rw [hp2']
          exact Nat.add_le_add h1 h2
        _ = ℓ ^ (prim.C + 8) * (KC * (184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2)) := by
          ring_nf
        _ = (184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2) * KC * ℓ ^ (prim.C + 8) := by ac_rfl

    have hA' : ((((Z + 1) * (184 * ℓ + nodeUnitS prim.C ℓ) : ℕ) *
        (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) ≤
        ((184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2) * KC : ℕ) * (0 + 1) * (Z + 1) *
          (lg X.C.N : ℝ) ^ (prim.C + 8) := by
      rw [← hℓd]
      have hA''' : ((((Z + 1) * (184 * ℓ + nodeUnitS prim.C ℓ) : ℕ) *
          (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) ≤
          (((Z + 1) * (((184 + 185 * 2 ^ 30 * ((prim.C + 3) * 17) ^ 2) * KC *
            ℓ ^ (prim.C + 8))) : ℕ) : ℝ) := by
        exact_mod_cast (by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (Z + 1) hA)
      refine hA'''.trans ?_
      push_cast
      norm_num
      exact le_of_eq (by ac_rfl)
    exact hA'
  · have hn : (4 * Z + 10) * Vu prim.C ℓ ≤ (10 * (Z + 1)) * (KC * ℓ ^ (prim.C + 4)) :=
      Nat.mul_le_mul (by omega) hV
    refine (hmono (show (0.05 + 0.02 : ℝ) ≤ 0.1 by norm_num)).trans' (f4 _ 0 _ le_rfl
      (exp_pos _).le hZ0 hZ ?_)
    have hn' : (((4 * Z + 10) * Vu prim.C ℓ : ℕ) : ℝ) ≤ (((10 * (Z + 1)) *
        (KC * ℓ ^ (prim.C + 4)) : ℕ) : ℝ) := by exact_mod_cast hn
    refine hn'.trans (le_of_eq ?_)
    push_cast; ring


end DescCtx

end IntegerFactorization
