import IntegerFactorization.ParamsComp.ExpFx
import IntegerFactorization.Params.Exists

/-!
# Lemma 2.8(0): the ideal parameter record

`idealParams N` is the record that the programs of `ParamsComp.lean` compute: the same three stages
as `Params.stage3` (Params/Exists.lean), but with the exact reals replaced by the fixed-point
integer functions of `ParamsComp/Prim.lean`. `idealParams_spec` shows `(idealParams N).Spec`.
-/

namespace IntegerFactorization.ParamsComp

open Real

/-- `⌊r^{1/3}⌋`. -/
def icbrt (n : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ 3 ≤ n) n

/-- Number of fractional bits of `Lfx`/`LLfx`: `64 + 2·size(size N)` (size = bit length).
Changed (2026-11) from the fixed `64`: the cube roots `Λ_{2/3}`, `Λ_{1/3}`, `Υ` amplify the
absolute error `2^{-g}` of `ln̂ N` by a factor `≲ (ln N)²`, so the guard bits grow with
`log log N` (still `O(log log N)` bits, polylog in `N`). -/
def gd (N : ℕ) : ℕ := 64 + 2 * Nat.size (Nat.size N)

/-- `2^g ln N` with `g = gd N`. -/
def Lfx (N : ℕ) : ℕ := (lnA (gd N) N 1).toNat

/-- `2^g ln ln N` with `g = gd N`. -/
def LLfx (N : ℕ) : ℕ := (lnA (gd N) (Lfx N) (2 ^ gd N)).toNat

/-- Round a scale-`2^g` integer down to `2^{-30} ℤ` (`g ≥ 30`). -/
def r30 (g X : ℕ) : ℚ := ((X / 2 ^ (g - 30) : ℕ) : ℚ) / 2 ^ 30

/-- Stage 1 (scalars and `ln̂`), cf. `Params.stage1`. -/
def stage1 (N : ℕ) : Params :=
  let g := gd N
  let X := Lfx N
  let Y := LLfx N
  let L1h := r30 g X
  let L2h := r30 g Y
  let Λ13h := r30 g (icbrt (X * Y ^ 2))
  let Λ23h := r30 g (icbrt (X ^ 2 * Y))
  let Plog : ℕ := ⌈60 * L2h ^ 2 + 40⌉₊
  let L1qh : ℚ := (Nat.sqrt (Nat.sqrt ((X / 2 ^ (g - 30)) * 2 ^ 90)) : ℚ) / 2 ^ 30
  { N := N, L1h := L1h, L2h := L2h, Λ13h := Λ13h, Λ23h := Λ23h,
    Υh := r30 g (icbrt (X * 2 ^ (3 * g) / Y))
    L1qh := L1qh
    κ0h := (lnA (Plog - 1) 2 1 : ℚ) / 2 ^ Plog
    lnh := fun x => (lnA Plog x.num.natAbs x.den : ℚ) / 2 ^ Plog
    B := mulExpQ Plog 1 (18 * Λ13h)
    G := mulExpQ Plog 1 (3 * Λ23h)
    Mpre := mulExpQ Plog 1 (8 * Λ23h)
    Kξ := mulExpQ Plog 1 (30 * L2h ^ 2)
    Wcut := 0, Yfun := fun _ => 0, ygrid := fun _ _ => 0, Efun := fun _ => 0
    Sskew := mulExpQ Plog 1 (Λ13h / 2)
    Mbins := mulExpQ Plog 1 (19 / 100 * Λ13h)
    Mwed := mulExpQ Plog 1 (45 * L2h ^ 2)
    H0 := mulExpQ Plog 1 (21 / 5 * Λ13h)
    K0 := mulExpQ Plog 1 (160 * L2h ^ 2)
    Egcd := mulExpQ Plog 1 L1qh
    Kch := mulExpQ Plog 1 (8 / 15 * Λ13h)
    Mcf := mulExpQ Plog 16 (31 / 10 * Λ13h)
    Tfun := fun _ _ => 0 }

/-- The rational `√q / 8` to `2^{-(P+10)}` relative accuracy, from below. -/
def sqrtEight (P q : ℕ) : ℚ := (Nat.sqrt (q * 4 ^ (P + 10)) : ℚ) / (8 * 2 ^ (P + 10))

/-- Stage 2 (`Yfun`, `W_cut`, `E_q`), cf. `Params.stage2`. -/
noncomputable def stage2 (N : ℕ) : Params :=
  let P := stage1 N
  { P with
    Yfun := fun j => mulExpQ P.Plog 1 ((3 / 4 : ℚ) ^ j * P.ℓQ)
    Wcut := mulExpQ P.Plog (P.W : ℚ) (-P.Λ23h)
    Efun := fun q => 8 * mulExpQ (P.Plog + 2) (sqrtEight P.Plog q) (2 * P.Λ13h) }

/-- Stage 3 (the grid), cf. `Params.stage3`. -/
noncomputable def stage3 (N : ℕ) : Params :=
  let P := stage2 N
  { P with ygrid := fun k ℓ => mulExpQ P.Plog (P.Y k : ℚ) (-(ℓ : ℚ) / (10 * P.ucap)) }

/-- `⌈m / n⌉` in integers. -/
def ceilDiv (m n : ℕ) : ℕ := (m + n - 1) / n

/-- `T_try(q, κ)` to within the window `[⌈x⌉, 2⌈x⌉]`: `⌈(3/2) x⌉` (`κ = 2.75` or `2`). -/
noncomputable def TtryFx (P : Params) (q : ℕ) (κ : ℝ) : ℕ :=
  mulExpQ P.Plog (3 / 2 * 8 * (P.L1h + 1) ^ 3 * (ceilDiv (P.Efun q ^ 2) (31 * q) : ℚ))
    (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h)

/-- Stage 4 (`T_try`), cf. `Params.stage4`. -/
noncomputable def idealParams (N : ℕ) : Params :=
  let P := stage3 N
  { P with Tfun := fun q κ => TtryFx P q κ }

/-! ### Window lemmas from `mulExpQ_mem` -/

theorem mulExpQ_one_mem (P : ℕ) (x : ℚ) : (mulExpQ P 1 x : ℝ) ∈ expWin P (x : ℝ) := by
  have := mulExpQ_mem P (c := 1) one_pos x
  simpa using this

theorem mulExpQ_nat_mem (P m : ℕ) (x : ℚ) (hx : x ≤ 0) :
    (mulExpQ P (m : ℚ) x : ℝ) ∈ expWin P (log (m : ℝ) + (x : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : mulExpQ P ((0 : ℕ) : ℚ) x = 0 := by
      unfold mulExpQ; simpa using mulExpFx_zero P _ _ _ _
    rw [h0]
    have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    have he : exp (x : ℝ) ≤ 1 := exp_le_one_iff.2 hx'
    have hη : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos := exp_pos (x : ℝ)
    have hη0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
    simp only [Nat.cast_zero, Real.log_zero, zero_add]
    constructor <;> push_cast <;> nlinarith
  · have := mulExpQ_mem P (c := (m : ℚ)) (by exact_mod_cast hm) x
    simpa using this

/-- `E_q`: the `√q` is replaced by `sqrtEight`. -/
theorem E_mem (P q : ℕ) (hq : 0 < q) (x : ℚ) :
    (mulExpQ (P + 2) (sqrtEight P q) x : ℝ) ∈ expWin P (log (sqrt q / 8) + (x : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hw1 : (1 : ℝ) ≤ sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have h2k : (0 : ℝ) < 2 ^ (P + 10) := by positivity
  have hsq : sqrt ((q * 4 ^ (P + 10) : ℕ) : ℝ) = sqrt q * 2 ^ (P + 10) := by
    have : ((q * 4 ^ (P + 10) : ℕ) : ℝ) = q * (2 ^ (P + 10)) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm (P + 10) 2, pow_mul]; norm_num
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq h2k.le]
  have hs1 := Real.nat_sqrt_le_real_sqrt (a := q * 4 ^ (P + 10))
  have hs2 := Real.real_sqrt_lt_nat_sqrt_succ (a := q * 4 ^ (P + 10))
  rw [hsq] at hs1 hs2
  set s : ℝ := ((Nat.sqrt (q * 4 ^ (P + 10)) : ℕ) : ℝ) with hs
  have hcq : ((sqrtEight P q : ℚ) : ℝ) = s / (8 * 2 ^ (P + 10)) := by
    unfold sqrtEight; push_cast; rfl
  have hcpos : (0 : ℝ) < s / (8 * 2 ^ (P + 10)) := by
    have : (0 : ℝ) < s := by
      have : 0 < Nat.sqrt (q * 4 ^ (P + 10)) :=
        Nat.sqrt_pos.2 (Nat.mul_pos hq (by positivity))
      rw [hs]; exact_mod_cast this
    positivity
  have hcQ : (0 : ℚ) < sqrtEight P q := by
    have : (0 : ℝ) < ((sqrtEight P q : ℚ) : ℝ) := by rw [hcq]; exact hcpos
    exact_mod_cast this
  have hm := mulExpQ_mem (P + 2) hcQ x
  set c : ℝ := s / (8 * 2 ^ (P + 10)) with hc
  have hmem := hm
  rw [hcq] at hmem
  have hup : c ≤ sqrt q / 8 := by
    rw [hc, div_le_iff₀ (by positivity)]; nlinarith
  have hlo : sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    have : (2 : ℝ)⁻¹ ^ (P + 10) * 2 ^ (P + 10) = 1 := by
      rw [← mul_pow]; norm_num
    have e : sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) * (8 * 2 ^ (P + 10)) =
        sqrt q * 2 ^ (P + 10) - sqrt q * ((2 : ℝ)⁻¹ ^ (P + 10) * 2 ^ (P + 10)) := by ring
    rw [e, this]; linarith
  have hηe : (2 : ℝ)⁻¹ ^ (P + 2) + (2 : ℝ)⁻¹ ^ (P + 10) ≤ (2 : ℝ)⁻¹ ^ P := by
    have h1 : (2 : ℝ)⁻¹ ^ (P + 2) = (2 : ℝ)⁻¹ ^ P / 4 := by rw [pow_add]; norm_num; ring
    have h2 : (2 : ℝ)⁻¹ ^ (P + 10) ≤ (2 : ℝ)⁻¹ ^ P / 4 := by
      rw [pow_add]
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
      nlinarith [this]
    have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
    linarith
  have hex := exp_pos (x : ℝ)
  have hlogc : exp (log c + (x : ℝ)) = c * exp x := by
    rw [exp_add, exp_log (by simpa [hc] using hcpos)]
  have hV : exp (log (sqrt q / 8) + (x : ℝ)) = sqrt q / 8 * exp x := by
    rw [exp_add, exp_log (by positivity)]
  simp only [expWin, Set.mem_Icc] at hmem ⊢
  rw [hlogc] at hmem
  rw [hV]
  have η0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
  have η1 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (P + 2) := by positivity
  have η2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (P + 10) := by positivity
  have η3 : (2 : ℝ)⁻¹ ^ (P + 10) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have η4 : (2 : ℝ)⁻¹ ^ (P + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hl, hu⟩ := hmem
  set F : ℝ := ((mulExpQ (P + 2) (sqrtEight P q) x : ℕ) : ℝ) with hF
  set V : ℝ := sqrt q / 8 * exp x with hVdef
  have hV0 : 0 < V := by positivity
  have hcv : c * exp x ≤ V := by rw [hVdef]; exact mul_le_mul_of_nonneg_right hup hex.le
  have hcv2 : V * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) ≤ c * exp x := by
    rw [hVdef]
    calc sqrt q / 8 * exp x * (1 - (2 : ℝ)⁻¹ ^ (P + 10))
        = (sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10))) * exp x := by ring
      _ ≤ c * exp x := mul_le_mul_of_nonneg_right hlo hex.le
  constructor
  · nlinarith [mul_nonneg η1 (sub_nonneg.2 hcv), mul_nonneg η1 η2, mul_nonneg hV0.le η1,
      mul_nonneg hV0.le η2, mul_nonneg η1 hV0.le]
  · nlinarith [mul_nonneg η1 (sub_nonneg.2 hcv), mul_nonneg hV0.le η0, mul_nonneg hV0.le η1]

/-! ### Error bounds of the scalars (real analysis) -/

theorem log_ge_of_two_pow_lt {k N : ℕ} (hN : 2 ^ k < N) : (k : ℝ) * 0.6931471803 ≤ log (N : ℝ) := by
  have h1 : (2 : ℝ) ^ k < N := by exact_mod_cast hN
  have h2 := Real.log_lt_log (by positivity) h1
  rw [Real.log_pow] at h2
  have := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem Nalg_pos : 0 < Nalg := Nat.two_pow_pos _

theorem logN_ge {N : ℕ} (hN : Nalg < N) : 6931 ≤ log (N : ℝ) := by
  have h : (10000 : ℕ) ≤ 10000 := le_rfl
  have := log_ge_of_two_pow_lt (k := 10000) (N := N) hN
  norm_num at this
  linarith

theorem abs_log_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |log x - log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : log x - log y ≤ (x - y) / y := by
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at this
    have e : x / y - 1 = (x - y) / y := by field_simp
    linarith
  have h2 : log y - log x ≤ (y - x) / x := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at this
    have e : y / x - 1 = (y - x) / x := by field_simp
    linarith
  have h3 : (x - y) / y ≤ |x - y| / m := by
    calc (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      _ ≤ |x - y| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
  have h4 : (y - x) / x ≤ |x - y| / m := by
    calc (y - x) / x ≤ |x - y| / x := by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) hx0.le
      _ ≤ |x - y| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hx
  rw [abs_le]; constructor <;> linarith

theorem toNat_cast_real (z : ℤ) (h : 0 ≤ z) : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
  have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
  exact_mod_cast this

theorem icbrt_spec (n : ℕ) : icbrt n ^ 3 ≤ n ∧ n < (icbrt n + 1) ^ 3 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun r => r ^ 3 ≤ n) (Nat.zero_le n) (by simp)
  · by_contra h
    push Not at h
    have h1 : icbrt n + 1 ≤ n :=
      le_trans (Nat.le_self_pow (by norm_num) _) h
    have : icbrt n + 1 ≤ icbrt n := Nat.le_findGreatest (P := fun r => r ^ 3 ≤ n) h1 h
    omega

theorem log_le_lin {L : ℝ} (hL : 6931 ≤ L) : log L + 1 ≤ L / 200 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < L / 1000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h1000 : log 1000 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have : (exp 1) ^ 7 = exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7 : ℝ) ^ 7 < (exp 1) ^ 7 := pow_lt_pow_left₀ (by linarith) (by norm_num)
      (by norm_num)
    norm_num at h2 ⊢
    linarith
  linarith

theorem gd_ge (N : ℕ) : 64 ≤ gd N := by unfold gd; omega

theorem eta_half (N : ℕ) : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := by
  have : (2 : ℝ)⁻¹ ^ gd N ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := gd_ge N; omega)
  norm_num at this ⊢
  linarith

theorem eta_le_pow (N : ℕ) : (2 : ℝ)⁻¹ ^ gd N ≤ (2 : ℝ)⁻¹ ^ 64 :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (gd_ge N)

theorem loglogN_gt {N : ℕ} (hN : Nalg < N) : (8 : ℝ) < log (log (N : ℝ)) := by
  have hL := logN_ge hN
  have : (8 : ℝ) < log 6931 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    have : (exp 1) ^ 8 = exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (exp 1) ^ 8 < (2.8 : ℝ) ^ 8 := pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le
      (by norm_num)
    norm_num at h2 ⊢
    linarith
  exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) hL)

/-- `ln N < 2^{size(size N)}` (so `(ln N)^2 · 2^{-gd N} ≤ 2^{-64}`). -/
theorem logN_lt_pow {N : ℕ} (hN : 0 < N) : log (N : ℝ) < 2 ^ Nat.size (Nat.size N) := by
  have h1 : (N : ℝ) < 2 ^ Nat.size N := by exact_mod_cast Nat.lt_size_self N
  have h2 := Real.log_lt_log (by exact_mod_cast hN) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  have h4 : (Nat.size N : ℝ) < 2 ^ Nat.size (Nat.size N) := by
    exact_mod_cast Nat.lt_size_self (Nat.size N)
  have h5 : (0 : ℝ) ≤ Nat.size N := Nat.cast_nonneg _
  nlinarith

/-- The guard bits absorb `(ln N)^2`: `(ln N)^2 · 2^{-gd N} ≤ 2^{-64}`. -/
theorem L2_eta {N : ℕ} (hN : 0 < N) : (log (N : ℝ)) ^ 2 * (2 : ℝ)⁻¹ ^ gd N ≤ (2 : ℝ)⁻¹ ^ 64 := by
  have h := logN_lt_pow hN
  have hL0 : 0 ≤ log (N : ℝ) := Real.log_natCast_nonneg N
  set k := Nat.size (Nat.size N)
  have e : (2 : ℝ)⁻¹ ^ gd N = (2 : ℝ)⁻¹ ^ 64 * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k) := by
    show (2 : ℝ)⁻¹ ^ (64 + 2 * k) = _
    rw [pow_add, two_mul, pow_add]
  have h1 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : log (N : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
    rw [← h1]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)
  have h3 : (log (N : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
  have h4 : (2 : ℝ)⁻¹ ^ 64 ≥ 0 := by positivity
  rw [e]
  have : (log (N : ℝ)) ^ 2 * ((2 : ℝ)⁻¹ ^ 64 * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k)) =
      (2 : ℝ)⁻¹ ^ 64 * (log (N : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ 2 := by ring
  rw [this]
  nlinarith

theorem r30_dyadic (g X : ℕ) : IsDyadic 30 (r30 g X) := by
  unfold IsDyadic r30
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Rat.den_natCast _

theorem r30_nonneg (g X : ℕ) : 0 ≤ r30 g X := by unfold r30; positivity

theorem r30_cast (g X : ℕ) :
    ((r30 g X : ℚ) : ℝ) = ((X / 2 ^ (g - 30) : ℕ) : ℝ) / 2 ^ 30 := by
  unfold r30; push_cast; ring

theorem r30_le (g X : ℕ) (hg : 30 ≤ g) : ((r30 g X : ℚ) : ℝ) ≤ (X : ℝ) / 2 ^ g := by
  have h1 : ((X / 2 ^ (g - 30) : ℕ) : ℝ) ≤ (X : ℝ) / 2 ^ (g - 30) := by
    calc ((X / 2 ^ (g - 30) : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ (g - 30) : ℕ) : ℝ) := Nat.cast_div_le
      _ = (X : ℝ) / 2 ^ (g - 30) := by norm_num
  have e : (X : ℝ) / 2 ^ g = ((X : ℝ) / 2 ^ (g - 30)) / 2 ^ 30 := by
    rw [div_div, ← pow_add]; congr 2; omega
  rw [r30_cast, e]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem r30_err (g X : ℕ) (hg : 30 ≤ g) :
    |((r30 g X : ℚ) : ℝ) - (X : ℝ) / 2 ^ g| ≤ (2 : ℝ)⁻¹ ^ 30 := by
  have hd : (0 : ℝ) < 2 ^ (g - 30) := by positivity
  have h1 := r30_le g X hg
  have h2 : (X : ℝ) / 2 ^ (g - 30) < ((X / 2 ^ (g - 30) : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := X) (b := 2 ^ (g - 30)) (by positivity)
    have h : (X : ℝ) < ((X / 2 ^ (g - 30) : ℕ) : ℝ) * 2 ^ (g - 30) + 2 ^ (g - 30) := by
      exact_mod_cast this
    rw [div_lt_iff₀ hd]; nlinarith
  have e : (X : ℝ) / 2 ^ g = ((X : ℝ) / 2 ^ (g - 30)) / 2 ^ 30 := by
    rw [div_div, ← pow_add]; congr 2; omega
  have hp : (2 : ℝ)⁻¹ ^ 30 = 1 / 2 ^ 30 := by rw [inv_pow]; simp
  rw [abs_le]
  constructor
  · rw [r30_cast, e, hp]
    have : ((X : ℝ) / 2 ^ (g - 30)) / 2 ^ 30 < (((X / 2 ^ (g - 30) : ℕ) : ℝ) + 1) / 2 ^ 30 :=
      div_lt_div_of_pos_right h2 (by positivity)
    have h3 : (((X / 2 ^ (g - 30) : ℕ) : ℝ) + 1) / 2 ^ 30 =
        ((X / 2 ^ (g - 30) : ℕ) : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 := by ring
    linarith
  · have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 30 := by positivity
    linarith

/-- `|w - a| ≤ |w³ - a³|` for `w ≥ 0`, `a ≥ 1`. -/
theorem cube_lip {w a : ℝ} (hw : 0 ≤ w) (ha : 1 ≤ a) : |w - a| ≤ |w ^ 3 - a ^ 3| := by
  rcases le_total a w with h | h
  · have h3 : (0 : ℝ) ≤ w ^ 3 - a ^ 3 := by nlinarith [pow_le_pow_left₀ (by linarith) h 3]
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg h3]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : (0 : ℝ) ≤ w ^ 2 + w * a + a ^ 2 - 1)]
  · have h3 : w ^ 3 - a ^ 3 ≤ 0 := by nlinarith [pow_le_pow_left₀ hw h 3]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h3]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : (0 : ℝ) ≤ w ^ 2 + w * a + a ^ 2 - 1)]

/-- Cube-root Lipschitz estimate: if `u³ ≤ T`, `T - ε < (u+δ)³` and `|T - a³| ≤ D` with `a ≥ 1`
then `|u - a| ≤ δ + D + ε`. -/
theorem cbrt_close {T a u δ D ε : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (h1 : u ^ 3 ≤ T)
    (h2 : T - ε < (u + δ) ^ 3) (hT : |T - a ^ 3| ≤ D) (hε : 0 ≤ ε) : |u - a| ≤ δ + D + ε := by
  have hT' := abs_le.1 hT
  rcases le_total a u with h | h
  · have := cube_lip hu ha
    have h3 : (0 : ℝ) ≤ u ^ 3 - a ^ 3 := by nlinarith [pow_le_pow_left₀ (by linarith) h 3]
    rw [abs_of_nonneg h3] at this
    linarith [le_abs_self (u - a)]
  · rcases le_total a (u + δ) with h' | h'
    · have : |u - a| ≤ δ := by rw [abs_le]; constructor <;> linarith
      linarith
    · have := cube_lip (by linarith : 0 ≤ u + δ) ha
      have h3 : (u + δ) ^ 3 - a ^ 3 ≤ 0 := by
        nlinarith [pow_le_pow_left₀ (by linarith) h' 3]
      rw [abs_of_nonpos (by linarith : u + δ - a ≤ 0), abs_of_nonpos h3] at this
      rw [abs_le]; constructor <;> linarith

/-- Scaled version: `u = M/S`. -/
theorem cbrt_close' {S a W D ε : ℝ} {M : ℕ} (hS : 0 < S) (ha : 1 ≤ a) (h1 : (M : ℝ) ^ 3 ≤ W)
    (h2 : W - ε * S ^ 3 < ((M : ℝ) + 1) ^ 3) (hT : |W / S ^ 3 - a ^ 3| ≤ D) (hε : 0 ≤ ε) :
    |(M : ℝ) / S - a| ≤ 1 / S + D + ε := by
  have hS3 : 0 < S ^ 3 := by positivity
  refine cbrt_close ha (by positivity) (by positivity) ?_ ?_ hT hε
  · rw [div_pow]; exact div_le_div_of_nonneg_right h1 hS3.le
  · have e : ((M : ℝ) / S + 1 / S) ^ 3 = ((M : ℝ) + 1) ^ 3 / S ^ 3 := by
      rw [← add_div, div_pow]
    have e2 : W / S ^ 3 - ε = (W - ε * S ^ 3) / S ^ 3 := by field_simp
    rw [e, e2]
    exact div_lt_div_of_pos_right h2 hS3

theorem D13_bd {x y L l η : ℝ} (hη : 0 ≤ η) (hx : |x - L| ≤ η) (hy : |y - l| ≤ 2 * η)
    (hy0 : 0 ≤ y) (hl0 : 0 ≤ l) (hyL : y ≤ L) (hlL : l ≤ L) (hL : 0 ≤ L) :
    |x * y ^ 2 - L * l ^ 2| ≤ 5 * (L ^ 2 * η) := by
  have e : x * y ^ 2 - L * l ^ 2 = (x - L) * y ^ 2 + L * ((y - l) * (y + l)) := by ring
  have hy2 : y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hy0 hyL 2
  have h1 : |(x - L) * y ^ 2| ≤ η * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul hx hy2 (sq_nonneg y) hη
  have h2 : |L * ((y - l) * (y + l))| ≤ 4 * (L ^ 2 * η) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg (by linarith : 0 ≤ y + l)]
    have : |y - l| * (y + l) ≤ 2 * η * (2 * L) :=
      mul_le_mul hy (by linarith) (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hL]
  rw [e]
  calc _ ≤ |(x - L) * y ^ 2| + |L * ((y - l) * (y + l))| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem D23_bd {x y L l η : ℝ} (hη : 0 ≤ η) (hηL : η ≤ L) (hx : |x - L| ≤ η)
    (hy : |y - l| ≤ 2 * η) (hy0 : 0 ≤ y) (hx0 : 0 ≤ x) (hyL : y ≤ L) (hL : 0 ≤ L) :
    |x ^ 2 * y - L ^ 2 * l| ≤ 5 * (L ^ 2 * η) := by
  have e : x ^ 2 * y - L ^ 2 * l = (x - L) * (x + L) * y + L ^ 2 * (y - l) := by ring
  have hxl : |x + L| ≤ 3 * L := by
    rw [abs_of_nonneg (by linarith)]
    have := (abs_le.1 hx).2; linarith
  have h1 : |(x - L) * (x + L) * y| ≤ 3 * (L ^ 2 * η) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hy0]
    have : |x - L| * |x + L| ≤ η * (3 * L) := mul_le_mul hx hxl (abs_nonneg _) hη
    nlinarith [mul_le_mul this hyL hy0 (by positivity)]
  have h2 : |L ^ 2 * (y - l)| ≤ 2 * (L ^ 2 * η) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg L)]
  rw [e]
  calc _ ≤ |(x - L) * (x + L) * y| + |L ^ 2 * (y - l)| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem DU_bd {x y L l η : ℝ} (hη : 0 ≤ η) (hx : |x - L| ≤ η) (hy : |y - l| ≤ 2 * η)
    (hy1 : 1 ≤ y) (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    |x / y - L / l| ≤ 3 * (L ^ 2 * η) := by
  have hL1 : 1 ≤ L := by linarith
  have e : x / y - L / l = ((x - L) * l - L * (y - l)) / (y * l) := by
    field_simp; ring
  have hyl : 1 ≤ y * l := by nlinarith
  rw [e, abs_div, abs_of_pos (by linarith : 0 < y * l)]
  have h1 : |(x - L) * l - L * (y - l)| ≤ 3 * (L * η) := by
    have a1 : |(x - L) * l| ≤ η * L := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ l)]
      exact mul_le_mul hx hlL (by linarith) hη
    have a2 : |L * (y - l)| ≤ L * (2 * η) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ L)]
      exact mul_le_mul_of_nonneg_left hy (by linarith)
    calc _ ≤ |(x - L) * l| + |L * (y - l)| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [div_le_iff₀ (by linarith)]
  have b1 : L * η ≤ L ^ 2 * η := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ L) hη) (sub_nonneg.2 hL1)]
  have b2 : L ^ 2 * η ≤ L ^ 2 * η * (y * l) :=
    le_mul_of_one_le_right (by positivity) hyl
  nlinarith

theorem cube_rpow {z : ℝ} (hz : 0 ≤ z) (p : ℝ) (n : ℕ) : (z ^ p) ^ n = z ^ (p * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz]

section scalars

variable {N : ℕ} (hN : Nalg < N)

include hN in
theorem Lfx_cast : (Lfx N : ℝ) = (lnA (gd N) N 1 : ℝ) ∧
    |(Lfx N : ℝ) / 2 ^ gd N - log N| ≤ (2 : ℝ)⁻¹ ^ gd N := by
  have hN0 : 0 < N := lt_trans Nalg_pos hN
  have h := lnA_err (gd N) (num := N) (den := 1) hN0 one_pos
  have hL := logN_ge hN
  clear hN
  have hpos : 0 ≤ lnA (gd N) N 1 := by
    have h1 : (0 : ℝ) < (lnA (gd N) N 1 : ℝ) / 2 ^ gd N := by
      have := (abs_le.1 h).1
      simp only [Nat.cast_one, div_one] at this
      have h2 : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := eta_half N
      generalize (2 : ℝ)⁻¹ ^ gd N = η at *
      linarith
    have : (0 : ℝ) < (lnA (gd N) N 1 : ℝ) := by
      by_contra hc; push Not at hc
      have : (lnA (gd N) N 1 : ℝ) / 2 ^ gd N ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hc (by positivity)
      linarith
    exact_mod_cast this.le
  have hc := toNat_cast_real _ hpos
  refine ⟨hc, ?_⟩
  unfold Lfx
  rw [hc]
  simpa using h

include hN in
/-- Changed (2026-11): fractional bits `64` replaced by `gd N = 64 + 2·size(size N)`;
the error is `2^{-gd N}` (was `2^{-64}`). -/
theorem Lfx_err : |(Lfx N : ℝ) / 2 ^ gd N - log N| ≤ (2 : ℝ)⁻¹ ^ gd N := (Lfx_cast hN).2

include hN in
theorem Lfx_low : 6930 ≤ (Lfx N : ℝ) / 2 ^ gd N := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  have h2 : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := eta_half N
  clear hN
  have := (abs_le.1 hX).1
  generalize (2 : ℝ)⁻¹ ^ gd N = η at *
  linarith

include hN in
theorem LLfx_err : |(LLfx N : ℝ) / 2 ^ gd N - log (log N)| ≤ 2 * (2 : ℝ)⁻¹ ^ gd N := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  have hXlow := Lfx_low hN
  clear hN
  have hp : (0 : ℝ) < 2 ^ gd N := by positivity
  have hXpos : 0 < Lfx N := by
    have : (0 : ℝ) < (Lfx N : ℝ) := by
      have := div_pos_iff_of_pos_right hp |>.1 (by linarith : (0 : ℝ) < (Lfx N : ℝ) / 2 ^ gd N)
      exact this
    exact_mod_cast this
  have h := lnA_err (gd N) (num := Lfx N) (den := 2 ^ gd N) hXpos (by positivity)
  have hq : ((Lfx N : ℕ) : ℝ) / ((2 ^ gd N : ℕ) : ℝ) = (Lfx N : ℝ) / 2 ^ gd N := by push_cast; ring
  rw [hq] at h
  have hl := abs_log_sub_le (x := (Lfx N : ℝ) / 2 ^ gd N) (y := log N) (m := 6930) (by norm_num)
    hXlow (by linarith)
  have hdiv : |(Lfx N : ℝ) / 2 ^ gd N - log N| / 6930 ≤ (2 : ℝ)⁻¹ ^ gd N := by
    rw [div_le_iff₀ (by norm_num)]
    have h0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ gd N := by positivity
    generalize (2 : ℝ)⁻¹ ^ gd N = η at *
    generalize |(Lfx N : ℝ) / 2 ^ gd N - log N| = d at *
    nlinarith
  have h8 : (8 : ℝ) < log (log (N : ℝ)) := by
    have : (8 : ℝ) < log 6931 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h1 := Real.exp_one_lt_d9
      have : (exp 1) ^ 8 = exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (exp 1) ^ 8 < (2.8 : ℝ) ^ 8 := pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le
        (by norm_num)
      norm_num at h2 ⊢
      linarith
    exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) hL)
  have hpos : 0 ≤ lnA (gd N) (Lfx N) (2 ^ gd N) := by
    have : (0 : ℝ) < (lnA (gd N) (Lfx N) (2 ^ gd N) : ℝ) := by
      by_contra hc; push Not at hc
      have : (lnA (gd N) (Lfx N) (2 ^ gd N) : ℝ) / 2 ^ gd N ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hc (by positivity)
      have h3 := (abs_le.1 h).1
      have h4 := (abs_le.1 hl).1
      have h5 : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := eta_half N
      generalize (2 : ℝ)⁻¹ ^ gd N = η at *
      linarith
    exact_mod_cast this.le
  have hc := toNat_cast_real _ hpos
  unfold LLfx
  rw [hc]
  have := abs_sub_le ((lnA (gd N) (Lfx N) (2 ^ gd N) : ℝ) / 2 ^ gd N) (log ((Lfx N : ℝ) / 2 ^ gd N))
    (log (log N))
  generalize (2 : ℝ)⁻¹ ^ gd N = η at *
  linarith

include hN in
theorem LLfx_bds : 7 ≤ (LLfx N : ℝ) / 2 ^ gd N ∧ (LLfx N : ℝ) / 2 ^ gd N ≤ log N / 200 := by
  have hL := logN_ge hN
  have hY := LLfx_err hN
  have h8 := loglogN_gt hN
  have h3 := log_le_lin hL
  have h2 : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := eta_half N
  clear hN
  have := abs_le.1 hY
  generalize (2 : ℝ)⁻¹ ^ gd N = η at *
  constructor <;> linarith

theorem pos_of_log {N : ℕ} (hN : Nalg < N) : 0 < N := lt_trans Nalg_pos hN

theorem Lambda13_cube {N : ℕ} (hN : Nalg < N) :
    Lambda13 N ^ 3 = log N * log (log N) ^ 2 ∧ 1 ≤ Lambda13 N := by
  have hL := logN_ge hN
  have hl := loglogN_gt hN
  clear hN
  have hL0 : 0 ≤ log (N : ℝ) := by linarith
  have hl0 : 0 ≤ log (log (N : ℝ)) := by linarith
  have h : Lambda13 N ^ 3 = log N * log (log N) ^ 2 := by
    unfold Lambda13
    rw [mul_pow, cube_rpow hL0, cube_rpow hl0]
    norm_num
  refine ⟨h, ?_⟩
  by_contra hc; push Not at hc
  have h0 : 0 ≤ Lambda13 N := by unfold Lambda13; positivity
  have : Lambda13 N ^ 3 < 1 := pow_lt_one₀ h0 hc (by norm_num)
  rw [h] at this
  nlinarith

theorem Lambda23_cube {N : ℕ} (hN : Nalg < N) :
    Lambda23 N ^ 3 = log N ^ 2 * log (log N) ∧ 1 ≤ Lambda23 N := by
  have hL := logN_ge hN
  have hl := loglogN_gt hN
  clear hN
  have hL0 : 0 ≤ log (N : ℝ) := by linarith
  have hl0 : 0 ≤ log (log (N : ℝ)) := by linarith
  have h : Lambda23 N ^ 3 = log N ^ 2 * log (log N) := by
    unfold Lambda23
    rw [mul_pow, cube_rpow hL0, cube_rpow hl0]
    norm_num
  refine ⟨h, ?_⟩
  by_contra hc; push Not at hc
  have h0 : 0 ≤ Lambda23 N := by unfold Lambda23; positivity
  have : Lambda23 N ^ 3 < 1 := pow_lt_one₀ h0 hc (by norm_num)
  rw [h] at this
  nlinarith

theorem Ups_cube {N : ℕ} (hN : Nalg < N) :
    Ups N ^ 3 = log N / log (log N) ∧ 1 ≤ Ups N := by
  have hL := logN_ge hN
  have hl := loglogN_gt hN
  clear hN
  have hL0 : 0 ≤ log (N : ℝ) := by linarith
  have hq0 : 0 ≤ log (N : ℝ) / log (log N) := by apply div_nonneg <;> linarith
  have h : Ups N ^ 3 = log N / log (log N) := by
    unfold Ups
    rw [cube_rpow hq0]
    norm_num
  refine ⟨h, ?_⟩
  by_contra hc; push Not at hc
  have h0 : 0 ≤ Ups N := by unfold Ups; positivity
  have : Ups N ^ 3 < 1 := pow_lt_one₀ h0 hc (by norm_num)
  rw [h] at this
  have h3 := log_le_lin hL
  rw [div_lt_one (by linarith)] at this
  linarith

theorem fin20 : (2 : ℝ)⁻¹ ^ 30 + 6 * (2 : ℝ)⁻¹ ^ 64 ≤ (2 : ℝ)⁻¹ ^ 20 := by norm_num

include hN in
theorem Λ13_err :
    |((r30 (gd N) (icbrt (Lfx N * LLfx N ^ 2)) : ℚ) : ℝ) - Lambda13 N| ≤ 2⁻¹ ^ 20 := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  have hY := LLfx_err hN
  obtain ⟨hy7, hyup⟩ := LLfx_bds hN
  have hll := loglogN_gt hN
  have hllup := log_le_lin hL
  have hE := L2_eta (pos_of_log hN)
  have hε := eta_le_pow N
  have hg30 : 30 ≤ gd N := by have := gd_ge N; omega
  have hr := r30_err (gd N) (icbrt (Lfx N * LLfx N ^ 2)) hg30
  obtain ⟨hcube, ha⟩ := Lambda13_cube hN
  clear hN
  have hS : (0 : ℝ) < 2 ^ gd N := by positivity
  set M : ℕ := icbrt (Lfx N * LLfx N ^ 2) with hM
  obtain ⟨hM1, hM2⟩ := icbrt_spec (Lfx N * LLfx N ^ 2)
  rw [← hM] at hM1 hM2
  have hM1' : (M : ℝ) ^ 3 ≤ (Lfx N : ℝ) * (LLfx N : ℝ) ^ 2 := by exact_mod_cast hM1
  have hM2' : (Lfx N : ℝ) * (LLfx N : ℝ) ^ 2 < ((M : ℝ) + 1) ^ 3 := by exact_mod_cast hM2
  set η : ℝ := (2 : ℝ)⁻¹ ^ gd N with hη
  have hη0 : 0 ≤ η := by positivity
  set S : ℝ := 2 ^ gd N with hSdef
  have hSη : 1 / S = η := by rw [hη, hSdef, inv_pow, one_div]
  have hW : (Lfx N : ℝ) * (LLfx N : ℝ) ^ 2 / S ^ 3 =
      ((Lfx N : ℝ) / S) * ((LLfx N : ℝ) / S) ^ 2 := by field_simp
  have hD := D13_bd (x := (Lfx N : ℝ) / S) (y := (LLfx N : ℝ) / S) (L := log N)
    (l := log (log N)) hη0 hX hY (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hc := cbrt_close' (S := S) (a := Lambda13 N) (W := (Lfx N : ℝ) * (LLfx N : ℝ) ^ 2)
    (D := 5 * (log N ^ 2 * η)) (ε := 0) (M := M) hS ha hM1' (by simpa using hM2')
    (by rw [hW, hcube]; exact hD) le_rfl
  rw [hSη] at hc
  have h3 := abs_sub_le ((r30 (gd N) M : ℚ) : ℝ) ((M : ℝ) / S) (Lambda13 N)
  have h4 := fin20
  linarith

include hN in
theorem Λ23_err :
    |((r30 (gd N) (icbrt (Lfx N ^ 2 * LLfx N)) : ℚ) : ℝ) - Lambda23 N| ≤ 2⁻¹ ^ 20 := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  have hY := LLfx_err hN
  have hlo := Lfx_low hN
  obtain ⟨hy7, hyup⟩ := LLfx_bds hN
  have hll := loglogN_gt hN
  have hllup := log_le_lin hL
  have hE := L2_eta (pos_of_log hN)
  have hε := eta_le_pow N
  have h14 := eta_half N
  have hg30 : 30 ≤ gd N := by have := gd_ge N; omega
  have hr := r30_err (gd N) (icbrt (Lfx N ^ 2 * LLfx N)) hg30
  obtain ⟨hcube, ha⟩ := Lambda23_cube hN
  clear hN
  have hS : (0 : ℝ) < 2 ^ gd N := by positivity
  set M : ℕ := icbrt (Lfx N ^ 2 * LLfx N) with hM
  obtain ⟨hM1, hM2⟩ := icbrt_spec (Lfx N ^ 2 * LLfx N)
  rw [← hM] at hM1 hM2
  have hM1' : (M : ℝ) ^ 3 ≤ (Lfx N : ℝ) ^ 2 * (LLfx N : ℝ) := by exact_mod_cast hM1
  have hM2' : (Lfx N : ℝ) ^ 2 * (LLfx N : ℝ) < ((M : ℝ) + 1) ^ 3 := by exact_mod_cast hM2
  set η : ℝ := (2 : ℝ)⁻¹ ^ gd N with hη
  have hη0 : 0 ≤ η := by positivity
  set S : ℝ := 2 ^ gd N with hSdef
  have hSη : 1 / S = η := by rw [hη, hSdef, inv_pow, one_div]
  have hW : (Lfx N : ℝ) ^ 2 * (LLfx N : ℝ) / S ^ 3 =
      ((Lfx N : ℝ) / S) ^ 2 * ((LLfx N : ℝ) / S) := by field_simp
  have hD := D23_bd (x := (Lfx N : ℝ) / S) (y := (LLfx N : ℝ) / S) (L := log N)
    (l := log (log N)) hη0 (by linarith) hX hY (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hc := cbrt_close' (S := S) (a := Lambda23 N) (W := (Lfx N : ℝ) ^ 2 * (LLfx N : ℝ))
    (D := 5 * (log N ^ 2 * η)) (ε := 0) (M := M) hS ha hM1' (by simpa using hM2')
    (by rw [hW, hcube]; exact hD) le_rfl
  rw [hSη] at hc
  have h3 := abs_sub_le ((r30 (gd N) M : ℚ) : ℝ) ((M : ℝ) / S) (Lambda23 N)
  have h4 := fin20
  linarith

include hN in
theorem Υ_err :
    |((r30 (gd N) (icbrt (Lfx N * 2 ^ (3 * gd N) / LLfx N)) : ℚ) : ℝ) - Ups N| ≤ 2⁻¹ ^ 20 := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  have hY := LLfx_err hN
  obtain ⟨hy7, hyup⟩ := LLfx_bds hN
  have hll := loglogN_gt hN
  have hllup := log_le_lin hL
  have hE := L2_eta (pos_of_log hN)
  have hε := eta_le_pow N
  have hg30 : 30 ≤ gd N := by have := gd_ge N; omega
  have hr := r30_err (gd N) (icbrt (Lfx N * 2 ^ (3 * gd N) / LLfx N)) hg30
  obtain ⟨hcube, ha⟩ := Ups_cube hN
  clear hN
  have hS : (0 : ℝ) < 2 ^ gd N := by positivity
  have hS1 : (1 : ℝ) ≤ 2 ^ gd N := one_le_pow₀ (by norm_num)
  have hS3 : (2 : ℝ) ^ (3 * gd N) = ((2 : ℝ) ^ gd N) ^ 3 := by rw [mul_comm, pow_mul]
  have hYpos : (0 : ℝ) < (LLfx N : ℝ) := by
    have : (0 : ℝ) < (LLfx N : ℝ) / 2 ^ gd N := by linarith
    exact (div_pos_iff_of_pos_right hS).1 this
  have hYn : 0 < LLfx N := by exact_mod_cast hYpos
  set Q : ℕ := Lfx N * 2 ^ (3 * gd N) / LLfx N with hQ
  set M : ℕ := icbrt Q with hM
  obtain ⟨hM1, hM2⟩ := icbrt_spec Q
  rw [← hM] at hM1 hM2
  have hM1' : (M : ℝ) ^ 3 ≤ (Q : ℝ) := by exact_mod_cast hM1
  have hM2' : (Q : ℝ) < ((M : ℝ) + 1) ^ 3 := by exact_mod_cast hM2
  obtain ⟨hq1, hq2⟩ := natdiv_bd (Lfx N * 2 ^ (3 * gd N)) (LLfx N) hYn
  rw [← hQ] at hq1 hq2
  push_cast at hq1 hq2
  set η : ℝ := (2 : ℝ)⁻¹ ^ gd N with hη
  have hη0 : 0 ≤ η := by positivity
  set S : ℝ := 2 ^ gd N with hSdef
  rw [hS3] at hq1 hq2
  have hSη : 1 / S = η := by rw [hη, hSdef, inv_pow, one_div]
  have hS3η : 1 / S ^ 3 ≤ η := by
    rw [← hSη]
    exact one_div_le_one_div_of_le hS (le_self_pow₀ hS1 (by norm_num))
  have hW : (Lfx N : ℝ) * S ^ 3 / (LLfx N : ℝ) / S ^ 3 =
      ((Lfx N : ℝ) / S) / ((LLfx N : ℝ) / S) := by field_simp
  have hD := DU_bd (x := (Lfx N : ℝ) / S) (y := (LLfx N : ℝ) / S) (L := log N)
    (l := log (log N)) hη0 hX hY (by linarith) (by linarith) (by linarith)
  have hc := cbrt_close' (S := S) (a := Ups N) (W := (Lfx N : ℝ) * S ^ 3 / (LLfx N : ℝ))
    (D := 3 * (log N ^ 2 * η)) (ε := 1 / S ^ 3) (M := M) hS ha (le_trans hM1' hq1)
    (by
      have e : 1 / S ^ 3 * S ^ 3 = 1 := by field_simp
      rw [e]; linarith)
    (by rw [hW, hcube]; exact hD) (by positivity)
  rw [hSη] at hc
  have h3 := abs_sub_le ((r30 (gd N) M : ℚ) : ℝ) ((M : ℝ) / S) (Ups N)
  have h4 := fin20
  linarith

theorem sqrt_sqrt_bds (M : ℕ) :
    (Nat.sqrt (Nat.sqrt M)) ^ 4 ≤ M ∧ M < (Nat.sqrt (Nat.sqrt M) + 1) ^ 4 := by
  have h1 := Nat.sqrt_le' M
  have h2 := Nat.lt_succ_sqrt' M
  have h3 := Nat.sqrt_le' (Nat.sqrt M)
  have h4 := Nat.lt_succ_sqrt' (Nat.sqrt M)
  constructor
  · calc Nat.sqrt (Nat.sqrt M) ^ 4 = (Nat.sqrt (Nat.sqrt M) ^ 2) ^ 2 := by ring
      _ ≤ Nat.sqrt M ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ M := h1
  · calc M < (Nat.sqrt M + 1) ^ 2 := h2
      _ ≤ ((Nat.sqrt (Nat.sqrt M) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = _ := by ring

/-- Fourth root by two integer square roots: `⌊(m 2^{3k})^{1/4}⌋ / 2^k ≈ (m/2^k)^{1/4}`.
(`k` is a variable so that no large numeral `2^90` is ever evaluated.) -/
theorem sqrt4_core (m k : ℕ) (hk : 20 ≤ k) :
    |(((Nat.sqrt (Nat.sqrt (m * 2 ^ (3 * k))) : ℚ) / 2 ^ k : ℚ) : ℝ) -
      ((m : ℝ) / 2 ^ k) ^ ((1 : ℝ) / 4)| ≤ 2⁻¹ ^ 20 := by
  set s : ℕ := Nat.sqrt (Nat.sqrt (m * 2 ^ (3 * k))) with hs
  obtain ⟨hs1, hs2⟩ := sqrt_sqrt_bds (m * 2 ^ (3 * k))
  rw [← hs] at hs1 hs2
  set R : ℝ := ((m : ℝ) / 2 ^ k) ^ ((1 : ℝ) / 4) with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hR4 : R ^ 4 = (m : ℝ) / 2 ^ k := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hM : (R * 2 ^ k) ^ 4 = (m : ℝ) * 2 ^ (3 * k) := by
    rw [mul_pow, hR4, mul_comm 3 k, pow_mul]
    field_simp
  have hs1' : ((s : ℝ)) ^ 4 ≤ (m : ℝ) * 2 ^ (3 * k) := by exact_mod_cast hs1
  have hs2' : (m : ℝ) * 2 ^ (3 * k) < ((s : ℝ) + 1) ^ 4 := by exact_mod_cast hs2
  have hlo : (s : ℝ) ≤ R * 2 ^ k := by
    rw [← hM] at hs1'
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hs1'
  have hhi : R * 2 ^ k < (s : ℝ) + 1 := by
    rw [← hM] at hs2'
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hs2'
  have e : (((s : ℚ) / 2 ^ k : ℚ) : ℝ) = (s : ℝ) / 2 ^ k := by push_cast; rfl
  rw [e, abs_le]
  have hp : (2 : ℝ)⁻¹ ^ 20 = 1 / 2 ^ 20 := by rw [inv_pow]; simp
  have hp2 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 20 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hk
  rw [hp]
  have e2 : (s : ℝ) / 2 ^ k - R = ((s : ℝ) - R * 2 ^ k) / 2 ^ k := by field_simp
  rw [e2]
  constructor
  · have : -1 < (s : ℝ) - R * 2 ^ k := by linarith
    have := div_le_div_of_nonneg_right this.le hk0.le
    have e4 : (-1 : ℝ) / 2 ^ k = -(1 / 2 ^ k) := by ring
    linarith
  · have : (s : ℝ) - R * 2 ^ k ≤ 0 := by linarith
    have := div_nonpos_of_nonpos_of_nonneg this hk0.le
    have : (0 : ℝ) ≤ 1 / 2 ^ 20 := by positivity
    linarith

theorem L1q_err (N : ℕ) :
    |((Nat.sqrt (Nat.sqrt ((Lfx N / 2 ^ (gd N - 30)) * 2 ^ 90)) : ℚ) / 2 ^ 30 : ℚ) -
      ((r30 (gd N) (Lfx N) : ℚ) : ℝ) ^ ((1 : ℝ) / 4)| ≤ 2⁻¹ ^ 20 := by
  have h := sqrt4_core (Lfx N / 2 ^ (gd N - 30)) 30 (by norm_num)
  have e90 : (2 : ℕ) ^ 90 = 2 ^ (3 * 30) := by norm_num
  rw [e90]
  have ha : ((r30 (gd N) (Lfx N) : ℚ) : ℝ) = ((Lfx N / 2 ^ (gd N - 30) : ℕ) : ℝ) / 2 ^ 30 :=
    r30_cast _ _
  rw [ha]
  exact h

end scalars

theorem ceil_div_nat (m n : ℕ) (hn : 0 < n) : ⌈(m : ℝ) / n⌉₊ = ceilDiv m n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hn']
    have h1 : m ≤ ceilDiv m n * n := by
      unfold ceilDiv
      have := Nat.div_add_mod (m + n - 1) n
      have := Nat.mod_lt (m + n - 1) hn
      nlinarith [Nat.mul_comm n ((m + n - 1) / n), Nat.sub_add_cancel (by omega : 1 ≤ m + n)]
    exact_mod_cast h1
  · have h := Nat.le_ceil ((m : ℝ) / n)
    rw [div_le_iff₀ hn'] at h
    have h' : m ≤ ⌈(m : ℝ) / n⌉₊ * n := by exact_mod_cast h
    unfold ceilDiv
    have : (m + n - 1) / n < ⌈(m : ℝ) / n⌉₊ + 1 := by
      rw [Nat.div_lt_iff_lt_mul hn]
      have e : (⌈(m : ℝ) / n⌉₊ + 1) * n = ⌈(m : ℝ) / n⌉₊ * n + n := by ring
      omega
    omega

theorem TtryFx_win (P : Params) (hL : 0 ≤ P.L1h) (hP : 7 ≤ P.Plog) (q : ℕ) (hq : 0 < q) (κ : ℝ)
    (hκ : κ = 2 ∨ κ = 2.75) :
    P.TtryLo q κ ≤ TtryFx P q κ ∧ TtryFx P q κ ≤ 2 * P.TtryLo q κ := by
  set Eq : ℕ := ceilDiv (P.Efun q ^ 2) (31 * q) with hEq
  have hceil : (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) = Eq := by
    have := ceil_div_nat (P.Efun q ^ 2) (31 * q) (by omega)
    rw [hEq, ← this]; push_cast; rfl
  have hx : (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) = -(κ * P.Λ13h) := by
    rcases hκ with rfl | rfl
    · have : ¬ ((2 : ℝ) = 2.75) := by norm_num
      simp [this]
    · simp; norm_num
  set c : ℚ := 3 / 2 * 8 * (P.L1h + 1) ^ 3 * (Eq : ℚ) with hc
  set V : ℝ := 8 * ((P.L1h : ℝ) + 1) ^ 3 * (Eq : ℝ) / exp (κ * P.Λ13h) with hV
  have hTL : P.TtryLo q κ = ⌈V⌉₊ := by
    unfold Params.TtryLo; rw [hceil]
  have hFx : TtryFx P q κ = mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) :=
    rfl
  rw [hTL, hFx]
  have hV0 : 0 ≤ V := by
    have : (0 : ℝ) ≤ P.L1h := by exact_mod_cast hL
    rw [hV]; positivity
  have hW : (c : ℝ) * exp (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) =
      3 / 2 * V := by
    rw [hx, hc, hV, exp_neg]; push_cast; field_simp
  have hη : (2 : ℝ)⁻¹ ^ P.Plog ≤ 1 / 100 := by
    have : (2 : ℝ)⁻¹ ^ P.Plog ≤ (2 : ℝ)⁻¹ ^ 7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hP
    have h7 : (2 : ℝ)⁻¹ ^ 7 = 1 / 128 := by norm_num
    linarith
  have hη0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P.Plog := by positivity
  rcases (show (0 : ℚ) ≤ c by
      rw [hc]; have : (0 : ℚ) ≤ P.L1h := hL; positivity).eq_or_lt with h0 | hpos
  · -- c = 0
    have hc0 : c = 0 := h0.symm
    have hV00 : V = 0 := by
      have : (c : ℝ) * exp (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) = 0 := by
        rw [hc0]; simp
      rw [hW] at this; linarith
    have hz : mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) = 0 := by
      unfold mulExpQ; rw [hc0]; simpa using mulExpFx_zero P.Plog _ _ _ _
    rw [hz, hV00]; simp
  · obtain ⟨V', h1, h2, h3⟩ := mulExpQ_fine P.Plog hpos
      (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h)
    rw [hW, abs_le] at h1
    obtain ⟨hl, hu⟩ := h1
    set F : ℕ := mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) with hF
    constructor
    · rw [Nat.ceil_le]; nlinarith
    · by_contra hcon
      push Not at hcon
      have h5 : (2 * ⌈V⌉₊ + 1 : ℕ) ≤ F := by omega
      have h6 : ((2 * ⌈V⌉₊ + 1 : ℕ) : ℝ) ≤ F := by exact_mod_cast h5
      have h7 := Nat.le_ceil V
      push_cast at h6
      nlinarith

/-- **The ideal record satisfies `Params.Spec`** (Definition 2.7 with windowed approximations). -/
theorem idealParams_spec (N : ℕ) (hN : Nalg < N) : (idealParams N).Spec := by
  have win1 : ∀ (P : ℕ) (x : ℚ) (y : ℝ), (x : ℝ) = y → (mulExpQ P 1 x : ℝ) ∈ expWin P y :=
    fun P x y h => h ▸ mulExpQ_one_mem P x
  have hPge : 7 ≤ (idealParams N).Plog := by
    show 7 ≤ ⌈60 * (r30 (gd N) (LLfx N)) ^ 2 + 40⌉₊
    refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
    have : (0 : ℚ) ≤ 60 * (r30 (gd N) (LLfx N)) ^ 2 := by positivity
    push_cast; linarith
  have hdy : ∀ (P : ℕ) (m : ℤ), IsDyadic P ((m : ℚ) / 2 ^ P) := by
    intro P m
    unfold IsDyadic
    rw [div_mul_cancel₀ _ (by positivity)]
    exact Rat.den_intCast _
  have hg30 : 30 ≤ gd N := by have := gd_ge N; omega
  have c25 : (2 : ℝ)⁻¹ ^ 30 + 2 * (2 : ℝ)⁻¹ ^ 64 ≤ (2 : ℝ)⁻¹ ^ 25 := by norm_num
  refine
  { N_gt := hN
    dyadic := ⟨r30_dyadic _ _, r30_dyadic _ _, r30_dyadic _ _, r30_dyadic _ _, r30_dyadic _ _⟩
    L1h_err := ?_, L2h_err := ?_, Λ13h_err := Λ13_err hN, Λ23h_err := Λ23_err hN
    Υh_err := Υ_err hN, L1qh_err := L1q_err N, κ0h_spec := ?_, lnh_spec := ?_
    B_win := win1 _ _ _ (by push_cast; rfl)
    G_win := win1 _ _ _ (by push_cast; rfl)
    Mpre_win := win1 _ _ _ (by push_cast; rfl)
    Kξ_win := win1 _ _ _ (by push_cast; rfl)
    Wcut_win := ?_, Y_win := ?_, ygrid_win := ?_, E_win := ?_
    Sskew_win := win1 _ _ _ (by push_cast; rfl)
    Mbins_win := win1 _ _ _ (by push_cast; rfl)
    Mwed_win := win1 _ _ _ (by push_cast; rfl)
    H0_win := win1 _ _ _ (by push_cast; rfl)
    K0_win := win1 _ _ _ (by push_cast; rfl)
    Egcd_win := win1 _ _ _ rfl
    Kch_win := win1 _ _ _ (by push_cast; rfl)
    Mcf_win := ?_, Ttry_win := ?_ }
  · have a := r30_err (gd N) (Lfx N) hg30
    have b := Lfx_err hN
    have e := eta_le_pow N
    show |((r30 (gd N) (Lfx N) : ℚ) : ℝ) - log N| ≤ _
    calc _ ≤ |((r30 (gd N) (Lfx N) : ℚ) : ℝ) - (Lfx N : ℝ) / 2 ^ gd N| +
          |(Lfx N : ℝ) / 2 ^ gd N - log N| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · have a := r30_err (gd N) (LLfx N) hg30
    have b := LLfx_err hN
    have e := eta_le_pow N
    show |((r30 (gd N) (LLfx N) : ℚ) : ℝ) - log (log N)| ≤ _
    calc _ ≤ |((r30 (gd N) (LLfx N) : ℚ) : ℝ) - (LLfx N : ℝ) / 2 ^ gd N| +
          |(LLfx N : ℝ) / 2 ^ gd N - log (log N)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · refine ⟨hdy _ _, ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, (idealParams N).Plog = p + 1 := ⟨(idealParams N).Plog - 1, by omega⟩
    have := lnA_err p (num := 2) (den := 1) (by norm_num) (by norm_num)
    show |(((lnA ((idealParams N).Plog - 1) 2 1 : ℤ) : ℚ) / 2 ^ (idealParams N).Plog : ℚ) -
      κ0| ≤ 2⁻¹ ^ (idealParams N).Plog
    rw [hp, Nat.add_sub_cancel]
    unfold κ0
    push_cast
    simp only [Nat.cast_ofNat] at this
    have e : (lnA p 2 1 : ℝ) / 2 ^ (p + 1) - log 2 / 2 = ((lnA p 2 1 : ℝ) / 2 ^ p - log 2) / 2 := by
      rw [pow_succ]; field_simp
    rw [e, abs_div, abs_two]
    have : (2 : ℝ)⁻¹ ^ (p + 1) = (2 : ℝ)⁻¹ ^ p / 2 := by rw [pow_succ]; ring
    rw [this]
    linarith
  · intro x h2 _ _ _
    refine ⟨hdy _ _, ?_⟩
    have hx0 : 0 < x := by linarith
    have hn : 0 < x.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx0.ne')
    have hd := lnA_err (idealParams N).Plog hn x.den_pos
    have hx : ((x.num.natAbs : ℕ) : ℝ) / (x.den : ℝ) = (x : ℝ) := by
      have : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hx0.le)
      have h2 : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
        calc ((x.num.natAbs : ℕ) : ℝ) = (((x.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [this]
      rw [h2]; exact (Rat.cast_def x).symm
    rw [hx] at hd
    show |(((lnA _ x.num.natAbs x.den : ℤ) : ℚ) / 2 ^ (idealParams N).Plog : ℚ) - log x| ≤ _
    push_cast
    exact hd
  · have hΛ : 0 ≤ (idealParams N).Λ23h := r30_nonneg _ _
    have := mulExpQ_nat_mem (idealParams N).Plog (idealParams N).W (-(idealParams N).Λ23h)
      (by linarith)
    have e : log ((idealParams N).W : ℝ) + ((-(idealParams N).Λ23h : ℚ) : ℝ) =
        log (idealParams N).W - ((idealParams N).Λ23h : ℝ) := by push_cast; ring
    rw [e] at this
    exact this
  · intro j _ _
    refine win1 _ _ _ ?_
    push_cast; rfl
  · intro k ℓ _ _ _
    have hu : (0 : ℚ) ≤ 10 * (idealParams N).ucap := by positivity
    have := mulExpQ_nat_mem (idealParams N).Plog ((idealParams N).Y k)
      (-(ℓ : ℚ) / (10 * (idealParams N).ucap))
      (div_nonpos_of_nonpos_of_nonneg (by simp) hu)
    have e : log ((idealParams N).Y k : ℝ) + ((-(ℓ : ℚ) / (10 * (idealParams N).ucap) : ℚ) : ℝ) =
        log ((idealParams N).Y k) - ℓ / (10 * ((idealParams N).ucap : ℝ)) := by
      push_cast; ring
    rw [e] at this
    exact this
  · intro q h1 _
    refine ⟨_, rfl, ?_⟩
    have := E_mem (idealParams N).Plog q (by omega) (2 * (idealParams N).Λ13h)
    push_cast at this
    exact this
  · have := mulExpQ_mem (idealParams N).Plog (c := 16) (by norm_num)
      (31 / 10 * (idealParams N).Λ13h)
    have e : log ((16 : ℚ) : ℝ) + ((31 / 10 * (idealParams N).Λ13h : ℚ) : ℝ) =
        log 16 + 3.1 * ((idealParams N).Λ13h : ℝ) := by push_cast; norm_num
    rw [e] at this
    exact this
  · intro q h1 _ κ hκ
    exact TtryFx_win (idealParams N) (r30_nonneg _ _) hPge q (by omega) κ hκ

/-- `18 Λ̂_{1/3} ≤ ln N − 1`. -/
theorem Lam13h_le {N : ℕ} (hN : Nalg < N) :
    18 * (((idealParams N).Λ13h : ℚ) : ℝ) ≤ log N - 1 := by
  have hL := logN_ge hN
  have hX := Lfx_err hN
  obtain ⟨_, hYup⟩ := LLfx_bds hN
  clear hN
  have hη : (2 : ℝ)⁻¹ ^ gd N ≤ 1 / 4 := eta_half N
  have hg30 : 30 ≤ gd N := by have := gd_ge N; omega
  have hXup : (Lfx N : ℝ) / 2 ^ gd N ≤ log N + 1 := by
    have := (abs_le.1 hX).2
    linarith
  set X : ℕ := Lfx N with hXdef
  set Y : ℕ := LLfx N with hYdef
  set M : ℕ := icbrt (X * Y ^ 2) with hM
  have hM3 : (M : ℝ) ^ 3 ≤ (X : ℝ) * (Y : ℝ) ^ 2 := by
    have := (icbrt_spec (X * Y ^ 2)).1
    rw [← hM] at this
    exact_mod_cast this
  have hΛ : (((idealParams N).Λ13h : ℚ) : ℝ) ≤ (M : ℝ) / 2 ^ gd N := by
    show ((r30 (gd N) (icbrt (X * Y ^ 2)) : ℚ) : ℝ) ≤ _
    rw [← hM]
    exact r30_le _ _ hg30
  set x : ℝ := (X : ℝ) / 2 ^ gd N with hx
  set y : ℝ := (Y : ℝ) / 2 ^ gd N with hy
  set m : ℝ := (M : ℝ) / 2 ^ gd N with hm
  have hm3 : m ^ 3 ≤ x * y ^ 2 := by
    have : m ^ 3 = (M : ℝ) ^ 3 / (2 ^ gd N) ^ 3 := by rw [hm]; ring
    have h2 : x * y ^ 2 = (X : ℝ) * (Y : ℝ) ^ 2 / (2 ^ gd N) ^ 3 := by rw [hx, hy]; ring
    rw [this, h2]
    exact div_le_div_of_nonneg_right hM3 (by positivity)
  set L : ℝ := log N with hLdef
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hxy : x * y ^ 2 ≤ (L + 1) * (L / 200) ^ 2 := by
    apply mul_le_mul hXup (pow_le_pow_left₀ hy0 hYup 2) (by positivity) (by linarith)
  have hcube : ((L - 1) / 18) ^ 3 ≥ (L + 1) * (L / 200) ^ 2 := by
    set u : ℝ := L - 1 with hu
    have hu0 : (6930 : ℝ) ≤ u := by rw [hu]; linarith
    have hLu : L = u + 1 := by rw [hu]; ring
    have a1 : L ≤ 3 / 2 * u := by rw [hLu]; linarith
    have a2 : L + 1 ≤ 3 / 2 * u := by rw [hLu]; linarith
    have hL0 : (0 : ℝ) ≤ L := by linarith
    calc (L + 1) * (L / 200) ^ 2 ≤ (3 / 2 * u) * ((3 / 2 * u) / 200) ^ 2 := by
          apply mul_le_mul a2 (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
          linarith
      _ ≤ (u / 18) ^ 3 := by
          have e : (u / 18) ^ 3 - (3 / 2 * u) * ((3 / 2 * u) / 200) ^ 2 =
              (1 / 5832 - 27 / 320000) * u ^ 3 := by ring
          have hc : (0 : ℝ) ≤ 1 / 5832 - 27 / 320000 := by norm_num
          have : 0 ≤ (u / 18) ^ 3 - (3 / 2 * u) * ((3 / 2 * u) / 200) ^ 2 := by
            rw [e]; exact mul_nonneg hc (by positivity)
          linarith
  have hmle : m ≤ (L - 1) / 18 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by linarith) ?_
    linarith
  have : 18 * (((idealParams N).Λ13h : ℚ) : ℝ) ≤ 18 * m := by linarith
  linarith

/-- `B ≤ N`: `exp(18 Λ̂_{1/3})` is far below `N` (`Λ_{1/3} ≤ 0.012 ln N` for `ln N ≥ 6931`).
Needed so that `ℓ_B = ln̂(max 2 B)` lies in the domain of the `ln̂` program. -/
theorem idealParams_B_le (N : ℕ) (hN : Nalg < N) : (idealParams N).B ≤ N := by
  have hL := logN_ge hN
  have hw := (idealParams_spec N hN).B_win
  have hΛ := Lam13h_le hN
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := lt_trans Nalg_pos hN
    exact_mod_cast this
  have hN2 : (100 : ℝ) < N := by
    have h1 : (100 : ℝ) < exp 6931 := by
      have := Real.add_one_le_exp (6931 : ℝ)
      linarith
    have h2 : exp 6931 ≤ N := by
      rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.2 hL
    linarith
  have hexp : exp (18 * (((idealParams N).Λ13h : ℚ) : ℝ)) ≤ N / exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
    calc _ ≤ exp (log N) := Real.exp_le_exp.2 (by linarith)
      _ = N := Real.exp_log hNpos
  have he : (2.7 : ℝ) < exp 1 := by have := Real.exp_one_gt_d9; linarith
  clear hN
  have hB := (Set.mem_Icc.1 hw).2
  have hη : (2 : ℝ)⁻¹ ^ (idealParams N).Plog ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpe := Real.exp_pos (18 * (((idealParams N).Λ13h : ℚ) : ℝ))
  have hEq : exp (18 * (((idealParams N).Λ13h : ℚ) : ℝ)) * exp 1 ≤ N := by
    rwa [le_div_iff₀ (Real.exp_pos 1)] at hexp
  have : ((idealParams N).B : ℝ) ≤ N := by
    push_cast at hB
    have h1 : (1 + (2 : ℝ)⁻¹ ^ (idealParams N).Plog) * exp (18 * (((idealParams N).Λ13h : ℚ) : ℝ))
        ≤ 2 * exp (18 * (((idealParams N).Λ13h : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpe.le
    generalize exp (18 * (((idealParams N).Λ13h : ℚ) : ℝ)) = E at *
    generalize exp 1 = e at *
    nlinarith [mul_nonneg (sub_nonneg.2 he.le) hpe.le]
  exact_mod_cast this

end IntegerFactorization.ParamsComp
