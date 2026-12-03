import IntegerFactorization.Params.Computed

/-!
# Definition 2.7 is satisfiable (used by Lemma 2.8)

For every `N > N_alg` the parameter record `Params.ofN N` holds the values the algorithm of the
proof of Lemma 2.8 (PDF pp. 12–13) computes: `L̂₁`, `L̂₂`, `Λ̂_{1/3}`, `Λ̂_{2/3}`, `Υ̂`, `L̂₁^{1/4}`
from `ln N` and `ln ln N` in fixed point (`Params/Computed.lean`), `ln̂` and `κ̂₀` at precision
`P_log`, and every integer ceiling or floor of an exponential from `FixedPoint.expDy`, an
approximation of relative error `2^{−P_log}` (Definition 2.7(2)). `Params.ofN_spec` checks
`Params.Spec` from their error analysis (`Params/FixedPoint.lean`).
The record is assembled in four stages (`Params.scalarRecord`–`Params.ofN`), because the ladder
`Yfun`, `W_cut`, `E_q`, the grid `y_{k,ℓ}` and `T_try` refer to derived parameters of the earlier
fields.
-/

namespace IntegerFactorization

open Real FixedPoint ParamsVal

/-- `⌈eᵗ⌉` as computed: the ceiling of `expDy P t`. -/
def expCeil (P : ℕ) (t : ℚ) : ℕ := ⌈expDy P t⌉₊

/-- `⌊eᵗ⌋` as computed: the floor of `expDy P t`. -/
def expFloor (P : ℕ) (t : ℚ) : ℕ := ⌊expDy P t⌋₊

/-- `√q` from below to `2^{−K}`: `⌊√(4^K q)⌋ / 2^K` (proof of Lemma 2.8, PDF p. 13). -/
def sqrtDy (K q : ℕ) : ℚ := (Nat.sqrt (q * 4 ^ K) : ℚ) / 2 ^ K

/-- `E_q / 8 = ⌈(1/8) √q exp(2Λ̂_{1/3})⌉` as computed: `√q` by `sqrtDy (P+4)`, the exponential
by `expDy (P+2)`. -/
def eqEighth (P : ℕ) (Λ : ℚ) (q : ℕ) : ℕ := ⌈sqrtDy (P + 4) q / 8 * expDy (P + 2) (2 * Λ)⌉₊

/-- `T_try(q, κ)` as computed from `A = 8(L̂₁+1)³ ⌈E_q²/(31q)⌉`: `⌈(8/7) A expDy 3 (−κΛ̂_{1/3})⌉`,
in the window `[⌈A e^{−κΛ̂}⌉, 2⌈A e^{−κΛ̂}⌉]`. -/
def ttryVal (L1h Λ : ℚ) (E q : ℕ) (κ : ℚ) : ℕ :=
  ⌈8 / 7 * (8 * (L1h + 1) ^ 3 * ⌈(E : ℚ) ^ 2 / (31 * q)⌉₊) * expDy 3 (-(κ * Λ))⌉₊

open Classical in
/-- The rational `κ ∈ {2, 11/4}` of a real `κ` (the two values the algorithm uses). -/
noncomputable def kappaQ (κ : ℝ) : ℚ := if κ = 2 then 2 else 11 / 4

/-! ### Window lemmas for the computed roundings -/

theorem expCeil_mem (P : ℕ) (t : ℚ) {x : ℝ} (h : (t : ℝ) = x) :
    (expCeil P t : ℝ) ∈ expWin P x := h ▸ ceil_expDy_mem P t

theorem expFloor_mem (P : ℕ) (t : ℚ) {x : ℝ} (h : (t : ℝ) = x) :
    (expFloor P t : ℝ) ∈ expWin P x := h ▸ floor_expDy_mem P t

theorem log_max_one (x : ℕ) : log (((max 1 (x : ℚ) : ℚ) : ℝ)) = log x := by
  rw [Rat.cast_max, Rat.cast_one, Rat.cast_natCast]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [max_eq_right (by exact_mod_cast hx)]

theorem sqrtDy_err (K : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    |(sqrtDy K q : ℝ) - √q| ≤ 2⁻¹ ^ K * √q := by
  set r := Nat.sqrt (q * 4 ^ K)
  have h1 : r * r ≤ q * 4 ^ K := Nat.sqrt_le (q * 4 ^ K)
  have h2 : q * 4 ^ K < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (q * 4 ^ K)
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hs : √((q : ℝ) * 4 ^ K) = √q * 2 ^ K := by
    have h4 : (4 : ℝ) ^ K = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [sqrt_mul (by positivity), h4, sqrt_sq (by positivity)]
  have r1 : (r : ℝ) ≤ √q * 2 ^ K := by
    rw [← hs]; apply le_sqrt_of_sq_le; rw [sq]; exact_mod_cast h1
  have r2 : √q * 2 ^ K < r + 1 := by
    rw [← hs, sqrt_lt' (by positivity)]; rw [sq]; exact_mod_cast h2
  have hq1 : (1 : ℝ) ≤ √q := by rw [one_le_sqrt]; exact_mod_cast hq
  have e : (sqrtDy K q : ℝ) = r / 2 ^ K := by unfold sqrtDy; push_cast; rfl
  rw [e, abs_le]
  have hinv : (2 : ℝ)⁻¹ ^ K * 2 ^ K = 1 := by rw [← mul_pow]; norm_num
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hK, sub_mul, mul_assoc, mul_comm (√q),
      ← mul_assoc, hinv, one_mul]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hK]; nlinarith

theorem eqEighth_mem (P : ℕ) (Λ : ℚ) {q : ℕ} (hq : 1 ≤ q) :
    (eqEighth P Λ q : ℝ) ∈ expWin P (log (√q / 8) + 2 * Λ) := by
  have hsq : 0 < √(q : ℝ) := sqrt_pos.2 (by exact_mod_cast hq)
  have hX : 0 < √(q : ℝ) / 8 * exp (2 * Λ) := by positivity
  have he : log (√(q : ℝ) / 8) + 2 * Λ = log (√q / 8 * exp (2 * Λ)) := by
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  unfold eqEighth
  rw [he, ← natCeil_ratCast]
  refine ceil_mem_expWin hX ?_
  have a1 : |(sqrtDy (P + 4) q : ℝ) / 8 - √q / 8| ≤ 2⁻¹ ^ (P + 4) * (√q / 8) := by
    have := sqrtDy_err (P + 4) hq
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this (by norm_num)
  have a2 : |(expDy (P + 2) (2 * Λ) : ℝ) - exp (2 * Λ)| ≤ 2⁻¹ ^ (P + 2) * exp (2 * Λ) := by
    have := expDy_err (P + 2) (2 * Λ); push_cast at this; exact this
  have h := abs_mul_sub_le (by positivity) (exp_pos _).le a1 a2
  push_cast
  refine h.trans ?_
  have hε : (2 : ℝ)⁻¹ ^ (P + 4) + 2⁻¹ ^ (P + 2) + 2⁻¹ ^ (P + 4) * 2⁻¹ ^ (P + 2) ≤ 2⁻¹ ^ P := by
    have h0 : (0 : ℝ) < 2⁻¹ ^ P := by positivity
    have hle : (2 : ℝ)⁻¹ ^ (P + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_add, pow_add]
    norm_num
    nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := P)]
  exact mul_le_mul_of_nonneg_right hε hX.le

/-- The computed `T_try` lies in `[⌈x⌉, 2⌈x⌉]`, `x = 8(L̂₁+1)³⌈E²/(31q)⌉ / exp(κΛ)`. -/
theorem ttryVal_win (L1h Λ : ℚ) (E q : ℕ) (κ : ℚ) (hL : 0 ≤ L1h + 1) :
    ⌈8 * ((L1h : ℝ) + 1) ^ 3 * (⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * Λ)⌉₊ ≤
        ttryVal L1h Λ E q κ ∧
      ttryVal L1h Λ E q κ ≤
        2 * ⌈8 * ((L1h : ℝ) + 1) ^ 3 * (⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * Λ)⌉₊ := by
  set c : ℕ := ⌈(E : ℚ) ^ 2 / (31 * q)⌉₊
  have hc : ⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ = c := by
    have : (((E : ℚ) ^ 2 / (31 * q) : ℚ) : ℝ) = (E : ℝ) ^ 2 / (31 * q) := by push_cast; ring
    rw [← this, natCeil_ratCast]
  rw [hc]
  set A : ℝ := 8 * ((L1h : ℝ) + 1) ^ 3 * c
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ (L1h : ℝ) + 1 := by exact_mod_cast hL
    positivity
  set x : ℝ := A / exp (κ * Λ)
  have hx0 : 0 ≤ x := by positivity
  have hx : x = A * exp (-(κ * Λ : ℝ)) := by
    show A / exp _ = _; rw [exp_neg, div_eq_mul_inv]
  have he := expDy_err 3 (-(κ * Λ))
  push_cast at he
  set e : ℝ := (expDy 3 (-(κ * Λ)) : ℝ)
  set E0 : ℝ := exp (-(κ * Λ : ℝ))
  have hE0 : 0 < E0 := exp_pos _
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hY : ((8 / 7 * (8 * (L1h + 1) ^ 3 * (c : ℚ)) * expDy 3 (-(κ * Λ)) : ℚ) : ℝ) =
      8 / 7 * A * e := by simp only [A, e]; push_cast; ring
  have hT : ttryVal L1h Λ E q κ = ⌈8 / 7 * A * e⌉₊ := by
    unfold ttryVal; rw [← hY, natCeil_ratCast]
  rw [hT]
  have lo : x ≤ 8 / 7 * A * e := by rw [hx]; norm_num at e1; nlinarith
  have hi : 8 / 7 * A * e ≤ 9 / 7 * x := by rw [hx]; norm_num at e2; nlinarith
  constructor
  · exact Nat.ceil_mono lo
  · rw [Nat.ceil_le]
    have := Nat.le_ceil x
    push_cast
    nlinarith

/-- Stage 1: the record without `Yfun`, `W_cut`, `E_q`, `y_{k,ℓ}`. -/
def Params.scalarRecord (N : ℕ) : Params :=
  let L1h := L1hVal N
  let L2h := L2hVal N
  let Λ13h := Λ13hVal N
  let Λ23h := Λ23hVal N
  let Plog : ℕ := ⌈60 * L2h ^ 2 + 40⌉₊
  { N := N, L1h := L1h, L2h := L2h, Λ13h := Λ13h, Λ23h := Λ23h, Υh := ΥhVal N
    L1qh := L1qhVal N
    κ0h := halfLn2Dy Plog
    lnh := fun x => lnDy Plog x
    B := expCeil Plog (18 * Λ13h)
    G := expCeil Plog (3 * Λ23h)
    Mpre := expCeil Plog (8 * Λ23h)
    Kξ := expCeil Plog (30 * L2h ^ 2)
    Wcut := 0, Yfun := fun _ => 0, ygrid := fun _ _ => 0, Efun := fun _ => 0
    Sskew := expCeil Plog (Λ13h / 2)
    Mbins := expCeil Plog (19 / 100 * Λ13h)
    Mwed := expCeil Plog (45 * L2h ^ 2)
    H0 := expCeil Plog (21 / 5 * Λ13h)
    K0 := expCeil Plog (160 * L2h ^ 2)
    Egcd := expCeil Plog (L1qhVal N)
    Kch := expCeil Plog (8 / 15 * Λ13h)
    Mcf := ⌈16 * expDy Plog (31 / 10 * Λ13h)⌉₊
    Tout := expCeil Plog (2 * Λ13h)
    Tfun := fun _ _ => 0 }

/-- Stage 2: add `Yfun`, `W_cut`, `E_q`. -/
def Params.ladderRecord (N : ℕ) : Params :=
  let P := Params.scalarRecord N
  { P with
    Yfun := fun j => expFloor P.Plog ((3 / 4 : ℚ) ^ j * P.ℓQ)
    Wcut := ⌈(max 1 P.W : ℚ) * expDy P.Plog (-P.Λ23h)⌉₊
    Efun := fun q => 8 * eqEighth P.Plog P.Λ13h q }

/-- Stage 3: add the tuned grid. -/
noncomputable def Params.gridRecord (N : ℕ) : Params :=
  let P := Params.ladderRecord N
  { P with ygrid := fun k ℓ =>
      ⌊(max 1 (P.Y k) : ℚ) * expDy P.Plog (-((ℓ : ℚ) / (10 * P.ucap)))⌋₊ }

/-- Stage 4: add the windowed `T_try`. -/
noncomputable def Params.ofN (N : ℕ) : Params :=
  let P := Params.gridRecord N
  { P with Tfun := fun q κ => ttryVal P.L1h P.Λ13h (P.Efun q) q (kappaQ κ) }

theorem Params.ofN_spec (N : ℕ) (hN : Nalg < N) : (Params.ofN N).Spec := by
  set P := Params.ofN N with hP
  have hL1 : 0 ≤ (P.L1h : ℝ) := by
    have h := abs_le.1 (L1hVal_err hN)
    have := (logN_bounds hN).1
    have : (P.L1h : ℝ) = L1hVal N := rfl
    linarith [h.1, show (2 : ℝ)⁻¹ ^ 25 ≤ 1 by norm_num]
  exact {
  N_gt := hN
  dyadic := ⟨roundQ_dyadic _ _ _, roundQ_dyadic _ _ _, rootDy_dyadic _ _, rootDy_dyadic _ _,
    rootDy_dyadic _ _⟩
  L1h_err := L1hVal_err hN
  L2h_err := L2hVal_err hN
  Λ13h_err := Λ13hVal_err hN
  Λ23h_err := Λ23hVal_err hN
  Υh_err := ΥhVal_err hN
  L1qh_err := L1qhVal_err hN
  κ0h_spec := ⟨halfLn2Dy_dyadic _, by unfold κ0; exact halfLn2Dy_err P.Plog⟩
  lnh_spec := fun x hx _ _ _ => ⟨lnDy_dyadic _ _, lnDy_err _ (by linarith)⟩
  B_win := expCeil_mem _ _ (by push_cast; rfl)
  G_win := expCeil_mem _ _ (by push_cast; rfl)
  Mpre_win := expCeil_mem _ _ (by push_cast; rfl)
  Kξ_win := expCeil_mem _ _ (by push_cast; rfl)
  Wcut_win := by
    have h := ceil_mul_expDy_mem P.Plog (a := max 1 (P.W : ℚ)) (by positivity) (-P.Λ23h)
    rw [log_max_one] at h
    push_cast at h
    exact h
  Y_win := fun j _ _ => expFloor_mem _ _ (by push_cast; rfl)
  ygrid_win := fun k ℓ _ _ _ => by
    have h := floor_mul_expDy_mem P.Plog (a := max 1 (P.Y k : ℚ)) (by positivity)
      (-((ℓ : ℚ) / (10 * P.ucap)))
    rw [log_max_one] at h
    push_cast at h
    exact h
  E_win := fun q hB _ => ⟨_, rfl, eqEighth_mem _ _ (by omega)⟩
  Sskew_win := expCeil_mem _ _ (by push_cast; rfl)
  Mbins_win := expCeil_mem _ _ (by push_cast; rfl)
  Mwed_win := expCeil_mem _ _ (by push_cast; rfl)
  H0_win := expCeil_mem _ _ (by push_cast; rfl)
  K0_win := expCeil_mem _ _ (by push_cast; rfl)
  Egcd_win := expCeil_mem _ _ rfl
  Kch_win := expCeil_mem _ _ (by push_cast; rfl)
  Mcf_win := by
    have h := ceil_mul_expDy_mem P.Plog (a := 16) (by norm_num) (31 / 10 * P.Λ13h)
    push_cast at h
    convert h using 3 <;> first | rfl | norm_num
  Tout_win := expCeil_mem _ _ (by push_cast; rfl)
  Ttry_win := fun q _ _ κ hκ => by
    have hk : ((kappaQ κ : ℚ) : ℝ) = κ := by
      rcases hκ with rfl | rfl
      · simp [kappaQ]
      · rw [kappaQ, if_neg (by norm_num)]; norm_num
    have h := ttryVal_win P.L1h P.Λ13h (P.Efun q) q (kappaQ κ)
      (by have : (0 : ℝ) ≤ P.L1h + 1 := by linarith
          exact_mod_cast this)
    rw [hk] at h
    exact h }

end IntegerFactorization
