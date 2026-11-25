import IntegerFactorization.Asymp.Growth

/-!
# Parameters: Definition 2.7 and Lemma 2.8 (`paper.txt:673–975`) — items D2.7, L2.8 of `PLAN.md`

## Design

The paper computes every parameter from dyadic approximations of `ln N`, `ln ln N`, `Λ_{1/3}`,
`Λ_{2/3}`, `Υ`, and rounds every `⌈exp(·)⌉` / `⌊exp(·)⌋` through an approximation of relative
error `2^{-P_log}`. We therefore do not fix one implementation. A `Params` record holds
* the dyadic approximations and the approximate logarithm `lnh` (data);
* the integer parameters obtained by rounding exponentials (data);

and `Params.Spec` states exactly the tolerances promised by Definition 2.7. All remaining
parameters are *defined* from these fields, by the formulas of Definition 2.7.
Lemma 2.8(1–4) hold for every `P` with `P.Spec`. Lemma 2.8(0) (computability,
`ParamsComp.lean`) says that programs in the cost model of `Model/Prog.lean` produce such a `P`.

`EvParams Φ` means "for all sufficiently large `N`, every admissible parameter record for `N`
satisfies `Φ`". It is the form of every "Let `N ≥ N₀`" in the paper.
-/

namespace IntegerFactorization

open Real Filter

/-- The fixed constants of Definition 2.7. -/
noncomputable def κ0 : ℝ := log 2 / 2
def Nalg : ℕ := 2 ^ 10000

/-- `q ∈ 2^{-k} ℤ`. -/
def IsDyadic (k : ℕ) (q : ℚ) : Prop := (q * 2 ^ k).den = 1

/-- The rounding window `[(1 − 2^{-P}) eˣ − 1, (1 + 2^{-P}) eˣ + 1]` of Definition 2.7(2). -/
noncomputable def expWin (P : ℕ) (x : ℝ) : Set ℝ :=
  Set.Icc ((1 - (2 : ℝ)⁻¹ ^ P) * exp x - 1) ((1 + (2 : ℝ)⁻¹ ^ P) * exp x + 1)

/-- A parameter record for one input `N` (Definition 2.7). Fields are the computed data; see
`Params.Spec` for their specification. -/
structure Params where
  N : ℕ
  /-- `L̂₁ ≈ ln N`, `L̂₂ ≈ ln ln N`, `Λ̂_{1/3}`, `Λ̂_{2/3}`, `Υ̂` (all in `2^{-30}ℤ`). -/
  L1h : ℚ
  L2h : ℚ
  Λ13h : ℚ
  Λ23h : ℚ
  Υh : ℚ
  /-- `≈ L̂₁^{1/4}` (Definition 2.7(4), used for `E_gcd`). -/
  L1qh : ℚ
  /-- `κ̂₀ ≈ ½ ln 2`. -/
  κ0h : ℚ
  /-- Fine-precision logarithm `ln̂`. -/
  lnh : ℚ → ℚ
  /-- `B = ⌈exp(18 Λ̂_{1/3})⌉`. -/
  B : ℕ
  /-- `G = ⌈exp(3 Λ̂_{2/3})⌉`. -/
  G : ℕ
  /-- `M = 3 · Mpre`, `Mpre = ⌈exp(8 Λ̂_{2/3})⌉`. -/
  Mpre : ℕ
  /-- `K_ξ = ⌈exp(30 L̂₂²)⌉`. -/
  Kξ : ℕ
  /-- `W_cut = ⌈W exp(−Λ̂_{2/3})⌉`. -/
  Wcut : ℕ
  /-- `Y_j = ⌊exp((3/4)^j ℓ̂_Q)⌋` for `1 ≤ j ≤ J − 1`. -/
  Yfun : ℕ → ℕ
  /-- The tuned grid `y_{k,ℓ} = ⌊Ê_{k,ℓ}⌋`, `Ê_{k,ℓ} ≈ Y_k exp(−ℓ/(10 u_cap))`. -/
  ygrid : ℕ → ℕ → ℕ
  /-- `E_q = ⌈Ê⌉`, `Ê ≈ (1/8)√q exp(η₀ Λ̂_{1/3})`. -/
  Efun : ℕ → ℕ
  Sskew : ℕ
  Mbins : ℕ
  Mwed : ℕ
  H0 : ℕ
  K0 : ℕ
  Egcd : ℕ
  Kch : ℕ

namespace Params

variable (P : Params)

/-! ### Derived parameters (Definition 2.7) -/

/-- `P_log = ⌈60 L̂₂² + 40⌉`. -/
def Plog : ℕ := ⌈60 * P.L2h ^ 2 + 40⌉₊
/-- `d = 2⌊(δ/2) Υ̂⌋ + 1`, `δ = 1/2`. -/
def d : ℕ := 2 * ⌊P.Υh / 4⌋₊ + 1
/-- `r₀ = ⌈Υ̂/(2τ)⌉ = ⌈3Υ̂/2⌉`. -/
def r0 : ℕ := ⌈3 * P.Υh / 2⌉₊
/-- `Q₀ = max{q : 4 q^{2 r₀} ≤ N}`. -/
def Q0 : ℕ := Nat.findGreatest (fun q => 4 * q ^ (2 * P.r0) ≤ P.N) P.N
def M : ℕ := 3 * P.Mpre
/-- `W = ⌊M / (6 K_ξ)⌋`. -/
def W : ℕ := P.M / (6 * P.Kξ)
/-- `Λ₀ = ⌈32 Λ̂_{1/3}⌉`. -/
def Λ0 : ℕ := ⌈32 * P.Λ13h⌉₊
def ℓQ : ℚ := P.lnh (max 2 P.Q0)
def ℓB : ℚ := P.lnh (max 2 P.B)

open Classical in
/-- `J = min{j : (3/4)^j ℓ̂_Q ≤ ℓ̂_B + 1}`. -/
noncomputable def J : ℕ :=
  if h : ∃ j : ℕ, (3 / 4 : ℚ) ^ j * P.ℓQ ≤ P.ℓB + 1 then Nat.find h else 0

/-- The ladder `Y₀ = Q₀`, `Y_j` (`1 ≤ j < J`), `Y_J = B` (and `B` beyond). -/
noncomputable def Y (j : ℕ) : ℕ := if j = 0 then P.Q0 else if j < P.J then P.Yfun j else P.B

/-- `q ∈ I_j = (Y_{j+1}, Y_j]`. -/
noncomputable def InBucket (j q : ℕ) : Prop := P.Y (j + 1) < q ∧ q ≤ P.Y j

/-- Child smoothness cap `y(j) = Y_{min(j+2, J)}`. -/
noncomputable def ycap (j : ℕ) : ℕ := P.Y (min (j + 2) P.J)

/-- `u_cap = ⌈4 Υ̂⌉`. -/
def ucap : ℕ := ⌈4 * P.Υh⌉₊
/-- `L_grid = ⌈6 u_cap ℓ̂_Q⌉`. -/
def Lgrid : ℕ := ⌈6 * P.ucap * P.ℓQ⌉₊

/-- Raw `u₀(X*, Y_k) = ⌈ln̂ X* / (4(ln̂ Y_k − 1/2))⌉`. -/
noncomputable def u0raw (X : ℚ) (k : ℕ) : ℤ := ⌈P.lnh X / (4 * (P.lnh (P.Y k) - 1 / 2))⌉

/-- Raw `ℓ*(X*, Y_k) = ⌊10 u_cap (ln̂ Y_k − κ̂₀ − ln̂ X* / (4 u₀))⌋`. -/
noncomputable def ℓstar (X : ℚ) (k : ℕ) : ℤ :=
  ⌊10 * P.ucap * (P.lnh (P.Y k) - P.κ0h - P.lnh X / (4 * P.u0raw X k))⌋

open Classical in
/-- The tuned pair `(u₀(X*, Y_k), y*(X*, Y_k))` of Definition 2.7(3), with the sentinel
`(10, 0)` out of range. -/
noncomputable def tuned (X : ℚ) (k : ℕ) : ℕ × ℕ :=
  if 2 ≤ X ∧ X ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X k ∧
      0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid then
    ((P.u0raw X k).toNat, P.ygrid k (P.ℓstar X k).toNat)
  else (10, 0)

/-- The special-q box `B_q = ([¾E_q, E_q] × [⅛E_q, ¼E_q]) ∩ ℤ²`. -/
def Bq (q : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌈(3 : ℚ) * P.Efun q / 4⌉ (P.Efun q : ℤ) ×ˢ
    Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋

/-- `e_{H₀}(p) = max{e : p^e ≤ H₀}`. -/
def eH0 (p : ℕ) : ℕ := Nat.findGreatest (fun e => p ^ e ≤ P.H0) P.H0

/-- `x_ch = 2^{K_ch}`. -/
def xch : ℕ := 2 ^ P.Kch

/-- `ParamsValid(N)` (Definition 2.7(4)). -/
noncomputable def Valid : Prop :=
  9 ≤ P.d ∧ 10 ≤ P.r0 ∧ 4 ≤ P.J ∧ 2 ^ 100 ≤ P.B ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
    (∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j) ∧
    P.J + 4 < P.d ∧ P.N < P.G ^ (P.d - P.J - 4) ∧ 8 * P.Wcut ≤ P.W ∧
    (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤ P.Wcut

/-! ### Specification of the data fields (Definition 2.7) -/

/-- The tolerances of Definition 2.7 (`N > N_alg`). -/
structure Spec : Prop where
  N_gt : Nalg < P.N
  dyadic : IsDyadic 30 P.L1h ∧ IsDyadic 30 P.L2h ∧ IsDyadic 30 P.Λ13h ∧ IsDyadic 30 P.Λ23h ∧
    IsDyadic 30 P.Υh
  L1h_err : |(P.L1h : ℝ) - log P.N| ≤ 2⁻¹ ^ 25
  L2h_err : |(P.L2h : ℝ) - log (log P.N)| ≤ 2⁻¹ ^ 25
  Λ13h_err : |(P.Λ13h : ℝ) - Lambda13 P.N| ≤ 2⁻¹ ^ 20
  Λ23h_err : |(P.Λ23h : ℝ) - Lambda23 P.N| ≤ 2⁻¹ ^ 20
  Υh_err : |(P.Υh : ℝ) - Ups P.N| ≤ 2⁻¹ ^ 20
  L1qh_err : |(P.L1qh : ℝ) - (P.L1h : ℝ) ^ ((1 : ℝ) / 4)| ≤ 2⁻¹ ^ 20
  κ0h_spec : IsDyadic P.Plog P.κ0h ∧ |(P.κ0h : ℝ) - κ0| ≤ 2⁻¹ ^ P.Plog
  lnh_spec : ∀ x : ℚ, 2 ≤ x → x ≤ (P.N : ℚ) ^ 2 → x.num ≤ (P.N : ℤ) ^ 2 → x.den ≤ P.N ^ 2 →
    IsDyadic P.Plog (P.lnh x) ∧ |(P.lnh x : ℝ) - log x| ≤ 2⁻¹ ^ P.Plog
  B_win : (P.B : ℝ) ∈ expWin P.Plog (18 * P.Λ13h)
  G_win : (P.G : ℝ) ∈ expWin P.Plog (3 * P.Λ23h)
  Mpre_win : (P.Mpre : ℝ) ∈ expWin P.Plog (8 * P.Λ23h)
  Kξ_win : (P.Kξ : ℝ) ∈ expWin P.Plog (30 * P.L2h ^ 2)
  Wcut_win : (P.Wcut : ℝ) ∈ expWin P.Plog (log P.W - P.Λ23h)
  Y_win : ∀ j, 1 ≤ j → j < P.J → (P.Yfun j : ℝ) ∈ expWin P.Plog ((3 / 4 : ℝ) ^ j * P.ℓQ)
  ygrid_win : ∀ k ℓ, 2 ≤ k → k ≤ P.J → ℓ ≤ P.Lgrid →
    (P.ygrid k ℓ : ℝ) ∈ expWin P.Plog (log (P.Y k) - ℓ / (10 * P.ucap))
  E_win : ∀ q : ℕ, P.B < q → q ≤ P.Q0 →
    (P.Efun q : ℝ) ∈ expWin P.Plog (log (sqrt q / 8) + 2 * P.Λ13h)
  Sskew_win : (P.Sskew : ℝ) ∈ expWin P.Plog (P.Λ13h / 2)
  Mbins_win : (P.Mbins : ℝ) ∈ expWin P.Plog (19 / 100 * P.Λ13h)
  Mwed_win : (P.Mwed : ℝ) ∈ expWin P.Plog (45 * P.L2h ^ 2)
  H0_win : (P.H0 : ℝ) ∈ expWin P.Plog (21 / 5 * P.Λ13h)
  K0_win : (P.K0 : ℝ) ∈ expWin P.Plog (160 * P.L2h ^ 2)
  Egcd_win : (P.Egcd : ℝ) ∈ expWin P.Plog P.L1qh
  Kch_win : (P.Kch : ℝ) ∈ expWin P.Plog (8 / 15 * P.Λ13h)

end Params

/-- "For every sufficiently large `N` and every admissible parameter record for `N`". -/
def EvParams (Φ : Params → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ P : Params, P.Spec → N₀ ≤ P.N → Φ P

/-! ### Analytic-only auxiliary scales (Definition 2.7(4), never computed) -/

noncomputable def θls (N : ℝ) : ℝ := L13 N (-3 / 5)
noncomputable def TMel (N : ℝ) : ℝ := L13 N 1
noncomputable def Mpair (N : ℝ) : ℕ := ⌈L13 N (3 / 20)⌉₊
noncomputable def MG (N : ℝ) : ℕ := ⌈exp (30 * log (log N) ^ 2)⌉₊

/-! ### Lemma 2.8 -/

/-! ### Toolkit for `EvParams` -/

theorem EvParams.of_eventually {Φ : Params → Prop}
    (h : ∀ᶠ N : ℕ in atTop, ∀ P : Params, P.N = N → P.Spec → Φ P) : EvParams Φ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  exact ⟨N₀, fun P hP hN => hN₀ P.N hN P rfl hP⟩

theorem EvParams.and {Φ Ψ : Params → Prop} (h₁ : EvParams Φ) (h₂ : EvParams Ψ) :
    EvParams fun P => Φ P ∧ Ψ P := by
  obtain ⟨N₁, h₁⟩ := h₁; obtain ⟨N₂, h₂⟩ := h₂
  exact ⟨max N₁ N₂, fun P hP hN =>
    ⟨h₁ P hP (le_trans (le_max_left _ _) hN), h₂ P hP (le_trans (le_max_right _ _) hN)⟩⟩

theorem EvParams.mono {Φ Ψ : Params → Prop} (h : EvParams Φ)
    (hΦΨ : ∀ P : Params, P.Spec → Φ P → Ψ P) : EvParams Ψ := by
  obtain ⟨N₀, h⟩ := h
  exact ⟨N₀, fun P hP hN => hΦΨ P hP (h P hP hN)⟩

namespace Params

variable {P : Params}

theorem two_inv_pow_le_one (k : ℕ) : (2 : ℝ)⁻¹ ^ k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem Spec.Υh_near (hP : P.Spec) : |(P.Υh : ℝ) - Ups P.N| ≤ 1 :=
  hP.Υh_err.trans (two_inv_pow_le_one _)
theorem Spec.L1h_near (hP : P.Spec) : |(P.L1h : ℝ) - log P.N| ≤ 1 :=
  hP.L1h_err.trans (two_inv_pow_le_one _)
theorem Spec.L2h_near (hP : P.Spec) : |(P.L2h : ℝ) - log (log P.N)| ≤ 1 :=
  hP.L2h_err.trans (two_inv_pow_le_one _)
theorem Spec.Λ13h_near (hP : P.Spec) : |(P.Λ13h : ℝ) - Lambda13 P.N| ≤ 1 :=
  hP.Λ13h_err.trans (two_inv_pow_le_one _)
theorem Spec.Λ23h_near (hP : P.Spec) : |(P.Λ23h : ℝ) - Lambda23 P.N| ≤ 1 :=
  hP.Λ23h_err.trans (two_inv_pow_le_one _)

/-- `Υ̂/2 − 1 ≤ d ≤ Υ̂/2 + 1`. -/
theorem d_bounds (h : 0 ≤ P.Υh) : (P.Υh : ℝ) / 2 - 1 ≤ P.d ∧ (P.d : ℝ) ≤ P.Υh / 2 + 1 := by
  unfold d
  have h1 := Nat.floor_le (show (0 : ℚ) ≤ P.Υh / 4 by positivity)
  have h2 := Nat.lt_floor_add_one (P.Υh / 4)
  have h1' : ((⌊P.Υh / 4⌋₊ : ℚ) : ℝ) ≤ ((P.Υh / 4 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((P.Υh / 4 : ℚ) : ℝ) < ((⌊P.Υh / 4⌋₊ : ℚ) : ℝ) + 1 := by exact_mod_cast h2
  push_cast at h1' h2' ⊢
  constructor <;> linarith

theorem d_odd : Odd P.d := ⟨_, rfl⟩

/-- `3Υ̂/2 ≤ r₀ ≤ 3Υ̂/2 + 1`. -/
theorem r0_bounds (h : 0 ≤ P.Υh) :
    3 * (P.Υh : ℝ) / 2 ≤ P.r0 ∧ (P.r0 : ℝ) ≤ 3 * P.Υh / 2 + 1 := by
  unfold r0
  have h1 := Nat.le_ceil (3 * P.Υh / 2)
  have h2 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 3 * P.Υh / 2 by positivity)
  have h1' : ((3 * P.Υh / 2 : ℚ) : ℝ) ≤ ((⌈3 * P.Υh / 2⌉₊ : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((⌈3 * P.Υh / 2⌉₊ : ℚ) : ℝ) < ((3 * P.Υh / 2 : ℚ) : ℝ) + 1 := by exact_mod_cast h2
  push_cast at h1' h2' ⊢
  constructor <;> linarith

theorem Q0_spec (hN : 4 ≤ P.N) : 4 * P.Q0 ^ (2 * P.r0) ≤ P.N := by
  unfold Q0
  refine Nat.findGreatest_spec (P := fun q => 4 * q ^ (2 * P.r0) ≤ P.N) (m := 0)
    (Nat.zero_le _) ?_
  rcases Nat.eq_zero_or_pos P.r0 with h | h
  · simpa [h] using hN
  · simp [h.ne']

theorem le_Q0 {q : ℕ} (hq : 4 * q ^ (2 * P.r0) ≤ P.N) (hqN : q ≤ P.N) : q ≤ P.Q0 :=
  Nat.le_findGreatest hqN hq

theorem Q0_succ (hr : 1 ≤ P.r0) : P.N < 4 * (P.Q0 + 1) ^ (2 * P.r0) := by
  by_contra h; push Not at h
  have hle : P.Q0 + 1 ≤ P.N := by
    calc P.Q0 + 1 ≤ (P.Q0 + 1) ^ (2 * P.r0) := Nat.le_self_pow (by omega) _
      _ ≤ 4 * (P.Q0 + 1) ^ (2 * P.r0) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ P.N := h
  exact Nat.findGreatest_is_greatest (P := fun q => 4 * q ^ (2 * P.r0) ≤ P.N)
    (Nat.lt_succ_self _) hle h


theorem Spec.four_le_N (hP : P.Spec) : 4 ≤ P.N :=
  le_trans (show 4 ≤ Nalg from
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ 10000 by norm_num))) hP.N_gt.le

/-- The common core of Lemma 2.8(1): for `Υ ≥ 40` and `4(8Υ)^{4Υ} ≤ N`. -/
theorem core_2_8_1 (hP : P.Spec) (hU : 40 ≤ Ups P.N)
    (hpow : 4 * (8 * Ups P.N) ^ (4 * Ups P.N) ≤ (P.N : ℝ)) :
    9 ≤ P.d ∧ 10 ≤ P.r0 ∧ 4 * P.r0 ≤ P.Q0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  set U := Ups (P.N : ℝ)
  have hΥ := abs_le.1 hP.Υh_near
  have hΥ0 : (0 : ℝ) ≤ P.Υh := by linarith
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by exact_mod_cast hΥ0
  obtain ⟨hd1, -⟩ := d_bounds hΥ0'
  obtain ⟨hr1, hr2⟩ := r0_bounds hΥ0'
  have hN4 : 4 ≤ P.N := hP.four_le_N
  have hd : 9 ≤ P.d := by
    have : (9 : ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  have hr : 10 ≤ P.r0 := by
    have : (10 : ℝ) ≤ P.r0 := by linarith
    exact_mod_cast this
  -- `4 r₀ ≤ Q₀`
  have hrU : (P.r0 : ℝ) ≤ 2 * U := by linarith
  have h4r : (4 * P.r0 : ℝ) ^ (2 * P.r0) ≤ (8 * U) ^ (4 * U) := by
    rw [← rpow_natCast]
    calc (4 * P.r0 : ℝ) ^ (((2 * P.r0 : ℕ)) : ℝ) ≤ (8 * U) ^ (((2 * P.r0 : ℕ)) : ℝ) :=
          rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (8 * U) ^ (4 * U) := by
          apply rpow_le_rpow_of_exponent_le (by linarith); push_cast; linarith
  have hq4 : 4 * (4 * P.r0) ^ (2 * P.r0) ≤ P.N := by
    have : (4 * (4 * P.r0 : ℕ) ^ (2 * P.r0) : ℝ) ≤ P.N := by push_cast; linarith
    exact_mod_cast this
  have hQ : 4 * P.r0 ≤ P.Q0 := by
    apply le_Q0 hq4
    calc 4 * P.r0 ≤ (4 * P.r0) ^ (2 * P.r0) := Nat.le_self_pow (by omega) _
      _ ≤ 4 * (4 * P.r0) ^ (2 * P.r0) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ P.N := hq4
  have hspec : (4 * (P.Q0 : ℝ) ^ (2 * P.r0)) ≤ P.N := by exact_mod_cast Q0_spec hN4
  refine ⟨hd, hr, hQ, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    apply le_sqrt_of_sq_le
    rw [mul_pow, ← pow_mul, mul_comm P.r0 2]; linarith
  · have hsucc : (P.N : ℝ) < 4 * ((P.Q0 : ℝ) + 1) ^ (2 * P.r0) := by
      exact_mod_cast Q0_succ (by omega)
    have hQr : (4 * P.r0 : ℝ) ≤ P.Q0 := by exact_mod_cast hQ
    have h2 := succ_pow_le_two_mul (Q := P.Q0) (n := 2 * P.r0) (by
      have : (0 : ℝ) < P.r0 := by exact_mod_cast (show 0 < P.r0 by omega)
      linarith) (by push_cast; linarith)
    linarith

end Params

/-- **L2.8(S)** Definition 2.7 is satisfiable: for every `N > N_alg` there is an admissible
record. (The algorithmic version, with `(ln N)^{O(1)}` cost, is `lemma_2_8_0` in
`ParamsComp.lean`.) -/
theorem Params.exists_spec (N : ℕ) (hN : Nalg < N) : ∃ P : Params, P.N = N ∧ P.Spec := by
  sorry

/-- **L2.8(1)** -/
theorem lemma_2_8_1 : EvParams fun P =>
    9 ≤ P.d ∧ Odd P.d ∧ 10 ≤ P.r0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_Ups_ge 40, eventually_Ups_pow_le] with N hU hpow P hPN hP
  subst hPN
  obtain ⟨h1, h2, -, h4, h5⟩ := Params.core_2_8_1 hP hU hpow
  exact ⟨h1, Params.d_odd, h2, h4, h5⟩


/-- **L2.8(1)**, asymptotic part: `d = (½ + o(1))Υ`, `ln Q₀ = (⅓ + o(1))Λ_{2/3}`. -/
theorem lemma_2_8_1_asymp (ε : ℝ) (hε : 0 < ε) : EvParams fun P =>
    |(P.d : ℝ) / Ups P.N - 1 / 2| ≤ ε ∧ |log P.Q0 / Lambda23 P.N - 1 / 3| ≤ ε := by
  apply EvParams.of_eventually
  filter_upwards [eventually_Ups_ge (max 40 (4 / ε)), eventually_Ups_pow_le,
    eventually_log_ge (max (exp 1) (9 / ε))] with N hU hpow hl P hPN hP
  subst hPN
  have hU40 : 40 ≤ Ups (P.N : ℝ) := le_trans (le_max_left _ _) hU
  have hUε : 4 / ε ≤ Ups (P.N : ℝ) := le_trans (le_max_right _ _) hU
  have hle : exp 1 ≤ log (P.N : ℝ) := le_trans (le_max_left _ _) hl
  have hlε : 9 / ε ≤ log (P.N : ℝ) := le_trans (le_max_right _ _) hl
  obtain ⟨-, -, hQ, hQ1, hQ2⟩ := Params.core_2_8_1 hP hU40 hpow
  set U := Ups (P.N : ℝ)
  set ℓ := log (P.N : ℝ)
  have hU0 : 0 < U := by linarith
  have hεU : 4 ≤ ε * U := by rwa [div_le_iff₀ hε, mul_comm] at hUε
  have hεl : 9 ≤ ε * ℓ := by rwa [div_le_iff₀ hε, mul_comm] at hlε
  have hΥ := abs_le.1 hP.Υh_near
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  obtain ⟨hd1, hd2⟩ := Params.d_bounds hΥ0'
  obtain ⟨hr1, hr2⟩ := Params.r0_bounds hΥ0'
  constructor
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hU0]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hU0]; nlinarith
  · -- `ln Q₀ ∈ [(ℓ − ln 8)/(2 r₀), ℓ/(2 r₀)]`, `Λ_{2/3} = ℓ / Υ`
    have hl1 : 1 ≤ ℓ := by linarith [add_one_le_exp (1 : ℝ)]
    obtain ⟨e1, -, e3, -, e5⟩ := scales_eq hl1
    have hΛ : Lambda23 (P.N : ℝ) = ℓ / U := Lambda23_eq_div (by linarith [exp_one_gt_d9])
    have hN0 : (0 : ℝ) < P.N := by
      have := hP.N_gt; have : 0 < P.N := lt_of_le_of_lt (Nat.zero_le _) this
      exact_mod_cast this
    have hr0 : (0 : ℝ) < P.r0 := by linarith
    have hQ0 : (0 : ℝ) < P.Q0 := by
      have : 0 < P.Q0 := by
        have : 10 ≤ P.r0 := by
          have : (10 : ℝ) ≤ P.r0 := by linarith
          exact_mod_cast this
        omega
      exact_mod_cast this
    have hup : 2 * P.r0 * log P.Q0 ≤ ℓ - log 4 := by
      have := log_le_log (by positivity) (sq_le_sq' (by
          have := sqrt_nonneg (P.N : ℝ); nlinarith [pow_pos hQ0 P.r0]) hQ1)
      rw [log_pow, div_pow, sq_sqrt hN0.le, log_div hN0.ne' (by norm_num)] at this
      norm_num at this
      have h4 : log (4 : ℝ) = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      linarith
    have hlo : ℓ - log 8 ≤ 2 * P.r0 * log P.Q0 := by
      have := log_le_log (by positivity) hQ2
      rw [log_pow, log_div hN0.ne' (by norm_num)] at this
      push_cast at this; linarith
    have h8 : log (8 : ℝ) ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) h2 3]
    have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
    rw [hΛ]
    have hlpos : 0 < ℓ := by linarith
    set L := log (P.Q0 : ℝ)
    have hL0 : 0 ≤ L := log_nonneg (by
      have : (1 : ℝ) ≤ P.Q0 := by
        have : (40 : ℝ) ≤ P.r0 := by linarith
        have : (4 * P.r0 : ℝ) ≤ P.Q0 := by exact_mod_cast hQ
        linarith
      exact this)
    have hb1 : (3 * U - 3) * L ≤ ℓ := by
      have : (3 * U - 3) * L ≤ 2 * P.r0 * L := mul_le_mul_of_nonneg_right (by linarith) hL0
      linarith
    have hb2 : 2 * U * L ≤ ℓ := by nlinarith
    have hb3 : 8 * L ≤ ε * ℓ := by nlinarith
    have hb4 : ℓ - 3 ≤ (3 * U + 5) * L := by
      have : 2 * P.r0 * L ≤ (3 * U + 5) * L := mul_le_mul_of_nonneg_right (by linarith) hL0
      linarith
    have hk1 : (1 / 3 - ε) * ℓ ≤ U * L := by linarith
    have hk2 : U * L ≤ (1 / 3 + ε) * ℓ := by linarith
    have he : L / (ℓ / U) = U * L / ℓ := by field_simp
    rw [he, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hlpos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hlpos]; linarith


/-- **L2.8(2)** -/
theorem lemma_2_8_2 : EvParams fun P =>
    P.N < P.G ^ (P.d - P.J - 4) ∧ L23 P.N 7.99 ≤ P.W ∧ L23 P.N 6.99 ≤ P.Wcut ∧
    (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
      L23 P.N 3.01 ∧
    L23 P.N 3.01 ≤ P.Wcut / L23 P.N 3.9 := by
  sorry

/-- **L2.8(3)**, ladder part. -/
theorem lemma_2_8_3_ladder : EvParams fun P =>
    4 ≤ P.J ∧ (P.J : ℝ) ≤ 1.2 * log (log P.N) ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
    (∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j) ∧
    (∀ j q, j < P.J → P.InBucket j q →
      P.ycap j ≤ P.Y (j + 1) ∧ P.B ≤ P.ycap j ∧ (P.Efun q : ℝ) ≤ q / L13 P.N 6.9 ∧
      log q / log (P.ycap j) ≤ 16 / 9 + 1 / 1000) ∧
    (∀ j p, j < P.J → P.B < p → p ≤ P.ycap j → ∃ j', j + 2 ≤ j' ∧ j' < P.J ∧ P.InBucket j' p) := by
  sorry

/-- **L2.8(3)**, descent chains: every chain `p_t ∈ I_{j_t}` with `j_{t+1} ≥ j_t + 2` has length
`≤ ⌈J/2⌉ ≤ 0.65 ln ln N`, `E_{p_t} > 8 E_{p_{t+1}}`, and `∑ ln(2E_{p_t}) ≤ 0.40 Λ_{2/3}`. -/
theorem lemma_2_8_3_chain : EvParams fun P =>
    ∀ (r : ℕ) (p j : ℕ → ℕ), (∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t)) →
      (∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) →
      r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
      (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
      ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
        8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N := by
  sorry

/-- **L2.8(V)** `ParamsValid(N)` holds and `x_ch` has bit length `K_ch + 1 ≤ L_N(1/3, 3/5)`. -/
theorem lemma_2_8_valid : EvParams fun P => P.Valid ∧ (P.Kch : ℝ) + 1 ≤ L13 P.N (3 / 5) := by
  sorry

/-- The conclusion of Lemma 2.8(4) for one scale `X*` with cap index `k`. -/
def Params.TunedGood (P : Params) (X : ℚ) (k : ℕ) (bound4u : ℝ) : Prop :=
  let u0 := (P.tuned X k).1
  let ys := (P.tuned X k).2
  max 10 (Ups P.N / 30) ≤ u0 ∧ u0 ≤ P.ucap ∧
    (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ ys ∧ ys ≤ P.Y k ∧
    (P.B : ℝ) ^ (0.99 : ℝ) ≤ ys ∧ ys ≤ P.Q0 ∧
    4 * (u0 : ℝ) ≤ bound4u * Ups P.N ∧
    |4 * u0 * (log ys - κ0) - log X| ≤ 1 / 2 ∧
    (8 * u0 * log ys) ^ u0 ≤ L13 P.N 0.25

/-- **L2.8(4)**: grid size, and the tuned parameters in the algebraic and rational cases. -/
theorem lemma_2_8_4 : EvParams fun P =>
    ((P.J - 1) * (P.Lgrid + 1) : ℝ) ≤ 12 * log P.N * log (log P.N) ∧
    -- algebraic case: `q ∈ I_j`, `(a,b) ∈ B_q`, `X* ∈ {M a^d / q, M a^d}`, `Y_k = y(j)`
    (∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96) ∧
    -- root algebraic subcase: `q ∈ (Q₀/2, Q₀]`, `X* = M a^d`, `Y_k = Y₂`
    (∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46) ∧
    -- rational case: `q₀ ∈ (Q₀/2, Q₀]`, `(g₀,g₁) ∈ [G,2G]²`, `X* = (a g₁ − b g₀)/q₀`, `Y_k = B`
    (∀ q₀ : ℕ, P.Q0 < 2 * q₀ → q₀ ≤ P.Q0 → ∀ ab ∈ P.Bq q₀, ∀ g₀ g₁ : ℕ,
      P.G ≤ g₀ → g₀ ≤ 2 * P.G → P.G ≤ g₁ → g₁ ≤ 2 * P.G →
      P.TunedGood (((ab.1 * g₁ - ab.2 * g₀ : ℤ) : ℚ) / q₀) P.J 0.16) := by
  sorry

end IntegerFactorization
