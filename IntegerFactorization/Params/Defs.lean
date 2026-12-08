module

public import IntegerFactorization.Params.Values

@[expose] public section

/-!
# Parameters: Definition 2.7 and Lemma 2.8 (PDF pp. 11–14)

## Design

The paper computes every parameter from dyadic approximations of `ln N`, `ln ln N`, `Λ_{1/3}`,
`Λ_{2/3}`, `Υ`, and rounds every `⌈exp(·)⌉` / `⌊exp(·)⌋` through an approximation of relative
error `2^{-P_log}`. We therefore do not fix one implementation. A `Params` record holds
* the dyadic approximations and the approximate logarithm `lnh` (data);
* the integer parameters obtained by rounding exponentials (data);

and `Params.Spec` states exactly the tolerances promised by Definition 2.7. All remaining
parameters are *defined* from these fields, by the formulas of Definition 2.7; `E_q` and `T_try`
(`Efun`, `Tfun`) by the computation of the proof of Lemma 2.8 (`eqEighth`, `ttryVal`,
`Params/Values.lean`), whose windows `Spec.E_win`, `Spec.Ttry_win` follow from `Spec`.
Lemma 2.8(1–4) hold for every `P` with `P.Spec`. Lemma 2.8(0) (computability) is charged within
the bound the paper states, `(ln N)^{O(1)}` (`paramsCoreC`, Sec6/ParamBase.lean, with its cost
`detB_paramsCoreC`, Sec6/ParamsCostC.lean).

`EvParams Φ` means "for all sufficiently large `N`, every admissible parameter record for `N`
satisfies `Φ`". It is the form of every "Let `N ≥ N₀`" in the paper.
-/

namespace IntegerFactorization

open Real Filter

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
  Sskew : ℕ
  Mbins : ℕ
  Mwed : ℕ
  H0 : ℕ
  K0 : ℕ
  Egcd : ℕ
  Kch : ℕ
  /-- `M_cap / R_tot` window value `≈ 16 exp(3.1 Λ̂_{1/3})` (see `Spec.Mcf_win`); the phase cap is
  `Phase.Mcap σ = R_tot · Mcf`. -/
  Mcf : ℕ
  /-- The outer-proposal cap `T_out = ⌈exp(2Λ̂_{1/3})⌉` of the character sampler (Lemma 5.1(3),
  PDF p. 41; Definition 6.1 Step 2, p. 45), rounded as Definition 2.7(2) rounds every integer
  ceiling of an exponential (see `Spec.Tout_win`). -/
  Tout : ℕ

namespace Params

variable (P : Params)

/-! ### Derived parameters (Definition 2.7) -/

/-- `P_log = ⌈60 L̂₂² + 40⌉`. -/
def Plog : ℕ := ⌈60 * P.L2h ^ 2 + 40⌉₊

/-- Fine-precision logarithm `ln̂ = FixedPoint.lnDy P_log` (the value the proof of Lemma 2.8
computes, PDF p. 12; `Spec.lnh_spec` is its window). A derived parameter, not a stored field. -/
def lnh (x : ℚ) : ℚ := FixedPoint.lnDy P.Plog x

/-- `E_q = 8⌈(1/8)√q exp(2Λ̂_{1/3})⌉` as computed (`eqEighth`: `√q` by `sqrtDy (P_log + 4)`, the
exponential by `expDy (P_log + 2)`), a multiple of `8` (see `Spec.E_win`). -/
def Efun (q : ℕ) : ℕ := 8 * eqEighth P.Plog P.Λ13h q

/-- The computed trial-loop length `T_try(q, κ)` for `κ ∈ {2, 2.75}` (`ttryVal`), in the window
`[TtryLo q κ, 2 · TtryLo q κ]` (see `Spec.Ttry_win`). -/
noncomputable def Tfun (q : ℕ) (κ : ℝ) : ℕ :=
  ttryVal P.L1h P.Λ13h (P.Efun q) q (kappaQ κ)

/-- The exact `T_try = ⌈8(L̂₁+1)³ ⌈E_q²/(31q)⌉ / exp(κ Λ̂_{1/3})⌉` (`κ = 2.75` at the root, `2.00`
at algebraic nodes): the lower end of the window in which `P.Tfun` (= `Params.Ttry`) is computed. -/
noncomputable def TtryLo (q : ℕ) (κ : ℝ) : ℕ :=
  ⌈8 * ((P.L1h : ℝ) + 1) ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * P.Λ13h)⌉₊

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
/-- `ln ln N`. -/
noncomputable def llN : ℝ := log (log P.N)

open Classical in
/-- `J = min{j : (3/4)^j ℓ̂_Q ≤ ℓ̂_B + 1}`. -/
noncomputable def J : ℕ :=
  if h : ∃ j : ℕ, (3 / 4 : ℚ) ^ j * P.ℓQ ≤ P.ℓB + 1 then Nat.find h else 0

/-- `Y_j = ⌊exp((3/4)^j ℓ̂_Q)⌋` for `1 ≤ j ≤ J − 1` (`expFloor` at precision `P_log`;
`Spec.Y_win` is its window). A derived parameter, not a stored field. -/
noncomputable def Yfun (j : ℕ) : ℕ := expFloor P.Plog ((3 / 4 : ℚ) ^ j * P.ℓQ)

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

/-- The tuned grid `y_{k,ℓ} = ⌊Ê_{k,ℓ}⌋`, `Ê_{k,ℓ} ≈ Y_k exp(−ℓ/(10 u_cap))`
(`⌊(max 1 Y_k)·expDy P_log(−ℓ/(10 u_cap))⌋`; `Spec.ygrid_win` is its window). A derived
parameter, not a stored field. -/
noncomputable def ygrid (k ℓ : ℕ) : ℕ :=
  ⌊(max 1 (P.Y k) : ℚ) * FixedPoint.expDy P.Plog (-((ℓ : ℚ) / (10 * P.ucap)))⌋₊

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
  B_win : (P.B : ℝ) ∈ expWin P.Plog (18 * P.Λ13h)
  G_win : (P.G : ℝ) ∈ expWin P.Plog (3 * P.Λ23h)
  Mpre_win : (P.Mpre : ℝ) ∈ expWin P.Plog (8 * P.Λ23h)
  Kξ_win : (P.Kξ : ℝ) ∈ expWin P.Plog (30 * P.L2h ^ 2)
  Wcut_win : (P.Wcut : ℝ) ∈ expWin P.Plog (log P.W - P.Λ23h)
  Sskew_win : (P.Sskew : ℝ) ∈ expWin P.Plog (P.Λ13h / 2)
  Mbins_win : (P.Mbins : ℝ) ∈ expWin P.Plog (19 / 100 * P.Λ13h)
  Mwed_win : (P.Mwed : ℝ) ∈ expWin P.Plog (45 * P.L2h ^ 2)
  H0_win : (P.H0 : ℝ) ∈ expWin P.Plog (21 / 5 * P.Λ13h)
  K0_win : (P.K0 : ℝ) ∈ expWin P.Plog (160 * P.L2h ^ 2)
  Egcd_win : (P.Egcd : ℝ) ∈ expWin P.Plog P.L1qh
  Kch_win : (P.Kch : ℝ) ∈ expWin P.Plog (8 / 15 * P.Λ13h)
  /-- `M_cap = R_tot · Mcf` is computed to a window (deviation (mcap-factor) of
  `docs/DEVIATIONS.md`). -/
  Mcf_win : (P.Mcf : ℝ) ∈ expWin P.Plog (log 16 + 3.1 * P.Λ13h)
  /-- `T_out = ⌈exp(2Λ̂_{1/3})⌉` "computed via a deterministic rational approximation to `exp(x)`
  of relative error `≤ 2^{−P_log}`, followed by integer ceiling" (Definition 2.7(2), PDF p. 11). -/
  Tout_win : (P.Tout : ℝ) ∈ expWin P.Plog (2 * P.Λ13h)
variable {P}

/-- `ln̂` lands in its window: a derived parameter (`P.lnh = FixedPoint.lnDy P_log`), so the
dyadic-approximation clause of Definition 2.7 is a theorem, not a `Spec` hypothesis. -/
theorem Spec.lnh_spec (_ : P.Spec) : ∀ x : ℚ, 2 ≤ x → x ≤ (P.N : ℚ) ^ 2 → x.num ≤ (P.N : ℤ) ^ 2 →
    x.den ≤ P.N ^ 2 → IsDyadic P.Plog (P.lnh x) ∧ |(P.lnh x : ℝ) - log x| ≤ 2⁻¹ ^ P.Plog := by
  intro x hx _ _ _
  simp only [Params.lnh]
  exact ⟨FixedPoint.lnDy_dyadic _ _, FixedPoint.lnDy_err _ (by linarith)⟩

/-- `Y_j = ⌊exp((3/4)^j ℓ̂_Q)⌋` lands in its window: a derived parameter
(`P.Yfun = expFloor P_log`), so this is a theorem, not a `Spec` hypothesis. -/
theorem Spec.Y_win (_ : P.Spec) : ∀ j, 1 ≤ j → j < P.J →
    (P.Yfun j : ℝ) ∈ expWin P.Plog ((3 / 4 : ℝ) ^ j * P.ℓQ) := by
  intro j _ _
  simp only [Params.Yfun]
  exact expFloor_mem _ _ (by push_cast; rfl)

/-- `y_{k,ℓ}` lands in its window: a derived parameter (`P.ygrid` from `expDy P_log`), so this is
a theorem, not a `Spec` hypothesis. -/
theorem Spec.ygrid_win (_ : P.Spec) : ∀ k ℓ, 2 ≤ k → k ≤ P.J → ℓ ≤ P.Lgrid →
    (P.ygrid k ℓ : ℝ) ∈ expWin P.Plog (log (P.Y k) - ℓ / (10 * P.ucap)) := by
  intro k ℓ _ _ _
  simp only [Params.ygrid]
  have h := FixedPoint.floor_mul_expDy_mem P.Plog (a := max 1 (P.Y k : ℚ)) (by positivity)
    (-((ℓ : ℚ) / (10 * P.ucap)))
  rw [log_max_one] at h
  push_cast at h
  exact h

/-- `E_q` lands in its window (Definition 2.7(4)): `E_q = 8m` with `m ∈ expWin(ln(√q/8) + 2Λ̂)`. -/
theorem Spec.E_win (_ : P.Spec) (q : ℕ) (hB : P.B < q) (_ : q ≤ P.Q0) :
    ∃ m : ℕ, P.Efun q = 8 * m ∧
      (m : ℝ) ∈ expWin P.Plog (log (sqrt q / 8) + 2 * P.Λ13h) :=
  ⟨_, rfl, eqEighth_mem _ _ (by omega)⟩

/-- `T_try(q, κ)` is computed to the window `[⌈x⌉, 2⌈x⌉]` (deviation (ttry-window) of
`docs/DEVIATIONS.md`). -/
theorem Spec.Ttry_win (hP : P.Spec) (q : ℕ) (_ : P.B < q) (_ : q ≤ P.Q0) (κ : ℝ)
    (hκ : κ = 2 ∨ κ = 2.75) : P.TtryLo q κ ≤ P.Tfun q κ ∧ P.Tfun q κ ≤ 2 * P.TtryLo q κ := by
  have hk : ((kappaQ κ : ℚ) : ℝ) = κ := by
    rcases hκ with rfl | rfl
    · simp [kappaQ]
    · rw [kappaQ, ite_eq_right (by norm_num)]; norm_num
  have hN : (0 : ℝ) ≤ log P.N := Real.log_natCast_nonneg _
  have h1 := (abs_le.1 hP.L1h_err).1
  have hL : (0 : ℝ) ≤ P.L1h + 1 := by
    linarith [show (2 : ℝ)⁻¹ ^ 25 ≤ 1 by norm_num]
  have h := ttryVal_win P.L1h P.Λ13h (P.Efun q) q (kappaQ κ) (by exact_mod_cast hL)
  rw [hk] at h
  exact h

end Params

/-- "For every sufficiently large `N` and every admissible parameter record for `N`". -/
def EvParams (Φ : Params → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ P : Params, P.Spec → N₀ ≤ P.N → Φ P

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

/-! ### Analytic-only auxiliary scales (Definition 2.7(4), never computed) -/

noncomputable def θls (N : ℝ) : ℝ := L13 N (-3 / 5)
noncomputable def TMel (N : ℝ) : ℝ := L13 N 1
noncomputable def Mpair (N : ℝ) : ℕ := ⌈L13 N (3 / 20)⌉₊
noncomputable def MG (N : ℝ) : ℕ := ⌈exp (30 * log (log N) ^ 2)⌉₊

end IntegerFactorization
