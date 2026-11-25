import IntegerFactorization.Asymp.LNotation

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

open Real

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

/-- **L2.8(S)** Definition 2.7 is satisfiable: for every `N > N_alg` there is an admissible
record. (The algorithmic version, with `(ln N)^{O(1)}` cost, is `lemma_2_8_0` in
`ParamsComp.lean`.) -/
theorem Params.exists_spec (N : ℕ) (hN : Nalg < N) : ∃ P : Params, P.N = N ∧ P.Spec := by
  sorry

/-- **L2.8(1)** -/
theorem lemma_2_8_1 : EvParams fun P =>
    9 ≤ P.d ∧ Odd P.d ∧ 10 ≤ P.r0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  sorry

/-- **L2.8(1)**, asymptotic part: `d = (½ + o(1))Υ`, `ln Q₀ = (⅓ + o(1))Λ_{2/3}`. -/
theorem lemma_2_8_1_asymp (ε : ℝ) (hε : 0 < ε) : EvParams fun P =>
    |(P.d : ℝ) / Ups P.N - 1 / 2| ≤ ε ∧ |log P.Q0 / Lambda23 P.N - 1 / 3| ≤ ε := by
  sorry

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
