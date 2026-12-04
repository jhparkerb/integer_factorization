module

public import IntegerFactorization.Params.Defs

@[expose] public section

/-!
# Definition 2.7 is satisfiable (used by Lemma 2.8)

For every `N > N_alg` the parameter record `Params.ofN N` holds the values the algorithm of the
proof of Lemma 2.8 (PDF pp. 12–13) computes: `L̂₁`, `L̂₂`, `Λ̂_{1/3}`, `Λ̂_{2/3}`, `Υ̂`, `L̂₁^{1/4}`
from `ln N` and `ln ln N` in fixed point (`Params/Computed.lean`), `ln̂` and `κ̂₀` at precision
`P_log`, and every integer ceiling or floor of an exponential from `FixedPoint.expDy`, an
approximation of relative error `2^{−P_log}` (Definition 2.7(2)). `Params.ofN_spec` checks
`Params.Spec` from their error analysis (`Params/FixedPoint.lean`).
The record is assembled in three stages (`Params.scalarRecord`–`Params.ofN`), because the ladder
`Yfun`, `W_cut` and the grid `y_{k,ℓ}` refer to derived parameters of the earlier fields. `E_q`
and `T_try` are derived parameters (`Params.Efun`, `Params.Tfun`, from `Params/Values.lean`).
-/

namespace IntegerFactorization

open Real FixedPoint ParamsVal

/-- Stage 1: the record without `Yfun`, `W_cut`, `y_{k,ℓ}`. -/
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
    Wcut := 0, Yfun := fun _ => 0, ygrid := fun _ _ => 0
    Sskew := expCeil Plog (Λ13h / 2)
    Mbins := expCeil Plog (19 / 100 * Λ13h)
    Mwed := expCeil Plog (45 * L2h ^ 2)
    H0 := expCeil Plog (21 / 5 * Λ13h)
    K0 := expCeil Plog (160 * L2h ^ 2)
    Egcd := expCeil Plog (L1qhVal N)
    Kch := expCeil Plog (8 / 15 * Λ13h)
    Mcf := ⌈16 * expDy Plog (31 / 10 * Λ13h)⌉₊
    Tout := expCeil Plog (2 * Λ13h) }

/-- Stage 2: add `Yfun`, `W_cut`. -/
def Params.ladderRecord (N : ℕ) : Params :=
  let P := Params.scalarRecord N
  { P with
    Yfun := fun j => expFloor P.Plog ((3 / 4 : ℚ) ^ j * P.ℓQ)
    Wcut := ⌈(max 1 P.W : ℚ) * expDy P.Plog (-P.Λ23h)⌉₊ }

/-- Stage 3: add the tuned grid. -/
noncomputable def Params.ofN (N : ℕ) : Params :=
  let P := Params.ladderRecord N
  { P with ygrid := fun k ℓ =>
      ⌊(max 1 (P.Y k) : ℚ) * expDy P.Plog (-((ℓ : ℚ) / (10 * P.ucap)))⌋₊ }

theorem Params.ofN_spec (N : ℕ) (hN : Nalg < N) : (Params.ofN N).Spec := by
  set P := Params.ofN N with hP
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
  Tout_win := expCeil_mem _ _ (by push_cast; rfl) }

end IntegerFactorization
