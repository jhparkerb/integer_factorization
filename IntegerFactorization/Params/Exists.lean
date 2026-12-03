import IntegerFactorization.Params.Defs

/-!
# Definition 2.7 is satisfiable (used by Lemma 2.8)

For every `N > N_alg` we build a parameter record by exact floor-rounding (dyadic
approximations `⌊x 2^k⌋ / 2^k`, integer roundings `⌈eˣ⌉`, `⌊eˣ⌋`) and check `Params.Spec`.
The record is assembled in four stages (`Params.scalarRecord`–`Params.ofN`), because the ladder
`Yfun`,
`W_cut`, `E_q`, the grid `y_{k,ℓ}` and `T_try` refer to derived parameters of the earlier fields.
-/

namespace IntegerFactorization

open Real

/-- Dyadic floor-rounding `⌊x 2^k⌋ / 2^k`. -/
noncomputable def dyRound (k : ℕ) (x : ℝ) : ℚ := (⌊x * 2 ^ k⌋ : ℚ) / 2 ^ k

theorem dyRound_dyadic (k : ℕ) (x : ℝ) : IsDyadic k (dyRound k x) := by
  unfold IsDyadic dyRound
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Rat.den_intCast _

theorem dyRound_err (k : ℕ) (x : ℝ) : |(dyRound k x : ℝ) - x| ≤ (2 : ℝ)⁻¹ ^ k := by
  unfold dyRound
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  push_cast
  have h1 := Int.floor_le (x * 2 ^ k)
  have h2 := Int.lt_floor_add_one (x * 2 ^ k)
  have he : (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k - x = ((⌊x * 2 ^ k⌋ : ℝ) - x * 2 ^ k) / 2 ^ k := by
    field_simp
  rw [he, abs_div, abs_of_pos hk, inv_pow, div_le_iff₀ hk, inv_mul_cancel₀ hk.ne', abs_le]
  constructor <;> linarith

theorem dyRound_err_of_le {k k' : ℕ} (h : k' ≤ k) (x : ℝ) :
    |(dyRound k x : ℝ) - x| ≤ (2 : ℝ)⁻¹ ^ k' :=
  (dyRound_err k x).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

theorem ceil_exp_mem (P : ℕ) (x : ℝ) : ((⌈exp x⌉₊ : ℕ) : ℝ) ∈ expWin P x := by
  have h1 := Nat.le_ceil (exp x)
  have h2 := Nat.ceil_lt_add_one (exp_pos x).le
  have hη : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
  have he := exp_pos x
  constructor <;> nlinarith

theorem floor_exp_mem (P : ℕ) (x : ℝ) : ((⌊exp x⌋₊ : ℕ) : ℝ) ∈ expWin P x := by
  have h1 := Nat.floor_le (exp_pos x).le
  have h2 := Nat.lt_floor_add_one (exp x)
  have hη : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
  have he := exp_pos x
  constructor <;> nlinarith

/-- Stage 1: the record without `Yfun`, `W_cut`, `E_q`, `y_{k,ℓ}`. -/
noncomputable def Params.scalarRecord (N : ℕ) : Params :=
  let L1h := dyRound 30 (log N)
  let L2h := dyRound 30 (log (log N))
  let Λ13h := dyRound 30 (Lambda13 N)
  let Λ23h := dyRound 30 (Lambda23 N)
  let Plog : ℕ := ⌈60 * L2h ^ 2 + 40⌉₊
  { N := N, L1h := L1h, L2h := L2h, Λ13h := Λ13h, Λ23h := Λ23h, Υh := dyRound 30 (Ups N)
    L1qh := dyRound 30 ((L1h : ℝ) ^ ((1 : ℝ) / 4))
    κ0h := dyRound Plog κ0
    lnh := fun x => dyRound Plog (log x)
    B := ⌈exp (18 * (Λ13h : ℝ))⌉₊
    G := ⌈exp (3 * (Λ23h : ℝ))⌉₊
    Mpre := ⌈exp (8 * (Λ23h : ℝ))⌉₊
    Kξ := ⌈exp (30 * (L2h : ℝ) ^ 2)⌉₊
    Wcut := 0, Yfun := fun _ => 0, ygrid := fun _ _ => 0, Efun := fun _ => 0
    Sskew := ⌈exp ((Λ13h : ℝ) / 2)⌉₊
    Mbins := ⌈exp (19 / 100 * (Λ13h : ℝ))⌉₊
    Mwed := ⌈exp (45 * (L2h : ℝ) ^ 2)⌉₊
    H0 := ⌈exp (21 / 5 * (Λ13h : ℝ))⌉₊
    K0 := ⌈exp (160 * (L2h : ℝ) ^ 2)⌉₊
    Egcd := ⌈exp (dyRound 30 ((L1h : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)⌉₊
    Kch := ⌈exp (8 / 15 * (Λ13h : ℝ))⌉₊
    Mcf := ⌈exp (log 16 + 3.1 * (Λ13h : ℝ))⌉₊
    Tout := ⌈exp (2 * (Λ13h : ℝ))⌉₊
    Tfun := fun _ _ => 0 }

/-- Stage 2: add `Yfun`, `W_cut`, `E_q`. -/
noncomputable def Params.ladderRecord (N : ℕ) : Params :=
  let P := Params.scalarRecord N
  { P with
    Yfun := fun j => ⌊exp ((3 / 4 : ℝ) ^ j * P.ℓQ)⌋₊
    Wcut := ⌈exp (log P.W - P.Λ23h)⌉₊
    Efun := fun q => 8 * ⌈exp (log (sqrt q / 8) + 2 * P.Λ13h)⌉₊ }

/-- Stage 3: add the tuned grid. -/
noncomputable def Params.gridRecord (N : ℕ) : Params :=
  let P := Params.ladderRecord N
  { P with ygrid := fun k ℓ => ⌊exp (log (P.Y k) - ℓ / (10 * P.ucap))⌋₊ }

/-- Stage 4: add the windowed `T_try` (the exact value, the lower end of its window). -/
noncomputable def Params.ofN (N : ℕ) : Params :=
  let P := Params.gridRecord N
  { P with Tfun := fun q κ => P.TtryLo q κ }

theorem Params.ofN_spec (N : ℕ) (hN : Nalg < N) : (Params.ofN N).Spec where
  N_gt := hN
  dyadic := ⟨dyRound_dyadic _ _, dyRound_dyadic _ _, dyRound_dyadic _ _, dyRound_dyadic _ _,
    dyRound_dyadic _ _⟩
  L1h_err := dyRound_err_of_le (by norm_num) _
  L2h_err := dyRound_err_of_le (by norm_num) _
  Λ13h_err := dyRound_err_of_le (by norm_num) _
  Λ23h_err := dyRound_err_of_le (by norm_num) _
  Υh_err := dyRound_err_of_le (by norm_num) _
  L1qh_err := dyRound_err_of_le (by norm_num) _
  κ0h_spec := ⟨dyRound_dyadic _ _, dyRound_err _ _⟩
  lnh_spec := fun x _ _ _ _ => ⟨dyRound_dyadic _ _, dyRound_err _ _⟩
  B_win := ceil_exp_mem _ _
  G_win := ceil_exp_mem _ _
  Mpre_win := ceil_exp_mem _ _
  Kξ_win := ceil_exp_mem _ _
  Wcut_win := ceil_exp_mem _ _
  Y_win := fun _ _ _ => floor_exp_mem _ _
  ygrid_win := fun _ _ _ _ _ => floor_exp_mem _ _
  E_win := fun _ _ _ => ⟨_, rfl, ceil_exp_mem _ _⟩
  Sskew_win := ceil_exp_mem _ _
  Mbins_win := ceil_exp_mem _ _
  Mwed_win := ceil_exp_mem _ _
  H0_win := ceil_exp_mem _ _
  K0_win := ceil_exp_mem _ _
  Egcd_win := ceil_exp_mem _ _
  Kch_win := ceil_exp_mem _ _
  Mcf_win := ceil_exp_mem _ _
  Tout_win := ceil_exp_mem _ _
  Ttry_win := fun _ _ _ _ _ => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by norm_num)⟩

end IntegerFactorization
