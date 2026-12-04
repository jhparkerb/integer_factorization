module

public import IntegerFactorization.Prop24

@[expose] public section

/-!
# Box averages and window averages (generic layer of Proposition 2.4)  [unbuilt draft]

`boxEf n W₀ F` is the expectation of `F(w)` over `w ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`. For
`F(w) = f(S_n(w))` (`boxS`), Proposition 2.4 turns it into a convex combination of window
averages `winAvg f R = (2R+1)^{-1} ∑_{|z| ≤ R} f(z)`, `R ≤ R_n`; `box_window` is the
resulting two-sided bound when the window averages are controlled for `R ∈ [R_min, R_n]`
(PDF p. 36: "splitting at `R_min`").
-/

namespace IntegerFactorization

open Finset

/-- The box `[−W₀,W₀]^{n+1} ∩ ℤ^{n+1}`. -/
abbrev boxZ (n W₀ : ℕ) : Finset (Fin (n + 1) → ℤ) := LinearFormSum.box W₀ n

/-- `R_n = W₀ ∑ |a|ⁱ|b|^{n−i}` (Proposition 2.4). -/
def boxRn (n : ℕ) (a b : ℤ) (W₀ : ℕ) : ℕ :=
  W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat

/-- `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}` (Proposition 2.4). -/
abbrev boxS (n : ℕ) (a b : ℤ) (w : Fin (n + 1) → ℤ) : ℤ := LinearFormSum.S a b n w

/-- `E_w F(w)` for `w` uniform in the box. -/
noncomputable def boxEf (n W₀ : ℕ) (F : (Fin (n + 1) → ℤ) → ℝ) : ℝ :=
  (∑ w ∈ boxZ n W₀, F w) / ((2 * (W₀ : ℝ) + 1) ^ (n + 1))

/-- Window average `(2R+1)^{-1} ∑_{|z| ≤ R} f(z)`. -/
noncomputable def winAvg (f : ℤ → ℝ) (R : ℕ) : ℝ :=
  1 / (2 * (R : ℝ) + 1) * ∑ z ∈ Finset.Icc (-(R : ℤ)) R, f z

/-- `η = 9n(n+1)C/W₀`, the error of Proposition 2.4. -/
noncomputable def boxEta (n : ℕ) (a b : ℤ) (W₀ : ℕ) : ℝ :=
  9 * n * (n + 1) * ((max |a| |b| : ℤ) : ℝ) / W₀

/-- `ρ = (2R_min+1)/(2W₀Cⁿ)`, the weight of the windows below `R_min`. -/
noncomputable def boxRho (n : ℕ) (a b : ℤ) (W₀ Rmin : ℕ) : ℝ :=
  (2 * (Rmin : ℝ) + 1) / (2 * W₀ * ((max |a| |b| : ℤ) : ℝ) ^ n)

theorem card_boxZ (n W₀ : ℕ) : (boxZ n W₀).card = (2 * W₀ + 1) ^ (n + 1) := by
  unfold boxZ LinearFormSum.box
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem card_boxZ_real (n W₀ : ℕ) : ((boxZ n W₀).card : ℝ) = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
  rw [card_boxZ]; push_cast; ring

theorem boxEf_nonneg (n W₀ : ℕ) {F : (Fin (n + 1) → ℤ) → ℝ} (hF : ∀ w, 0 ≤ F w) :
    0 ≤ boxEf n W₀ F :=
  div_nonneg (Finset.sum_nonneg fun w _ => hF w) (by positivity)

theorem boxEf_le_one (n W₀ : ℕ) {F : (Fin (n + 1) → ℤ) → ℝ} (hF : ∀ w, F w ≤ 1) :
    boxEf n W₀ F ≤ 1 := by
  unfold boxEf
  have hK : (0 : ℝ) < (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by positivity
  rw [div_le_one hK]
  calc ∑ w ∈ boxZ n W₀, F w ≤ ∑ w ∈ boxZ n W₀, (1 : ℝ) := Finset.sum_le_sum fun w _ => hF w
    _ = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
        rw [Finset.sum_const, card_boxZ]
        simp

theorem winAvg_nonneg {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z) (R : ℕ) : 0 ≤ winAvg f R :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hf z)

theorem winAvg_le_one {f : ℤ → ℝ} (hf : ∀ z, f z ≤ 1) (R : ℕ) : winAvg f R ≤ 1 := by
  unfold winAvg
  have h : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, f z ≤ 2 * (R : ℝ) + 1 := by
    calc ∑ z ∈ Finset.Icc (-(R : ℤ)) R, f z ≤ ∑ z ∈ Finset.Icc (-(R : ℤ)) R, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => hf z
      _ = 2 * (R : ℝ) + 1 := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
          rw [this]; push_cast; ring
  have hp : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hp]
  linarith

theorem boxS_neg (n : ℕ) (a b : ℤ) (w : Fin (n + 1) → ℤ) :
    boxS n a (-b) w = ∑ i : Fin (n + 1), w i * (a ^ (i : ℕ) * b ^ (n - (i : ℕ))) := by
  unfold boxS LinearFormSum.S LinearFormSum.coef
  simp only [neg_neg]

theorem boxEta_nonneg (n : ℕ) (a b : ℤ) (W₀ : ℕ) : 0 ≤ boxEta n a b W₀ := by
  unfold boxEta
  have : (0 : ℝ) ≤ ((max |a| |b| : ℤ) : ℝ) :=
    Int.cast_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
  positivity

theorem boxRho_nonneg (n : ℕ) (a b : ℤ) (W₀ Rmin : ℕ) : 0 ≤ boxRho n a b W₀ Rmin := by
  unfold boxRho
  have : (0 : ℝ) ≤ ((max |a| |b| : ℤ) : ℝ) :=
    Int.cast_nonneg (le_trans (abs_nonneg a) (le_max_left _ _))
  positivity

/-- **Box average through windows.** If `f : ℤ → [0,1]` has window averages in `[lo, hi]` for all
`R ∈ [R_min, R_n]` (`lo ≥ 0`; `R_min = 0` is allowed), then
`lo(1 − η − ρ) − η ≤ E_w f(S_n(w)) ≤ hi(1 + η + ρ) + η`. -/
theorem box_window (n : ℕ) (a b : ℤ) (W₀ : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Int.gcd a b = 1) (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀) (Rmin : ℕ)
    (hRn : Rmin ≤ boxRn n a b W₀) (f : ℤ → ℝ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (lo hi : ℝ) (hlo : 0 ≤ lo)
    (hwin : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn n a b W₀ → lo ≤ winAvg f R ∧ winAvg f R ≤ hi) :
    boxEf n W₀ (fun w => f (boxS n a b w)) ≤
        hi * (1 + boxEta n a b W₀ + boxRho n a b W₀ Rmin) + boxEta n a b W₀ ∧
      lo * (1 - boxEta n a b W₀ - boxRho n a b W₀ Rmin) - boxEta n a b W₀ ≤
        boxEf n W₀ (fun w => f (boxS n a b w)) := by
  obtain ⟨-, q, -, -, -, hanti, hsupp, -, hq0, hlayer, hmass, hlow⟩ :=
    prop_2_4 n a b W₀ hn ha hb hab hW
  -- restate the pieces of Proposition 2.4 in our vocabulary
  have hq_anti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → q y ≤ q x := fun x y hx hxy =>
    hanti (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans hxy)) hxy
  have hq_zero : ∀ x : ℝ, ((boxRn n a b W₀ : ℕ) : ℝ) < |x| → q x = 0 := hsupp
  have hq0' : q 0 ≤ 1 / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) := hq0
  have hlayer' : ∀ g : ℤ → ℝ, (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
      |boxEf n W₀ (fun w => g (boxS n a b w)) -
          ∑ R ∈ Finset.range (boxRn n a b W₀ + 1),
            (q (R : ℝ) - q ((R : ℝ) + 1)) * ∑ z ∈ Finset.Icc (-(R : ℤ)) R, g z| ≤
        boxEta n a b W₀ := hlayer
  have hmass' : |∑ R ∈ Finset.range (boxRn n a b W₀ + 1),
      (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) - 1| ≤ boxEta n a b W₀ := hmass
  have hlow' : ∀ R₀ : ℕ, 1 ≤ R₀ → ∑ R ∈ Finset.range R₀,
      (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) ≤
        (R₀ : ℝ) / (W₀ * ((max |a| |b| : ℤ) : ℝ) ^ n) := hlow
  -- positivity of the parameters
  have hC1 : (1 : ℤ) ≤ max |a| |b| := le_max_of_le_left (Int.one_le_abs ha)
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hW4 : (4 : ℤ) ≤ W₀ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hC1)]
  have hW0 : (0 : ℝ) < W₀ := by
    have : 0 < W₀ := by omega
    exact_mod_cast this
  have hCpos : (0 : ℝ) < ((max |a| |b| : ℤ) : ℝ) := Int.cast_pos.2 (lt_of_lt_of_le one_pos hC1)
  have hWne : (W₀ : ℝ) ≠ 0 := hW0.ne'
  have hCne : ((max |a| |b| : ℤ) : ℝ) ^ n ≠ 0 := pow_ne_zero n hCpos.ne'
  have hDpos : (0 : ℝ) < 2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n := by
    have := mul_pos hW0 (pow_pos hCpos n)
    linarith
  have hD2pos : (0 : ℝ) < 2 * ((W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) := by
    have := mul_pos hW0 (pow_pos hCpos n)
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ R : ℕ, T R = ∑ z ∈ Finset.Icc (-(R : ℤ)) R, f z :=
    ⟨fun R => ∑ z ∈ Finset.Icc (-(R : ℤ)) R, f z, fun R => rfl⟩
  have hΔ0 : ∀ R : ℕ, 0 ≤ q (R : ℝ) - q ((R : ℝ) + 1) := by
    intro R
    have := hq_anti (R : ℝ) ((R : ℝ) + 1) (Nat.cast_nonneg R) (by linarith)
    linarith
  have hT0 : ∀ R : ℕ, 0 ≤ T R := fun R => by
    rw [hT]; exact Finset.sum_nonneg fun z _ => (hf z).1
  have hTmono : ∀ R R' : ℕ, R ≤ R' → T R ≤ T R' := by
    intro R R' h
    have h' : (R : ℤ) ≤ R' := by exact_mod_cast h
    rw [hT, hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) (by omega)) fun z _ _ => (hf z).1
  have hTw : ∀ R : ℕ, T R = (2 * (R : ℝ) + 1) * winAvg f R := by
    intro R
    have : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [hT]
    unfold winAvg
    rw [← mul_assoc, mul_one_div_cancel this, one_mul]
  have hw0 : ∀ R : ℕ, 0 ≤ winAvg f R := fun R =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => (hf z).1)
  have hhi0 : 0 ≤ hi := (hw0 Rmin).trans (hwin Rmin le_rfl hRn).2
  have hqRmin : 0 ≤ q (Rmin : ℝ) := by
    have h1 : q ((boxRn n a b W₀ : ℝ) + 1) = 0 := by
      apply hq_zero
      rw [abs_of_nonneg (by positivity)]
      linarith
    have hRnR : (Rmin : ℝ) ≤ (boxRn n a b W₀ : ℝ) := by exact_mod_cast hRn
    have h2 := hq_anti (Rmin : ℝ) ((boxRn n a b W₀ : ℝ) + 1) (Nat.cast_nonneg _) (by linarith)
    linarith
  have htel : ∀ m : ℕ, ∑ R ∈ Finset.range m, (q (R : ℝ) - q ((R : ℝ) + 1)) = q 0 - q (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  -- splitting at `R_min`
  have hsplit : ∀ F : ℕ → ℝ, ∑ R ∈ Finset.range (boxRn n a b W₀ + 1), F R =
      ∑ R ∈ Finset.range Rmin, F R + ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1), F R := by
    intro F
    exact (Finset.sum_range_add_sum_Ico F (by omega)).symm
  have hw2 : ∀ R : ℕ, 0 ≤ (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) := fun R =>
    mul_nonneg (by positivity) (hΔ0 R)
  have hSlow0 : 0 ≤ ∑ R ∈ Finset.range Rmin, (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) :=
    Finset.sum_nonneg fun R _ => hw2 R
  have hSlow : ∑ R ∈ Finset.range Rmin, (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) ≤
      (Rmin : ℝ) / (W₀ * ((max |a| |b| : ℤ) : ℝ) ^ n) := by
    rcases Nat.eq_zero_or_pos Rmin with h0 | h0
    · subst h0; simp
    · exact hlow' Rmin h0
  obtain ⟨hmass1, hmass2⟩ := abs_le.1 hmass'
  have hSfull := hsplit fun R => (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1))
  -- the relation between `ρ'` and `ρ`
  have hρ : (Rmin : ℝ) / ((W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) ≤ boxRho n a b W₀ Rmin := by
    unfold boxRho
    have h2 : (2 * (Rmin : ℝ) + 1) / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) =
        (Rmin : ℝ) / ((W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) +
          1 / (2 * ((W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n)) := by
      field_simp
    rw [h2]
    have : 0 ≤ 1 / (2 * ((W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n)) := (one_div_pos.2 hD2pos).le
    linarith
  -- the layer-cake identity for `f`
  have hlay2 : |boxEf n W₀ (fun w => f (boxS n a b w)) -
      ∑ R ∈ Finset.range (boxRn n a b W₀ + 1), (q (R : ℝ) - q ((R : ℝ) + 1)) * T R| ≤
        boxEta n a b W₀ := by
    simp only [hT]
    exact hlayer' f hf
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlay2
  have hLsplit := hsplit fun R => (q (R : ℝ) - q ((R : ℝ) + 1)) * T R
  -- low part of the layer sum
  have hLlow_nn : 0 ≤ ∑ R ∈ Finset.range Rmin, (q (R : ℝ) - q ((R : ℝ) + 1)) * T R :=
    Finset.sum_nonneg fun R _ => mul_nonneg (hΔ0 R) (hT0 R)
  have hLhigh_nn : 0 ≤ ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1),
      (q (R : ℝ) - q ((R : ℝ) + 1)) * T R :=
    Finset.sum_nonneg fun R _ => mul_nonneg (hΔ0 R) (hT0 R)
  have hLlow_le : ∑ R ∈ Finset.range Rmin, (q (R : ℝ) - q ((R : ℝ) + 1)) * T R ≤
      boxRho n a b W₀ Rmin * hi := by
    have h1 : ∑ R ∈ Finset.range Rmin, (q (R : ℝ) - q ((R : ℝ) + 1)) * T R ≤
        ∑ R ∈ Finset.range Rmin, (q (R : ℝ) - q ((R : ℝ) + 1)) * T Rmin :=
      Finset.sum_le_sum fun R hR =>
        mul_le_mul_of_nonneg_left (hTmono R Rmin (Finset.mem_range.1 hR).le) (hΔ0 R)
    rw [← Finset.sum_mul, htel] at h1
    have h2 : (q 0 - q (Rmin : ℝ)) * T Rmin ≤ q 0 * T Rmin :=
      mul_le_mul_of_nonneg_right (by linarith) (hT0 Rmin)
    have h3 : q 0 * T Rmin ≤ 1 / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) * T Rmin :=
      mul_le_mul_of_nonneg_right hq0' (hT0 Rmin)
    have h4 : T Rmin ≤ (2 * (Rmin : ℝ) + 1) * hi := by
      rw [hTw]
      exact mul_le_mul_of_nonneg_left (hwin Rmin le_rfl hRn).2 (by positivity)
    have h5 : 1 / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) * T Rmin ≤
        1 / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) * ((2 * (Rmin : ℝ) + 1) * hi) :=
      mul_le_mul_of_nonneg_left h4 (one_div_pos.2 hDpos).le
    have h6 : 1 / (2 * (W₀ : ℝ) * ((max |a| |b| : ℤ) : ℝ) ^ n) * ((2 * (Rmin : ℝ) + 1) * hi) =
        boxRho n a b W₀ Rmin * hi := by
      unfold boxRho
      ring
    linarith
  -- high part: termwise comparison with the window bounds
  have hLhigh_up : ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1),
      (q (R : ℝ) - q ((R : ℝ) + 1)) * T R ≤
      hi * ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1),
        (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hR
    have hw := (hwin R h1 (by omega)).2
    rw [hTw]
    nlinarith [mul_nonneg (hw2 R) (sub_nonneg.2 hw)]
  have hLhigh_lo : lo * ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1),
      (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) ≤
      ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1), (q (R : ℝ) - q ((R : ℝ) + 1)) * T R := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hR
    have hw := (hwin R h1 (by omega)).1
    rw [hTw]
    nlinarith [mul_nonneg (hw2 R) (sub_nonneg.2 hw)]
  have hη0 : 0 ≤ boxEta n a b W₀ := boxEta_nonneg n a b W₀
  have hShle : ∑ R ∈ Finset.Ico Rmin (boxRn n a b W₀ + 1),
      (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) ≤ 1 + boxEta n a b W₀ := by
    linarith
  have hShge : 1 - boxEta n a b W₀ - boxRho n a b W₀ Rmin ≤ ∑ R ∈
      Finset.Ico Rmin (boxRn n a b W₀ + 1),
      (2 * (R : ℝ) + 1) * (q (R : ℝ) - q ((R : ℝ) + 1)) := by
    linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hShle hhi0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hShge hlo
    linarith

/-- The polynomial identity behind `(βX − αY)·Q`: for `qq` a coefficient sequence, the vector
`(dirF)ᵢ = β qq(i−1) − α qq(i)` satisfies `∑ᵢ dirFᵢ xⁱ y^{n+1−i} = (βx − αy) ∑ⱼ qq j xʲ y^{n−j}`. -/
theorem dirF_sum (n : ℕ) (α β : ℤ) (qq : ℕ → ℤ) (x y : ℤ) :
    ∑ i ∈ Finset.range (n + 1 + 1),
      ((if 1 ≤ i then β * qq (i - 1) else 0) - (if i < n + 1 then α * qq i else 0)) *
        x ^ i * y ^ (n + 1 - i) =
      (β * x - α * y) * ∑ j ∈ Finset.range (n + 1), qq j * x ^ j * y ^ (n - j) := by
  have hA : ∑ i ∈ Finset.range (n + 1 + 1),
      (if 1 ≤ i then β * qq (i - 1) else 0) * x ^ i * y ^ (n + 1 - i) =
      ∑ j ∈ Finset.range (n + 1), β * x * (qq j * x ^ j * y ^ (n - j)) := by
    rw [Finset.sum_range_succ']
    have h0 : (if 1 ≤ 0 then β * qq (0 - 1) else 0) * x ^ 0 * y ^ (n + 1 - 0) = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : 1 ≤ j + 1 := by omega
    have h2 : j + 1 - 1 = j := by omega
    have h3 : n + 1 - (j + 1) = n - j := by omega
    rw [ite_eq_left h1, h2, h3]
    ring
  have hB : ∑ i ∈ Finset.range (n + 1 + 1),
      (if i < n + 1 then α * qq i else 0) * x ^ i * y ^ (n + 1 - i) =
      ∑ j ∈ Finset.range (n + 1), α * y * (qq j * x ^ j * y ^ (n - j)) := by
    rw [Finset.sum_range_succ]
    have h0 : (if n + 1 < n + 1 then α * qq (n + 1) else 0) * x ^ (n + 1) * y ^ (n + 1 - (n + 1))
        = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : j < n + 1 := Finset.mem_range.1 hj
    have h3 : n + 1 - j = (n - j) + 1 := by omega
    rw [ite_eq_left h1, h3]
    ring
  have e1 : ∑ i ∈ Finset.range (n + 1 + 1),
      ((if 1 ≤ i then β * qq (i - 1) else 0) - (if i < n + 1 then α * qq i else 0)) *
        x ^ i * y ^ (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1 + 1),
        (if 1 ≤ i then β * qq (i - 1) else 0) * x ^ i * y ^ (n + 1 - i) -
      ∑ i ∈ Finset.range (n + 1 + 1),
        (if i < n + 1 then α * qq i else 0) * x ^ i * y ^ (n + 1 - i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, hA, hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end IntegerFactorization
