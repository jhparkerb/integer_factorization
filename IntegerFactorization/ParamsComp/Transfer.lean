import IntegerFactorization.Params.Defs

/-!
# Lemma 2.8(0): `Spec` depends only on the specified part of the function fields

If `I.Spec` and `P` agrees with `I` in all scalar fields, and its function fields agree with
those of `I` where `Spec` (and the derived `ℓ_Q`, `ℓ_B`, `J`, `Y_j`) looks at them, then `P.Spec`.
-/

namespace IntegerFactorization.ParamsComp

open Real

/-- Domain of `lnh_spec`. -/
def LnDom (N : ℕ) (x : ℚ) : Prop :=
  2 ≤ x ∧ x ≤ (N : ℚ) ^ 2 ∧ x.num ≤ (N : ℤ) ^ 2 ∧ x.den ≤ N ^ 2

/-- The derived quantities of the modified record agree with those of `I`. -/
theorem transfer_derived (I : Params) (l : ℚ → ℚ) (Y' : ℕ → ℕ) (g' : ℕ → ℕ → ℕ)
    (E' : ℕ → ℕ) (T' : ℕ → ℝ → ℕ)
    (hlQ : l (max 2 (I.Q0 : ℚ)) = I.lnh (max 2 (I.Q0 : ℚ)))
    (hlB : l (max 2 (I.B : ℚ)) = I.lnh (max 2 (I.B : ℚ))) :
    let P : Params := { I with lnh := l, Yfun := Y', ygrid := g', Efun := E', Tfun := T' }
    P.Q0 = I.Q0 ∧ P.B = I.B ∧ P.ℓQ = I.ℓQ ∧ P.J = I.J ∧ P.Lgrid = I.Lgrid := by
  intro P
  have hQ0 : P.Q0 = I.Q0 := rfl
  have hlQ' : P.ℓQ = I.ℓQ := by
    unfold Params.ℓQ; rw [hQ0]; exact hlQ
  have hlB' : P.ℓB = I.ℓB := by
    unfold Params.ℓB; exact hlB
  refine ⟨hQ0, rfl, hlQ', ?_, ?_⟩
  · unfold Params.J; rw [hlQ', hlB']
  · unfold Params.Lgrid; rw [hlQ']; rfl

theorem spec_transfer(I : Params) (hI : I.Spec) (l : ℚ → ℚ) (Y' : ℕ → ℕ) (g' : ℕ → ℕ → ℕ)
    (E' : ℕ → ℕ) (T' : ℕ → ℝ → ℕ)
    (hl : ∀ x, LnDom I.N x → l x = I.lnh x)
    (hlQ : l (max 2 (I.Q0 : ℚ)) = I.lnh (max 2 (I.Q0 : ℚ)))
    (hlB : l (max 2 (I.B : ℚ)) = I.lnh (max 2 (I.B : ℚ)))
    (hY : ∀ j, 1 ≤ j → j < I.J → Y' j = I.Yfun j)
    (hg : ∀ k ℓ, 2 ≤ k → k ≤ I.J → ℓ ≤ I.Lgrid → g' k ℓ = I.ygrid k ℓ)
    (hE : ∀ q, I.B < q → q ≤ I.Q0 → E' q = I.Efun q)
    (hT : ∀ q κ, I.B < q → q ≤ I.Q0 → (κ = 2 ∨ κ = 2.75) → T' q κ = I.Tfun q κ) :
    ({ I with lnh := l, Yfun := Y', ygrid := g', Efun := E', Tfun := T' } : Params).Spec := by
  set P : Params := { I with lnh := l, Yfun := Y', ygrid := g', Efun := E', Tfun := T' } with hPdef
  have hQ0 : P.Q0 = I.Q0 := rfl
  have hPl : P.Plog = I.Plog := rfl
  have hlQ' : P.ℓQ = I.ℓQ := by
    unfold Params.ℓQ; rw [hQ0]; exact hlQ
  have hlB' : P.ℓB = I.ℓB := by
    unfold Params.ℓB; exact hlB
  have hJ : P.J = I.J := by
    unfold Params.J; rw [hlQ', hlB']
  have hLg : P.Lgrid = I.Lgrid := by
    unfold Params.Lgrid; rw [hlQ']; rfl
  have hu : P.ucap = I.ucap := rfl
  have hBP : P.B = I.B := rfl
  have hY2 : ∀ k, k ≤ I.J → P.Y k = I.Y k := by
    intro k hk
    unfold Params.Y
    rw [hJ]
    by_cases h0 : k = 0
    · simp [h0]; rfl
    · by_cases h1 : k < I.J
      · simp only [h0, h1, ite_false, ite_true]
        exact hY k (by omega) h1
      · simp only [h0, h1, ite_false]; rfl
  refine
    { N_gt := hI.N_gt, dyadic := hI.dyadic, L1h_err := hI.L1h_err, L2h_err := hI.L2h_err,
      Λ13h_err := hI.Λ13h_err, Λ23h_err := hI.Λ23h_err, Υh_err := hI.Υh_err,
      L1qh_err := hI.L1qh_err, κ0h_spec := hI.κ0h_spec, lnh_spec := ?_,
      B_win := hI.B_win, G_win := hI.G_win, Mpre_win := hI.Mpre_win, Kξ_win := hI.Kξ_win,
      Wcut_win := hI.Wcut_win, Y_win := ?_, ygrid_win := ?_, E_win := ?_,
      Sskew_win := hI.Sskew_win, Mbins_win := hI.Mbins_win, Mwed_win := hI.Mwed_win,
      H0_win := hI.H0_win, K0_win := hI.K0_win, Egcd_win := hI.Egcd_win,
      Kch_win := hI.Kch_win, Mcf_win := hI.Mcf_win, Ttry_win := ?_ }
  · intro x h1 h2 h3 h4
    have := hI.lnh_spec x h1 h2 h3 h4
    show IsDyadic I.Plog (l x) ∧ |((l x : ℚ) : ℝ) - log x| ≤ 2⁻¹ ^ I.Plog
    rw [hl x ⟨h1, h2, h3, h4⟩]; exact this
  · intro j h1 h2
    rw [hJ] at h2
    have := hI.Y_win j h1 h2
    show (Y' j : ℝ) ∈ expWin I.Plog ((3 / 4 : ℝ) ^ j * (P.ℓQ : ℝ))
    rw [hlQ', hY j h1 h2]; exact this
  · intro k ℓ h1 h2 h3
    rw [hJ] at h2
    rw [hLg] at h3
    have := hI.ygrid_win k ℓ h1 h2 h3
    show (g' k ℓ : ℝ) ∈ expWin I.Plog (log (P.Y k) - ℓ / (10 * (P.ucap : ℝ)))
    rw [hY2 k h2, hu, hg k ℓ h1 h2 h3]; exact this
  · intro q h1 h2
    obtain ⟨m, hm, hmw⟩ := hI.E_win q h1 h2
    exact ⟨m, by rw [← hE q h1 h2] at hm; exact hm, hmw⟩
  · intro q h1 h2 κ hκ
    have h := hI.Ttry_win q h1 h2 κ hκ
    have e : P.TtryLo q κ = I.TtryLo q κ := by
      unfold Params.TtryLo
      show _ = _
      rw [show P.Efun q = I.Efun q from hE q h1 h2]
    rw [e]
    show I.TtryLo q κ ≤ T' q κ ∧ T' q κ ≤ 2 * I.TtryLo q κ
    rw [hT q κ h1 h2 hκ]; exact h

end IntegerFactorization.ParamsComp
