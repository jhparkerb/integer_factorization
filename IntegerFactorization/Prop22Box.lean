import IntegerFactorization.Prop22LLL

/-!
# Proposition 2.2(1′) and 2.2(2) — fundamental parallelepiped and box counts on cosets
(`paper.txt:480–501`, proof `4016–4106`) — items P2.2(1′), P2.2(2)
-/

namespace IntegerFactorization

open Finset

variable {n : ℕ}

/-- `polyForm` as a `ℤ`-linear map. -/
noncomputable def polyFormLin (N m : ℤ) : (Fin n → ℤ) →ₗ[ℤ] ZMod N.toNat :=
  AddMonoidHom.toIntLinearMap
    { toFun := polyForm N m
      map_zero' := by simp [polyForm]
      map_add' := by intro x y; simp [polyForm, Finset.sum_add_distrib, add_mul] }

theorem polyFormLin_apply (N m : ℤ) (h : Fin n → ℤ) : polyFormLin N m h = polyForm N m h := rfl

theorem mem_ker_polyFormLin (N m : ℤ) (hN : 0 < N) (h : Fin n → ℤ) :
    h ∈ LinearMap.ker (polyFormLin N m) ↔ InLambda N m h := by
  rw [LinearMap.mem_ker, polyFormLin_apply, InLambda, polyForm, ← Int.cast_sum,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.toNat_of_nonneg hN.le]

/-- **P2.2(1′)**, determinant part: a `ℤ`-basis of `Λₙ` has `|det| = N`. -/
theorem lambda_det (N m : ℤ) (hN : 0 < N) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hind : LinearIndependent ℤ B) : |(Matrix.of B).det| = N := by
  set Λ := LinearMap.ker (polyFormLin (n := n) N m)
  let v : Fin n → Λ := fun i => ⟨B i, (mem_ker_polyFormLin N m hN _).2 (hmem i)⟩
  have hv : LinearIndependent ℤ v := LinearIndependent.of_comp Λ.subtype hind
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨c, hc⟩ := hspan x ((mem_ker_polyFormLin N m hN _).1 hx)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, v]
    funext s; rw [hc s]; simp [Finset.sum_apply]
  let bN := Module.Basis.mk hv hsp
  have h1 := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) Λ bN
  have hcomp : ((↑) ∘ bN : Fin n → Fin n → ℤ) = B := by
    funext i; simp [bN, v]
  rw [hcomp, Pi.basisFun_det_apply] at h1
  have hq : Nat.card ((Fin n → ℤ) ⧸ Λ) = N.toNat := by
    rw [Nat.card_congr ((polyFormLin N m).quotKerEquivOfSurjective
      (polyForm_surjective N m hn)).toEquiv, Nat.card_zmod]
  rw [hq] at h1
  rw [Int.abs_eq_natAbs, h1, Int.toNat_of_nonneg hN.le]

/-- **P2.2(1′)** For a `(3/4)`-LLL-reduced basis `(b_j)` of `Λ_n` (hypotheses of `prop22_LLL`),
`Vol(P_n) = |det B| = N` and `sup_{z ∈ P_n} ‖z‖_∞ ≤ n 2^{(n+1)/2} G`. -/
theorem prop22_parallelepiped (N G g₀ g₁ m : ℤ) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hli : LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))))
    (hLLL : LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n)))) :
    |(Matrix.of B).det| = N ∧
    ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * G := by
  have hind : LinearIndependent ℤ B := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    have := hli (fun i => (g i : ℝ)) (by
      ext s
      have := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
      exact_mod_cast this) i
    exact_mod_cast this
  refine ⟨lambda_det N m hN (by omega) B hmem hspan hind, ?_⟩
  intro θ hθ s
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG
  set K : ℝ := 2 ^ (((n : ℝ) + 1) / 2)
  have hK : K ^ 2 = 2 ^ (n + 1) := by
    simp only [K]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (((n : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hK0 : 0 < K := by positivity
  have hrow : ∀ j, |(B j s : ℝ)| ≤ 2 * K * G := by
    intro j
    have h := prop22_LLL N G g₀ g₁ m hn hG hg₀ hg₁ hcop hm hbig hN B hspan hli hLLL j
    set b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun s => (B j s : ℝ))
    have hbs : |(B j s : ℝ)| ≤ ‖b‖ := by
      have := PiLp.norm_apply_le b s; simpa [b] using this
    have h2 : ‖b‖ ^ 2 ≤ (2 * K * G) ^ 2 := by
      refine h.trans (le_of_eq ?_)
      rw [show (2 * K * (G : ℝ)) ^ 2 = 4 * K ^ 2 * G ^ 2 by ring, hK]
      have : (2 : ℝ) ^ (n - 1) * 16 = 2 ^ 2 * 2 ^ (n + 1) := by
        rw [← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
      linear_combination (G : ℝ) ^ 2 * this
    have : ‖b‖ ≤ 2 * K * G := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    linarith
  calc |∑ j, θ j * (B j s : ℝ)| ≤ ∑ j, |θ j * (B j s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (1 / 2) * (2 * K * G) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        have : |θ j| ≤ 1 / 2 := abs_le.2 ⟨(hθ j).1, (hθ j).2.le⟩
        exact mul_le_mul this (hrow j) (abs_nonneg _) (by norm_num)
    _ = n * K * G := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **P2.2(2)** box counts on arbitrary cosets: for a box `B₀ = ∏ [A_i, B_i]` with
`W_min ≥ 16 d₀ η`, `η = d₀ 2^{(d₀+1)/2} G`, and every residue `r_N`,
`(M₀/N)(1 − 6d₀η/W_min) ≤ |L_{d₀,N}(r_N) ∩ B₀| ≤ (M₀/N)(1 + 16d₀η/(3W_min))`. -/
theorem prop22_box (N G g₀ g₁ m : ℤ) (d₀ : ℕ) (hN : 3 ≤ N) (hd : 2 ≤ d₀) (hG : 2 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hcopN : IsCoprime g₁ N) (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (d₀ - 1))
    (A Bd : Fin d₀ → ℤ) (hAB : ∀ i, A i < Bd i) (rN : ℤ) :
    let η : ℝ := d₀ * 2 ^ (((d₀ : ℝ) + 1) / 2) * G
    let Wmin : ℤ := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) fun i => Bd i - A i
    let M₀ : ℤ := ∏ i, (Bd i - A i + 1)
    let cnt : ℕ := ((Fintype.piFinset fun i => Icc (A i) (Bd i)).filter
      fun c => N ∣ ∑ i : Fin d₀, c i * m ^ (i : ℕ) - rN).card
    16 * d₀ * η ≤ Wmin →
    (M₀ : ℝ) / N * (1 - 6 * d₀ * η / Wmin) ≤ cnt ∧
      (cnt : ℝ) ≤ (M₀ : ℝ) / N * (1 + 16 * d₀ * η / (3 * Wmin)) := by
  sorry

end IntegerFactorization
