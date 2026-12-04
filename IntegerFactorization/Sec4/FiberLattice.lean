module

public import IntegerFactorization.Prop22Box

@[expose] public section

/-!
# The sublattice `Λ_{n,q} = Λ_n ∩ L_q` of `L4.2(3)(b)` (PDF p. 31)

`Λ_{n,q} = {u : N ∣ ∑ uⱼ mʲ, q₁ ∣ ∑ uⱼ ρʲ}` is, by the Chinese remainder theorem, the lattice
`{u : N q₁ ∣ ∑ uⱼ μʲ}` with `μ ≡ m (N)`, `μ ≡ ρ (q₁)`; it contains `q₁ Λ_n`, so the dual bound of
Prop. 2.2(1) gives an LLL basis with `sup_{z ∈ P} ‖z‖_∞ ≤ n 2^{(n+1)/2} q₁ G`. Consequences:
every residue class has a representative of that size (`short_rep_sub`), and box counts
(`card_classBox_le`).
-/

namespace IntegerFactorization

open Finset

variable {n : ℕ}

/-- Chinese remainder lift. -/
theorem crt_lift (N q : ℤ) (hcop : IsCoprime N q) (m ρ t : ℤ) :
    ∃ μ r : ℤ, N ∣ μ - m ∧ q ∣ μ - ρ ∧ N ∣ r - t ∧ q ∣ r := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨m * b * q + ρ * a * N, t * b * q, ⟨ρ * a - m * a, ?_⟩, ⟨m * b - ρ * b, ?_⟩,
    ⟨-(t * a), ?_⟩, ⟨t * b, by ring⟩⟩
  · linear_combination m * hab
  · linear_combination ρ * hab
  · linear_combination t * hab

theorem sum_pow_dvd (N μ m : ℤ) (h : N ∣ μ - m) (u : Fin n → ℤ) :
    N ∣ (∑ i, u i * μ ^ (i : ℕ)) - ∑ i, u i * m ^ (i : ℕ) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← mul_sub]
  exact Dvd.dvd.mul_left (h.trans (sub_dvd_pow_sub_pow μ m (i : ℕ))) _

/-- The Chinese remainder description of `Λ_{n,q}`. -/
theorem crt_iff (N q μ m ρ r t : ℤ) (hcop : IsCoprime N q) (h1 : N ∣ μ - m) (h2 : q ∣ μ - ρ)
    (h3 : N ∣ r - t) (h4 : q ∣ r) (u : Fin n → ℤ) :
    N * q ∣ (∑ i, u i * μ ^ (i : ℕ)) - r ↔
      N ∣ (∑ i, u i * m ^ (i : ℕ)) - t ∧ q ∣ ∑ i, u i * ρ ^ (i : ℕ) := by
  have e1 := sum_pow_dvd N μ m h1 u
  have e2 := sum_pow_dvd q μ ρ h2 u
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have : (∑ i, u i * m ^ (i : ℕ)) - t =
          ((∑ i, u i * μ ^ (i : ℕ)) - r) - ((∑ i, u i * μ ^ (i : ℕ)) - ∑ i, u i * m ^ (i : ℕ))
            + (r - t) := by ring
      rw [this]
      exact dvd_add (dvd_sub ((Dvd.intro _ rfl).trans h) e1) h3
    · have : (∑ i, u i * ρ ^ (i : ℕ)) = (∑ i, u i * μ ^ (i : ℕ)) - r
          - ((∑ i, u i * μ ^ (i : ℕ)) - ∑ i, u i * ρ ^ (i : ℕ)) + r := by ring
      rw [this]
      exact dvd_add (dvd_sub ((Dvd.intro_left _ rfl).trans h) e2) h4
  · rintro ⟨ha, hb⟩
    refine hcop.mul_dvd ?_ ?_
    · have : (∑ i, u i * μ ^ (i : ℕ)) - r = ((∑ i, u i * μ ^ (i : ℕ)) -
          ∑ i, u i * m ^ (i : ℕ)) + ((∑ i, u i * m ^ (i : ℕ)) - t) - (r - t) := by ring
      rw [this]
      exact dvd_sub (dvd_add e1 ha) h3
    · have : (∑ i, u i * μ ^ (i : ℕ)) - r = ((∑ i, u i * μ ^ (i : ℕ)) -
          ∑ i, u i * ρ ^ (i : ℕ)) + (∑ i, u i * ρ ^ (i : ℕ)) - r := by ring
      rw [this]
      exact dvd_sub (dvd_add e2 hb) h4

/-- An LLL basis of `Λ_{n,q}` (as the lattice `N q₁ ∣ ∑ uⱼ μʲ`) with the sup-norm bound of the
fundamental parallelepiped `n 2^{(n+1)/2} q₁ G`. -/
theorem sub_basis (N G g₀ g₁ m ρ : ℤ) (q1 : ℕ) (hq1 : 0 < q1) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (hcq : IsCoprime N (q1 : ℤ)) :
    ∃ (μ : ℤ) (B : Fin n → Fin n → ℤ), N ∣ μ - m ∧ (q1 : ℤ) ∣ μ - ρ ∧
      (∀ i, InLambda (N * q1) μ (B i)) ∧
      (∀ h : Fin n → ℤ, InLambda (N * q1) μ h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s) ∧
      |(Matrix.of B).det| = N * q1 ∧
      ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
        |∑ j, θ j * (B j s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * (q1 * G) := by
  have hq1z : (0 : ℤ) < q1 := by exact_mod_cast hq1
  have hn0 : 0 < n := by omega
  obtain ⟨μ, r, h1, h2, -, -⟩ := crt_lift N q1 hcq m ρ 0
  have hNq : 0 < N * q1 := mul_pos hN hq1z
  obtain ⟨B, hmem, hspan, hli, hLLL⟩ := exists_lll_basis (n := n) (N * q1) μ hNq hn0
  have hind := lattice_basis_ind (N * q1) μ hNq hn0 B hmem hspan
  refine ⟨μ, B, h1, h2, hmem, hspan, lambda_det (N * q1) μ hNq hn0 B hmem hspan hind, ?_⟩
  -- the dual bound of Proposition 2.2(1), applied to `q₁ y` (PDF p. 31)
  refine lll_tile_sup_le_of_scaled_lambda_sub N G m q1 hq1 hn hG
    (prop_2_2_1 N G g₀ g₁ m hn hN hG hg₀ hg₁ hcop hm hbig).2.1
    (InLambda (N * q1) μ) ?_ B hspan hli hLLL
  intro h hh
  have e := sum_pow_dvd N μ m h1 h
  have hd : N ∣ ∑ i, h i * μ ^ (i : ℕ) := by
    have : ∑ i, h i * μ ^ (i : ℕ) = ((∑ i, h i * μ ^ (i : ℕ)) - ∑ i, h i * m ^ (i : ℕ)) +
        ∑ i, h i * m ^ (i : ℕ) := by ring
    rw [this]
    exact dvd_add e hh
  show N * q1 ∣ ∑ s, (q1 : ℤ) * h s * μ ^ (s : ℕ)
  have : ∑ s, (q1 : ℤ) * h s * μ ^ (s : ℕ) = q1 * ∑ s, h s * μ ^ (s : ℕ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, mul_comm N]
  exact mul_dvd_mul_left _ hd

/-- Every residue class mod `N` has a representative in `L_q` with sup norm `≤ η`
(`η ≥ n 2^{(n+1)/2} q₁ G`). -/
theorem short_rep_sub (N G g₀ g₁ m ρ : ℤ) (q1 : ℕ) (hq1 : 0 < q1) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (hcq : IsCoprime N (q1 : ℤ)) (tN : ℤ) :
    ∃ v : Fin n → ℤ, N ∣ (∑ i, v i * m ^ (i : ℕ)) - tN ∧ (q1 : ℤ) ∣ ∑ i, v i * ρ ^ (i : ℕ) ∧
      ∀ s, |(v s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * (q1 * G) := by
  have hn0 : 0 < n := by omega
  obtain ⟨μ, B, h1, h2, hmem, hspan, hdetN, hbd⟩ :=
    sub_basis N G g₀ g₁ m ρ q1 hq1 hn hG hg₀ hg₁ hcop hm hbig hN hcq
  obtain ⟨-, r, -, -, h3, h4⟩ := crt_lift N q1 hcq m ρ tN
  have hdB : (Matrix.of B).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdetN
    have : (0 : ℤ) < N * q1 := mul_pos hN (by exact_mod_cast hq1)
    omega
  have hdet : (tileMat B).det ≠ 0 := by rw [det_tileMat]; exact_mod_cast hdB
  obtain ⟨c, hc, hx⟩ := tile_cover (N * q1) μ r hn0 B hdet hmem (fun _ => 0)
  obtain ⟨ha, hb⟩ := (crt_iff N q1 μ m ρ r tN hcq h1 h2 h3 h4 c).1 hc
  refine ⟨c, ha, hb, fun s => ?_⟩
  have := tileAt_dist B hdet _ hbd hx s
  simpa [abs_sub_comm] using this

/-- The points of the class `N ∣ ∑ uⱼ mʲ − t` of `Λ_n ∩ L_q` in the box `[−U, U]ⁿ`. -/
def classBox (n : ℕ) (N q1 m ρ tN : ℤ) (U : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Icc (-(U : ℤ)) U).filter fun u =>
    N ∣ (∑ i, u i * m ^ (i : ℕ)) - tN ∧ q1 ∣ ∑ i, u i * ρ ^ (i : ℕ)

/-- Upper bound for the number of points of a class of `Λ_n ∩ L_q` in the box `[−U, U]ⁿ`:
`N q₁ · #classBox ≤ (2U + 2η)ⁿ`. -/
theorem card_classBox_le (N G g₀ g₁ m ρ : ℤ) (q1 : ℕ) (hq1 : 0 < q1) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (hcq : IsCoprime N (q1 : ℤ)) (tN : ℤ) (η : ℝ)
    (hη : n * 2 ^ (((n : ℝ) + 1) / 2) * (q1 * G) ≤ η) (U : ℕ) (hU : η ≤ U) :
    (N : ℝ) * q1 * (classBox n N q1 m ρ tN U).card ≤ (2 * U + 2 * η) ^ n := by
  have hn0 : 0 < n := by omega
  obtain ⟨μ, B, h1, h2, hmem, hspan, hdetN, hbd⟩ :=
    sub_basis N G g₀ g₁ m ρ q1 hq1 hn hG hg₀ hg₁ hcop hm hbig hN hcq
  obtain ⟨-, r, -, -, h3, h4⟩ := crt_lift N q1 hcq m ρ tN
  have hNq : 0 < N * q1 := mul_pos hN (by exact_mod_cast hq1)
  have hbd' : ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ η := fun θ hθ s => (hbd θ hθ s).trans hη
  have hη0 : 0 ≤ η :=
    le_trans (abs_nonneg _) (hbd' (fun _ => 0) (fun j => ⟨by norm_num, by norm_num⟩) ⟨0, hn0⟩)
  obtain ⟨-, hup⟩ := box_count_bounds (n := n) (N * q1) μ r hNq hn0 B hmem hspan hdetN η hbd'
    (fun _ => -(U : ℤ)) (fun _ => (U : ℤ)) (fun i => by push_cast; linarith)
  have hsub : classBox n N q1 m ρ tN U ⊆
        boxCoset (N * q1) μ r (fun _ => -(U : ℤ)) (fun _ => (U : ℤ)) := by
    intro u hu
    simp only [classBox, boxCoset, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, (crt_iff N q1 μ m ρ r tN hcq h1 h2 h3 h4 u).2 hu.2⟩
  have hc := Finset.card_le_card hsub
  have hc' : ((N : ℝ) * q1) * ((classBox n N q1 m ρ tN U).card : ℝ) ≤
      ((N * q1 : ℤ) : ℝ) *
        (boxCoset (n := n) (N * q1) μ r (fun _ => -(U : ℤ)) (fun _ => (U : ℤ))).card := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc)
      (mul_nonneg (by exact_mod_cast hN.le) (Nat.cast_nonneg _))
  refine hc'.trans (hup.trans (le_of_eq ?_))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  push_cast; ring

end IntegerFactorization
