import IntegerFactorization.Sec3.APAsymptotic
import IntegerFactorization.Sec3.Gevrey
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Lemma 3.5(4)(a) — Siegel-free short-interval AP asymptotic (`paper.txt:1661–1846`), item L3.5(4a)

Depth 1 (D9): `lemma_3_5_4a` is proved from sorried skeleton steps `lemma_3_5_4a_step_*`.

Notation (`paper.txt:1661–1690`): `g = g_AP = gcd(z₀, m_AP)`, `m′ = m_AP/g`, `z₀′ = z₀/g`,
`H = 2m_AP R`, `X₀ = z₀ − m_AP R`, `δ₁ = H/X₀`, `η₁ = e^{−30(ln ln N)²}`; `w′ = c′₀,m′ ∗ c₁,m′^{∗3}`
counts the representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}` with `m′₁ ∈ I′ = (y₁/2g, y₁/g]`,
`gcd(m′₁, m′) = 1` and `pᵢ ∈ P_{m′}(y₁) = {p ∈ P(y₁) : p ∤ m′}`.

* `step_reduce`: `∑_{|t| ≤ R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g n′/X₀)`.
* Sandwich `Σ₋ ≤ Σ ≤ Σ₊` with the cutoffs `ψ±` of Lemma 3.1 (proved here: `Sig_mono`).
* `step_orth` (proved): orthogonality mod `m′`, `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ≠ χ₀} χ̄(z₀′) S±(χ))`.
* `step_prin`, `step_heavy_each` + `step_heavy_count` + `step_numeric`, `step_rest`: the three
  pieces, each `≤ ¼e^{−27(ln ln N)²} ν(z₀)` after division by `D = (2R+1)(4u₀)! φ(m′)`.
* `step_params`: positivity and the ranges of `δ₁`, `η₁` needed by Lemma 3.1.

Depth 2 (`step_prin`, `step_heavy_each`, `step_rest` are proved from sorried sub-steps):
* `step_prin` from `prin_brun` (Lemma 3.3(1) on `J_P`), `prin_restore`, `prin_edge`
  (Lemma 3.1(1)), `lemma_3_5_3_continuity` and `prin_numeric` (proved).
* `step_heavy_each` from `Sχ_eq_tuples` (proved), `heavy_inner` (partial summation + Lemma 3.3(2))
  and `heavy_sum`.
* `step_rest` from `rest_mellin`, `rest_pointwise`, `rest_L2` (combined by the proved
  `sum_tbound`) and `rest_numeric`.

The assembly gives `|avgW − ν(z₀)| ≤ ¾ e^{−27(ln ln N)²} ν(z₀)`.
-/

namespace IntegerFactorization

open Real

namespace AP4a

/-! ### Objects of the proof -/

/-- `g_AP = gcd(z₀, m_AP)`. -/
def g (z₀ mAP : ℕ) : ℕ := Nat.gcd z₀ mAP

/-- `m′ = m_AP / g_AP`. -/
def m' (z₀ mAP : ℕ) : ℕ := mAP / g z₀ mAP

/-- `z₀′ = z₀ / g_AP`. -/
def z' (z₀ mAP : ℕ) : ℕ := z₀ / g z₀ mAP

/-- `H = 2 m_AP R`. -/
noncomputable def H (mAP R : ℕ) : ℝ := 2 * mAP * R

/-- `X₀ = z₀ − m_AP R`. -/
noncomputable def X0 (z₀ R mAP : ℕ) : ℝ := (z₀ : ℝ) - mAP * R

/-- `δ₁ = H / X₀`. -/
noncomputable def δ1 (z₀ R mAP : ℕ) : ℝ := H mAP R / X0 z₀ R mAP

/-- `η₁ = e^{−30(ln ln N)²}`. -/
noncomputable def η1 (P : Params) : ℝ := exp (-30 * P.llN ^ 2)

/-- `(2R+1)(4u₀)!`. -/
noncomputable def F (u₀ R : ℕ) : ℝ := (2 * R + 1) * (4 * u₀).factorial

/-- `D = (2R+1)(4u₀)! φ(m′)`. -/
noncomputable def D (u₀ z₀ R mAP : ℕ) : ℝ := F u₀ R * Nat.totient (m' z₀ mAP)

/-- `I′ = (y₁/2g, y₁/g] ∩ ℤ`. -/
def redInts (y₁ g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y₁).filter fun m => y₁ < 2 * g * m ∧ g * m ≤ y₁

/-- `P_{m′}(y₁) = {p ∈ P(y₁) : p ∤ m′}`. -/
def redPrimes (y₁ m : ℕ) : Finset ℕ := (dyadicPrimes y₁).filter fun p => ¬ p ∣ m

/-- The representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}` counted by `w′`. -/
def redReps (y₁ u₀ g m n : ℕ) : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)) :=
  (redInts y₁ g ×ˢ Fintype.piFinset fun _ => redPrimes y₁ m).filter
    fun x => Nat.Coprime x.1 m ∧ x.1 * ∏ i, x.2 i = n

/-- `w′(n′) = (c′₀,m′ ∗ c₁,m′ ∗ c₁,m′ ∗ c₁,m′)(n′)`. -/
noncomputable def w' (y₁ u₀ z₀ mAP n : ℕ) : ℝ := (redReps y₁ u₀ (g z₀ mAP) (m' z₀ mAP) n).card

/-- The range `n′ ∈ [1, 2z₀]`; it contains the supports of all the sums below (`ψ₊` is
supported in `g n′/X₀ ∈ [1/2, 2]`, and `X₀ ≤ z₀`). -/
def win (z₀ : ℕ) : Finset ℕ := Finset.Icc 1 (2 * z₀)

/-- `Σ_ψ = ∑_{n′ ≡ z₀′ (mod m′)} w′(n′) ψ(g n′/X₀)`. -/
noncomputable def Sig (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (win z₀).filter (fun n => n ≡ z' z₀ mAP [MOD m' z₀ mAP]),
    w' y₁ u₀ z₀ mAP n * ψ (g z₀ mAP * n / X0 z₀ R mAP)

/-- `M_prin^ψ = ∑_{n′} w′(n′) ψ(g n′/X₀)` (the principal character; `w′(n′) ≠ 0` forces
`gcd(n′, m′) = 1`). -/
noncomputable def Mψ (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ win z₀, w' y₁ u₀ z₀ mAP n * ψ (g z₀ mAP * n / X0 z₀ R mAP)

/-- `S^ψ(χ) = ∑_{n′} w′(n′) χ(n′) ψ(g n′/X₀)`. -/
noncomputable def Sχ (y₁ u₀ z₀ R mAP : ℕ) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (ψ : ℝ → ℝ) :
    ℂ :=
  ∑ n ∈ win z₀, (w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
    (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ)

/-- The twisted sum `∑_{χ ∈ X} χ(z₀′)^{−1} S^ψ(χ)` over a set `X` of characters mod `m′`. -/
noncomputable def charSum (y₁ u₀ z₀ R mAP : ℕ) (X : Finset (DirichletCharacter ℂ (m' z₀ mAP)))
    (ψ : ℝ → ℝ) : ℂ :=
  ∑ χ ∈ X, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ

open Classical in
/-- The nonprincipal characters mod `m′`. -/
noncomputable def Xall (z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  Finset.univ.filter fun χ => χ ≠ 1

open Classical in
/-- `X₁`: nonprincipal `χ mod m′` induced by a primitive character in `X_heavy(y₁)`. -/
noncomputable def X1 (N : ℝ) (y₁ z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  (Xall z₀ mAP).filter fun χ =>
    (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ Xheavy N y₁

open Classical in
/-- `X₂`: the remaining nonprincipal characters mod `m′`. -/
noncomputable def X2 (N : ℝ) (y₁ z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  (Xall z₀ mAP).filter fun χ => χ ∉ X1 N y₁ z₀ mAP

/-- The conclusion of Lemma 3.1 for `(δ₁, η₁)`: a pair of Gevrey cutoffs `ψ₋ ≤ 1_{[1,1+δ₁]} ≤ ψ₊`. -/
def CutoffPair (δ₁ η₁ : ℝ) (ψm ψp : ℝ → ℝ) : Prop :=
  GevreyCutoffCommon δ₁ η₁ ψm ∧ GevreyCutoffCommon δ₁ η₁ ψp ∧
    (∀ u, 0 < u → ψm u ≤ (Set.Icc 1 (1 + δ₁)).indicator 1 u ∧
      (Set.Icc 1 (1 + δ₁)).indicator 1 u ≤ ψp u) ∧
    (∀ u, 0 < u → ψm u ≠ 0 → u ∈ Set.Icc 1 (1 + δ₁)) ∧
    (∀ u, 0 < u → ψp u ≠ 0 →
      u ∈ Set.Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))) ∧
    Set.Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁)) ⊆ Set.Icc (1 / 2) 2 ∧
    (∀ u, 0 < u → 0 ≤ ψp u - ψm u ∧
      ψp u - ψm u ≤ (Set.Icc (exp (-(η₁ * δ₁))) (exp (η₁ * δ₁))).indicator 1 u +
        (Set.Icc ((1 + δ₁) * exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))).indicator 1 u)

theorem cutoffPair_exists (δ₁ η₁ : ℝ) (hδ : δ₁ ∈ Set.Ioc 0 (1 / 2))
    (hη : η₁ ∈ Set.Ioc 0 (1 / 8)) : ∃ ψm ψp, CutoffPair δ₁ η₁ ψm ψp :=
  lemma_3_1 δ₁ η₁ hδ hη

/-! ### Tuple form of `w′`, Dirichlet polynomials, and bounds used by the depth-2 steps -/

open MeasureTheory

/-- The tuples `(p₁,…,p_{4u₀−1}) ∈ P_{m}(y₁)^{4u₀−1}`. -/
def redTuples (y₁ u₀ m : ℕ) : Finset (Fin (4 * u₀ - 1) → ℕ) :=
  Fintype.piFinset fun _ => redPrimes y₁ m

/-- `{m′₁ ∈ I′ : gcd(m′₁, m′) = 1}`. -/
def redIntsCop (y₁ g m : ℕ) : Finset ℕ := (redInts y₁ g).filter fun k => Nat.Coprime k m

/-- `A_{m′}(χ, it) = ∑_{m′₁ ∈ I′, (m′₁, m′) = 1} χ(m′₁) m′₁^{−it}`. -/
noncomputable def Apoly (y₁ z₀ mAP : ℕ) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (t : ℝ) : ℂ :=
  ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
    χ (k : ZMod (m' z₀ mAP)) * (k : ℂ) ^ (-(Complex.I * t))

/-- `Q_{m′}(χ, it) = ∑_{p ∈ P_{m′}(y₁)} χ(p) p^{−it}` (so `C_{1,m′}(χ, it) = Q^{u₀}`). -/
noncomputable def Qpoly (y₁ z₀ mAP : ℕ) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (t : ℝ) : ℂ :=
  ∑ p ∈ redPrimes y₁ (m' z₀ mAP), χ (p : ZMod (m' z₀ mAP)) * (p : ℂ) ^ (-(Complex.I * t))

/-- `z^{2ℓ₀}` with `z = ⌈e^{40(ln ln N)²}⌉`, `ℓ₀ = ⌈35(ln ln N)²⌉` (`paper.txt:1706`). -/
noncomputable def zc (P : Params) : ℝ :=
  ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊)

/-- The per-tuple bound of the heavy-character step (`paper.txt:1771–1777`), for a tuple with
product `Pn` and a character of conductor `r`:
`1_{Pn ≤ 4X₀/y₁} (9e^{−35(ln ln N)²} H/(g Pn) + 6 z^{2ℓ₀} √r ln r)`. -/
noncomputable def heavyBound (P : Params) (y₁ z₀ R mAP r Pn : ℕ) : ℝ :=
  if (Pn : ℝ) ≤ 4 * X0 z₀ R mAP / y₁ then
    9 * exp (-35 * P.llN ^ 2) * H mAP R / (g z₀ mAP * Pn) + 6 * zc P * sqrt r * log r
  else 0

/-- `ν̄` summed only over the tuples `P_{m}(y₁)^{4u₀−1}` (the first display of the principal
term, `paper.txt:1722`). -/
noncomputable def nubarRed (X₀ H : ℝ) (y₁ u₀ m : ℕ) : ℝ :=
  1 / ((4 * u₀).factorial * H) * ∑ p ∈ redTuples y₁ u₀ m,
    max 0 (min (X₀ + H) (y₁ * (∏ i, p i : ℕ)) - max X₀ (y₁ * (∏ i, p i : ℕ) / 2)) /
      ((∏ i, p i : ℕ) : ℝ)

/-- `∫ ‖ψ̂(it)‖ dt`. -/
noncomputable def mnorm (ψ : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖

/-- `∫_{|t| > T} ‖ψ̂(it)‖ dt`. -/
noncomputable def mtail (T : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ t in {t : ℝ | T < |t|}, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖

/-- The bound `K` on `∑_{χ ∈ X₂} |A(χ,it)| |Q(χ,it)|^{4u₀−1}` for `|t| ≤ T_Mel`
(`paper.txt:1851–1893`): `|A| ≤ y₁/g`, `|Q|^{u₀−1} ≤ |P|^{u₀−1}`, `|Q|^{u₀} ≤ 2θ_ls |P|^{u₀}`,
and the `L²` bound `∑_χ |Q|^{2u₀} ≤ φ(m′) · 2(3u₀ ln y₁)^{u₀} |P|^{2u₀}/m′`. -/
noncomputable def restK (P : Params) (y₁ u₀ z₀ mAP : ℕ) : ℝ :=
  ((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) *
    (2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀) *
    (Nat.totient (m' z₀ mAP) *
      (2 * (3 * u₀ * log y₁) ^ u₀ * ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) / m' z₀ mAP))

theorem m'_pos {z₀ mAP : ℕ} (hm : 0 < mAP) : 0 < m' z₀ mAP :=
  Nat.div_pos (Nat.gcd_le_right _ hm) (Nat.gcd_pos_of_pos_right _ hm)

theorem D_pos (u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) : 0 < D u₀ z₀ R mAP := by
  unfold D F
  have : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by exact_mod_cast Nat.totient_pos.2 (m'_pos hm)
  exact mul_pos (by positivity) this

/-- Both `ψ±` vanish above `2` (`δ₁ ≤ 1/2`). -/
theorem cutoff_supp {δ₁ η₁ : ℝ} {ψm ψp : ℝ → ℝ} (hδ : δ₁ ≤ 1 / 2)
    (h : CutoffPair δ₁ η₁ ψm ψp) {ψ : ℝ → ℝ} (hψ : ψ = ψm ∨ ψ = ψp) :
    ∀ u, 0 < u → ψ u ≠ 0 → u ≤ 2 := by
  obtain ⟨-, -, -, hm, hp, hsub, -⟩ := h
  intro u hu hne
  rcases hψ with h1 | h1
  · rw [h1] at hne
    have := (hm u hu hne).2
    linarith
  · rw [h1] at hne
    exact (hsub (hp u hu hne)).2

theorem norm_natCast_cpow_imag (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * t))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem norm_Qpoly_le (y₁ z₀ mAP : ℕ) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (t : ℝ) :
    ‖Qpoly y₁ z₀ mAP χ t‖ ≤ ((dyadicPrimes y₁).card : ℝ) := by
  unfold Qpoly
  calc _ ≤ ∑ p ∈ redPrimes y₁ (m' z₀ mAP),
        ‖χ (p : ZMod (m' z₀ mAP)) * (p : ℂ) ^ (-(Complex.I * t))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) := Finset.sum_le_sum fun p hp => by
        have hp0 : 0 < p :=
          (Weight.mem_primes.1 (Finset.mem_filter.1 hp).1).1.pos
        rw [norm_mul, norm_natCast_cpow_imag p hp0 t, mul_one]
        exact DirichletCharacter.norm_le_one _ _
    _ = ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

theorem norm_Apoly_le (y₁ z₀ mAP : ℕ) (hg : 0 < g z₀ mAP) (χ : DirichletCharacter ℂ (m' z₀ mAP))
    (t : ℝ) : ‖Apoly y₁ z₀ mAP χ t‖ ≤ (y₁ : ℝ) / g z₀ mAP := by
  unfold Apoly
  have hsub : redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP) ⊆ Finset.Icc 1 (y₁ / g z₀ mAP) := by
    intro k hk
    simp only [redIntsCop, redInts, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨⟨hk1, -⟩, -, hk3⟩, -⟩ := hk
    exact ⟨hk1, (Nat.le_div_iff_mul_le hg).2 (by rw [mul_comm]; exact hk3)⟩
  calc _ ≤ ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        ‖χ (k : ZMod (m' z₀ mAP)) * (k : ℂ) ^ (-(Complex.I * t))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), (1 : ℝ) := Finset.sum_le_sum fun k hk => by
        have hk0 : 0 < k := (Finset.mem_Icc.1 (hsub hk)).1
        rw [norm_mul, norm_natCast_cpow_imag k hk0 t, mul_one]
        exact DirichletCharacter.norm_le_one _ _
    _ = ((redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((y₁ / g z₀ mAP : ℕ) : ℝ) := by
        have h1 : (redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP)).card ≤ y₁ / g z₀ mAP := by
          calc _ ≤ (Finset.Icc 1 (y₁ / g z₀ mAP)).card := Finset.card_le_card hsub
            _ = y₁ / g z₀ mAP := by simp
        exact_mod_cast h1
    _ ≤ _ := Nat.cast_div_le

/-- Pointwise-in-`t` combination (`paper.txt:1884–1893`): `|A| ≤ y₁/g`, `|Q| ≤ |P|`,
`|Q|^{u₀} ≤ B` on `X` and `∑_X |Q|^{2u₀} ≤ L` give the bound `K` for `∑_X |A||Q|^{4u₀−1}`. -/
theorem sum_tbound {y₁ u₀ z₀ mAP : ℕ} (hu : 1 ≤ u₀) (hg : 0 < g z₀ mAP)
    (X : Finset (DirichletCharacter ℂ (m' z₀ mAP))) (t B : ℝ) (hB : 0 ≤ B)
    (hQ : ∀ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤ B) (L : ℝ)
    (hL : ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) ≤ L) :
    ∑ χ ∈ X, ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤
      ((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B * L := by
  have hα0 : 0 ≤ (y₁ : ℝ) / g z₀ mAP := by positivity
  have hπ0 : 0 ≤ ((dyadicPrimes y₁).card : ℝ) := by positivity
  have hterm : ∀ χ ∈ X, ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤
      (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B) *
        ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) := by
    intro χ hχ
    have hq0 : 0 ≤ ‖Qpoly y₁ z₀ mAP χ t‖ := norm_nonneg _
    have hqπ : ‖Qpoly y₁ z₀ mAP χ t‖ ≤ ((dyadicPrimes y₁).card : ℝ) :=
      norm_Qpoly_le y₁ z₀ mAP χ t
    have hpow : ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) =
        ‖Qpoly y₁ z₀ mAP χ t‖ ^ (u₀ - 1) * ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ *
          ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    have h1 : ‖Qpoly y₁ z₀ mAP χ t‖ ^ (u₀ - 1) ≤ ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) :=
      pow_le_pow_left₀ hq0 hqπ _
    have h3 : ‖Qpoly y₁ z₀ mAP χ t‖ ^ (u₀ - 1) * ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤
        ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B :=
      mul_le_mul h1 (hQ χ hχ) (pow_nonneg hq0 _) (pow_nonneg hπ0 _)
    have h5 : ‖Qpoly y₁ z₀ mAP χ t‖ ^ (u₀ - 1) * ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ *
          ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) ≤
        ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0 _)
    calc ‖Apoly y₁ z₀ mAP χ t‖ * (‖Qpoly y₁ z₀ mAP χ t‖ ^ (u₀ - 1) *
            ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀))
        ≤ ((y₁ : ℝ) / g z₀ mAP) * (((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B *
            ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀)) :=
          mul_le_mul (norm_Apoly_le y₁ z₀ mAP hg χ t) h5
            (mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _)) (pow_nonneg hq0 _))
            hα0
      _ = _ := by ring
  calc _ ≤ ∑ χ ∈ X, (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B) *
          ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) := Finset.sum_le_sum hterm
    _ = (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * B) *
          ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) := by rw [← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL
          (mul_nonneg (mul_nonneg hα0 (pow_nonneg hπ0 _)) hB)

/-- **`S^ψ(χ)` as a sum over prime tuples** (`paper.txt:1662–1680`): unfolding `w′` as the number
of representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}`, for `ψ` supported on `(0, 2]`. -/
theorem Sχ_eq_tuples (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP)
    (hXz : X0 z₀ R mAP ≤ z₀) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (ψ : ℝ → ℝ)
    (hψ : ∀ u, 0 < u → ψ u ≠ 0 → u ≤ 2) :
    Sχ y₁ u₀ z₀ R mAP χ ψ =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
  classical
  have hG : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨Fx, hF⟩ : ∃ Fx : ℕ × (Fin (4 * u₀ - 1) → ℕ) → ℂ, ∀ x, Fx x =
      χ ((x.1 * ∏ i, x.2 i : ℕ) : ZMod (m' z₀ mAP)) *
        (ψ (g z₀ mAP * ((x.1 * ∏ i, x.2 i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)), T =
      (redInts y₁ (g z₀ mAP) ×ˢ redTuples y₁ u₀ (m' z₀ mAP)).filter
        fun x => Nat.Coprime x.1 (m' z₀ mAP) := ⟨_, rfl⟩
  -- the right side is `∑ x ∈ T, Fx x`
  have hR : (∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ)) = ∑ x ∈ T, Fx x := by
    rw [hT, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [redIntsCop, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : Nat.Coprime k (m' z₀ mAP)
    · simp [hk, hF]
    · simp [hk]
  -- each term of the left side is the sum over its fibre
  have hfib : ∀ n ∈ win z₀, (w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
      (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ) =
        ∑ x ∈ T.filter (fun x => x.1 * ∏ i, x.2 i = n), Fx x := by
    intro n _
    have hcard : redReps y₁ u₀ (g z₀ mAP) (m' z₀ mAP) n =
        T.filter (fun x => x.1 * ∏ i, x.2 i = n) := by
      rw [hT, Finset.filter_filter]; rfl
    have hc : ∀ x ∈ T.filter (fun x => x.1 * ∏ i, x.2 i = n),
        Fx x = χ (n : ZMod (m' z₀ mAP)) * (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ) := by
      intro x hx
      have h : x.1 * ∏ i, x.2 i = n := (Finset.mem_filter.1 hx).2
      rw [hF, h]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, ← hcard]
    unfold w'
    push_cast
    ring
  obtain ⟨s, hs⟩ : ∃ s : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)),
      s = T.filter (fun x => (x.1 * ∏ i, x.2 i) ∈ win z₀) := ⟨_, rfl⟩
  have h3 : ∑ n ∈ win z₀, ∑ x ∈ T.filter (fun x => x.1 * ∏ i, x.2 i = n), Fx x =
      ∑ x ∈ s, Fx x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := win z₀)
      (g := fun x => x.1 * ∏ i, x.2 i)
      (fun x hx => by rw [hs] at hx; exact (Finset.mem_filter.1 hx).2) Fx]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [hs, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; exact hn⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  have h4 : ∑ x ∈ s, Fx x = ∑ x ∈ T, Fx x := by
    rw [hs]
    refine Finset.sum_filter_of_ne fun x hx hne => ?_
    rw [hF] at hne
    have hψne := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hne)
    have hx' : x ∈ T := hx
    rw [hT, Finset.mem_filter, Finset.mem_product] at hx'
    obtain ⟨⟨hk, hp⟩, -⟩ := hx'
    have hk1 : 1 ≤ x.1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have hpr : ∀ i, (x.2 i).Prime := fun i =>
      (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
    have hprod : 0 < ∏ i, x.2 i := Finset.prod_pos fun i _ => (hpr i).pos
    have hpos : 0 < x.1 * ∏ i, x.2 i := Nat.mul_pos hk1 hprod
    have hg' : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hG
    have hn' : (0 : ℝ) < ((x.1 * ∏ i, x.2 i : ℕ) : ℝ) := by exact_mod_cast hpos
    have hle := hψ _ (div_pos (mul_pos hg' hn') hX) hψne
    rw [div_le_iff₀ hX] at hle
    have hg1 : (1 : ℝ) ≤ g z₀ mAP := by exact_mod_cast hG
    have hn_le : ((x.1 * ∏ i, x.2 i : ℕ) : ℝ) ≤ 2 * z₀ := by
      have := mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg (α := ℝ) (x.1 * ∏ i, x.2 i))
      linarith
    have hn_le' : x.1 * ∏ i, x.2 i ≤ 2 * z₀ := by exact_mod_cast hn_le
    exact Finset.mem_Icc.2 ⟨hpos, hn_le'⟩
  rw [hR]
  unfold Sχ
  rw [Finset.sum_congr rfl hfib, h3, h4]

theorem QAP_le_pow {y₁ : ℕ} (u₀ : ℕ) (hy : 1 ≤ y₁) : QAP y₁ u₀ ≤ y₁ ^ u₀ := by
  unfold QAP x1
  have hx1 : (1 : ℝ) ≤ ((y₁ ^ u₀ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hy
  have hy1 : (1 : ℝ) ≤ y₁ := by exact_mod_cast hy
  have h1 : ((y₁ ^ u₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ ((y₁ ^ u₀ : ℕ) : ℝ) := by
    calc _ ≤ ((y₁ ^ u₀ : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = _ := Real.rpow_one _
  have h2 : (y₁ : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
  have h3 : ((y₁ ^ u₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y₁ : ℝ) ^ (-(1 : ℝ) / 16) ≤
      ((y₁ ^ u₀ : ℕ) : ℝ) := by
    calc _ ≤ ((y₁ ^ u₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact h1
  exact Nat.floor_le_of_le h3

/-- From C1: `|P(y₁)| ≥ y₁/(3 ln y₁)` for large `y₁`. -/
theorem dyadicPrimes_card_ge (hPNT : PNTWithError) :
    ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ y : ℕ, x₀ ≤ y → (y : ℝ) / (3 * log y) ≤ (dyadicPrimes y).card := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (primeCounting_half_ge hPNT)
  refine ⟨max x₀ 4, le_max_right _ _, fun y hy => ?_⟩
  have h := hx₀ (y : ℝ) (le_trans (le_max_left _ _) hy)
  have e : ((dyadicPrimes y).card : ℝ) =
      (Nat.primeCounting y : ℝ) - Nat.primeCounting (y / 2) := by
    unfold dyadicPrimes dyadicInts
    rw [card_Ioc_filter_prime (Nat.div_le_self _ _),
      Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self _ _))]
  rw [e]
  have f1 : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast _
  have f2 : ⌊(y : ℝ) / 2⌋₊ = y / 2 := by
    rw [show ((y : ℝ) / 2) = ((y : ℝ) / ((2 : ℕ) : ℝ)) by norm_num, Nat.floor_div_eq_div]
  rwa [f1, f2] at h

/-- `y₁` is large for admissible parameters. -/
theorem admissible_y_ge (x₀ : ℝ) : EvParams fun P =>
    ∀ y₁ u₀ : ℕ, P.Admissible y₁ u₀ → x₀ ≤ (y₁ : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_Lambda13_ge (log (max x₀ 1) + 21)]
    with N hL hΛ P hPN hP
  subst hPN
  intro y u hA
  obtain ⟨hBy, -, -, -, -, -⟩ := hA
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (rpow_pos_of_pos hB0 _) hBy
  have h1 : log ((P.B : ℝ) ^ (0.99 : ℝ)) ≤ log y :=
    log_le_log (rpow_pos_of_pos hB0 _) hBy
  rw [log_rpow hB0] at h1
  have hm0 : 0 ≤ log (max x₀ 1) := log_nonneg (le_max_right _ _)
  have h2 : log (max x₀ 1) ≤ log y := by linarith
  exact le_trans (le_max_left _ _)
    ((log_le_log_iff (lt_of_lt_of_le one_pos (le_max_right _ _)) hy0).1 h2)

end AP4a

open AP4a

/-- All hypotheses of Lemma 3.5(4)(a). -/
def AP4aHyp (P : Params) (y₁ u₀ z₀ R mAP : ℕ) : Prop :=
  AP4Hyp P y₁ u₀ z₀ mAP ∧ mAP ≤ QAP y₁ u₀ ∧ (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) ∧
    X0 z₀ R mAP * L13 P.N (-1 / 5) ≤ H mAP R ∧ H mAP R ≤ X0 z₀ R mAP * exp (-29 * P.llN ^ 2)

theorem AP4aHyp.one_le_u₀ {P : Params} {y₁ u₀ z₀ R mAP : ℕ} (h : AP4aHyp P y₁ u₀ z₀ R mAP) :
    1 ≤ u₀ := by
  obtain ⟨⟨⟨-, -, hu, -, -, -⟩, -, -, -⟩, -, -, -, -⟩ := h
  have : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have h1 : (1 : ℝ) ≤ u₀ := by linarith
  exact_mod_cast h1

theorem changeLevel_eq_of_sigma_eq{R : Type*} [CommMonoidWithZero R] {n a b : ℕ} (ha : a ∣ n)
    (hb : b ∣ n) (ψ : DirichletCharacter R a) (ψ' : DirichletCharacter R b)
    (h : (⟨a, ψ⟩ : Σ r : ℕ, DirichletCharacter R r) = ⟨b, ψ'⟩) :
    DirichletCharacter.changeLevel ha ψ = DirichletCharacter.changeLevel hb ψ' := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h2]

theorem dyadicInts_iff {y m : ℕ} : m ∈ dyadicInts y ↔ y < 2 * m ∧ m ≤ y := by
  simp only [dyadicInts, Finset.mem_Ioc]; omega

/-- `w′(n′) = w(g n′)` for `n′` prime to `m′` when `2g < y₁`. -/
theorem w'_eq_weight {y₁ u₀ z₀ mAP n : ℕ} (hg0 : 0 < g z₀ mAP) (hgy : 2 * g z₀ mAP < y₁)
    (hn : Nat.Coprime n (m' z₀ mAP)) :
    w' y₁ u₀ z₀ mAP n = weight y₁ u₀ (g z₀ mAP * n) := by
  classical
  unfold w' weight
  set gg := g z₀ mAP
  norm_cast
  symm
  refine Finset.card_nbij' (fun x => (x.1 / gg, x.2)) (fun x => (gg * x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, weightReps, redReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset, redInts, redPrimes, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hm, hp⟩, hprod⟩ := hx
    rw [dyadicInts_iff] at hm
    -- `g ∣ m₁`
    have hcop : Nat.Coprime gg (∏ i, x.2 i) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpi := (hp i)
      rw [dyadicPrimes, Finset.mem_filter, dyadicInts_iff] at hpi
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpi.2).2 fun hd => ?_)
      have := Nat.le_of_dvd hg0 hd
      omega
    have hgd : gg ∣ x.1 := by
      have : gg ∣ x.1 * ∏ i, x.2 i := ⟨n, by rw [hprod]⟩
      exact hcop.dvd_of_dvd_mul_right this
    obtain ⟨k, hk⟩ := hgd
    have hk' : x.1 / gg = k := by rw [hk, Nat.mul_div_cancel_left _ hg0]
    rw [hk']
    have hkn : k * ∏ i, x.2 i = n := by
      have : gg * (k * ∏ i, x.2 i) = gg * n := by rw [← mul_assoc, ← hk, hprod]
      exact Nat.eq_of_mul_eq_mul_left hg0 this
    have hkd : k ∣ n := ⟨_, hkn.symm⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i => ⟨hp i, fun hd => ?_⟩⟩, ?_, hkn⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    · nlinarith
    · rw [mul_assoc, ← hk]; exact hm.1
    · rw [← hk]; exact hm.2
    · have hpn : x.2 i ∣ n := ⟨k * ∏ j ∈ Finset.univ.erase i, x.2 j, by
        rw [← hkn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring⟩
      have hpp := (Finset.mem_filter.1 (hp i)).2
      have h1 : x.2 i ∣ Nat.gcd (x.2 i) (m' z₀ mAP) := Nat.dvd_gcd dvd_rfl hd
      rw [Nat.Coprime.coprime_dvd_left hpn hn] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    · exact Nat.Coprime.coprime_dvd_left hkd hn
  · intro x hx
    simp only [Finset.mem_coe, weightReps, redReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset, redInts, redPrimes, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨⟨-, hm1, hm2⟩, hp⟩, -, hprod⟩ := hx
    refine ⟨⟨?_, fun i => (hp i).1⟩, ?_⟩
    · rw [dyadicInts_iff]; constructor
      · rw [← mul_assoc]; exact hm1
      · exact hm2
    · rw [mul_assoc, hprod]
  · intro x hx
    simp only [Finset.mem_coe, weightReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset] at hx
    obtain ⟨⟨hm, hp⟩, hprod⟩ := hx
    have hcop : Nat.Coprime gg (∏ i, x.2 i) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpi := (hp i)
      rw [dyadicPrimes, Finset.mem_filter, dyadicInts_iff] at hpi
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpi.2).2 fun hd => ?_)
      have := Nat.le_of_dvd hg0 hd
      omega
    have hgd : gg ∣ x.1 := by
      have : gg ∣ x.1 * ∏ i, x.2 i := ⟨n, by rw [hprod]⟩
      exact hcop.dvd_of_dvd_mul_right this
    simp only
    rw [Nat.mul_div_cancel' hgd]
  · intro x _
    simp only
    rw [Nat.mul_div_cancel_left _ hg0]

/-! ### Numeric helpers shared by the depth-2 steps -/

namespace AP4a

theorem nu_nonneg (X₀ : ℝ) (y₁ u₀ : ℕ) : 0 ≤ nu X₀ y₁ u₀ := by
  unfold nu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

theorem llN_sq_le {P : Params} (hL : LargeN P.N) :
    P.llN ^ 2 ≤ Lambda13 (P.N : ℝ) / 10 ^ 5 := by
  have hll := hL.lamloglog
  have h1 := hL.loglog
  unfold Params.llN
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem one_le_llN_sq {P : Params} (hL : LargeN P.N) : 1 ≤ P.llN ^ 2 := by
  have h1 := hL.loglog
  unfold Params.llN
  nlinarith

theorem exp_neg29_le_half {P : Params} (hL : LargeN P.N) : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by
  have h1 := one_le_llN_sq hL
  have h2 : exp (-29 * P.llN ^ 2) ≤ exp (-1) := exp_le_exp.2 (by linarith)
  have h3 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc exp (-29 * P.llN ^ 2) ≤ exp (-1) := h2
    _ = (exp 1)⁻¹ := exp_neg 1
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ = 1 / 2 := by norm_num

/-- `log y₁ ≥ 17 Λ_{1/3}(N)` for admissible `y₁`. -/
theorem logy_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ : ℕ}
    (hBy : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y₁) : 17 * Lambda13 (P.N : ℝ) ≤ log (y₁ : ℝ) := by
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have h1 : log ((P.B : ℝ) ^ (0.99 : ℝ)) ≤ log y₁ :=
    log_le_log (rpow_pos_of_pos hB0 _) hBy
  rw [log_rpow hB0] at h1
  linarith

theorem one_lt_of_logy_ge {P : Params} (hL : LargeN P.N) {y₁ : ℕ}
    (h : 17 * Lambda13 (P.N : ℝ) ≤ log (y₁ : ℝ)) : (1 : ℝ) < y₁ := by
  have hl := hL.lam
  by_contra hcon
  push Not at hcon
  have hy0 : (0 : ℝ) ≤ y₁ := Nat.cast_nonneg _
  have := Real.log_nonpos hy0 hcon
  linarith

end AP4a

/-! ### Helpers for the pointwise bound on `Q` -/

theorem mem_primChars {r : ℕ} {χ : DirichletCharacter ℂ r} : χ ∈ primChars r ↔ χ.IsPrimitive := by
  unfold primChars
  exact Set.Finite.mem_toFinset _

namespace AP4a

theorem m'_dvd (z₀ mAP : ℕ) : m' z₀ mAP ∣ mAP :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- `(s + b)^u ≤ 2 s^u` when `u b ≤ s/2`. -/
theorem pow_add_le {s b : ℝ} (u : ℕ) (hs : 0 < s) (hb : 0 ≤ b) (hub : (u : ℝ) * b ≤ s / 2) :
    (s + b) ^ u ≤ 2 * s ^ u := by
  have h1 : s + b = s * (1 + b / s) := by field_simp
  have h2 : 1 + b / s ≤ exp (b / s) := by linarith [add_one_le_exp (b / s)]
  have h3 : (1 + b / s) ^ u ≤ exp (b / s) ^ u := pow_le_pow_left₀ (by positivity) h2 u
  have h4 : exp (b / s) ^ u = exp (u * (b / s)) := (exp_nat_mul _ _).symm
  have h5 : (u : ℝ) * (b / s) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]; linarith
  have h6 : exp ((u : ℝ) * (b / s)) ≤ 2 := (exp_le_exp.2 h5).trans exp_half_le_two
  have h8 : exp (b / s) ^ u ≤ 2 := by rw [h4]; exact h6
  have h7 : s ^ u * (1 + b / s) ^ u ≤ s ^ u * 2 :=
    mul_le_mul_of_nonneg_left (h3.trans h8) (by positivity)
  rw [h1, mul_pow]
  linarith [h7]

/-- `Q_{m′}(χ, it)` differs from `P_{y₁}(χ*, it)` by at most `ω(m_AP)` terms of modulus `≤ 1`. -/
theorem norm_Qpoly_le_Pchi (y₁ z₀ mAP : ℕ) (hm : 0 < mAP)
    (χ : DirichletCharacter ℂ (m' z₀ mAP)) (t : ℝ) :
    ‖Qpoly y₁ z₀ mAP χ t‖ ≤ ‖Pchi y₁ χ.primitiveCharacter t‖ + (omega mAP : ℝ) := by
  classical
  haveI : NeZero (m' z₀ mAP) := ⟨(m'_pos hm).ne'⟩
  have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
  have hterm : ∀ p ∈ redPrimes y₁ (m' z₀ mAP),
      χ (p : ZMod (m' z₀ mAP)) * (p : ℂ) ^ (-(Complex.I * t)) =
      χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have hpp := (Weight.mem_primes.1 h1).1
    have hcop : Nat.Coprime p (m' z₀ mAP) := (Nat.Prime.coprime_iff_not_dvd hpp).2 h2
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ)
      (a := (p : ℤ)) (Nat.isCoprime_iff_coprime.2 hcop)
    simp only [Int.cast_natCast] at this
    rw [this]
  have hsd : ∑ p ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) +
      ∑ p ∈ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) =
      ∑ p ∈ dyadicPrimes y₁,
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) :=
    Finset.sum_sdiff hSD
  have hsc : ∑ p ∈ redPrimes y₁ (m' z₀ mAP), χ (p : ZMod (m' z₀ mAP)) * (p : ℂ) ^ (-(Complex.I * t)) =
      ∑ p ∈ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) :=
    Finset.sum_congr rfl hterm
  have hsum : Qpoly y₁ z₀ mAP χ t = Pchi y₁ χ.primitiveCharacter t -
      ∑ p ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t)) := by
    unfold Qpoly Pchi
    rw [hsc]
    linear_combination hsd
  have hnorm1 : ∀ p ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
      ‖χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t))‖ ≤ 1 := by
    intro p hp
    have hp0 : 0 < p := (Weight.mem_primes.1 (Finset.mem_sdiff.1 hp).1).1.pos
    rw [norm_mul, norm_natCast_cpow_imag p hp0 t, mul_one]
    exact DirichletCharacter.norm_le_one _ _
  have hcard : ((dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ (omega mAP : ℝ) := by
    have hsub : dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP) ⊆ (m' z₀ mAP).primeFactors := by
      intro p hp
      obtain ⟨hpD, hpS⟩ := Finset.mem_sdiff.1 hp
      have hpp := (Weight.mem_primes.1 hpD).1
      have hdvd : p ∣ m' z₀ mAP := by
        by_contra hnd
        exact hpS (Finset.mem_filter.2 ⟨hpD, hnd⟩)
      exact Nat.mem_primeFactors.2 ⟨hpp, hdvd, (m'_pos hm).ne'⟩
    have h2 : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
      Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_le_card h2)
  have hS' : ‖∑ p ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t))‖ ≤
      ((dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP)).card : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hnorm1).trans (by simp))
  rw [hsum]
  calc _ ≤ ‖Pchi y₁ χ.primitiveCharacter t‖ + ‖∑ p ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-(Complex.I * t))‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith

end AP4a

/-! ### Helpers for the Mellin-inversion step -/

namespace AP4a

open MeasureTheory

/-- `ψ̂(it) = ∫₀^∞ ψ(u) u^{it−1} du`. -/
noncomputable def mel (ψ : ℝ → ℝ) (t : ℝ) : ℂ := mellin (fun u => (ψ u : ℂ)) (Complex.I * t)

theorem natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (r : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ r = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ r := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

theorem chi_natCast_prod {m : ℕ} (χ : DirichletCharacter ℂ m) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : χ ((∏ i ∈ s, f i : ℕ) : ZMod m) = ∏ i ∈ s, χ ((f i : ℕ) : ZMod m) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, map_mul, ih]

theorem norm_ofReal_cpow_imag (u : ℝ) (hu : 0 < u) (t : ℝ) :
    ‖(u : ℂ) ^ (-(Complex.I * t))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

theorem tuple_pos {y₁ u₀ m g : ℕ} {p : Fin (4 * u₀ - 1) → ℕ} (hp : p ∈ redTuples y₁ u₀ m) {k : ℕ}
    (hk : k ∈ redIntsCop y₁ g m) : 0 < k * ∏ i, p i := by
  have hk1 : 1 ≤ k :=
    (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1).1
  have hpr : ∀ i, (p i).Prime := fun i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  exact Nat.mul_pos hk1 (Finset.prod_pos fun i _ => (hpr i).pos)

/-- Inverting the Mellin transform termwise and recombining: the sum over `(p, k)` of the Mellin
integrands is `ψ̂(it) (g/X₀)^{−it} A(χ,it) Q(χ,it)^{4u₀−1}`. -/
theorem term_integrand (y₁ u₀ z₀ R mAP : ℕ) (hg : 0 < g z₀ mAP) (hX : 0 < X0 z₀ R mAP)
    (χ : DirichletCharacter ℂ (m' z₀ mAP)) (ψ : ℝ → ℝ) (t : ℝ) :
    ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
      χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
        (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
          (-(Complex.I * t)))) =
    mel ψ t * ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
      (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1)) := by
  classical
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ (g z₀ mAP : ℝ) / X0 z₀ R mAP := (div_pos hgR hX).le
  have hterm : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
      χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
        (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
          (-(Complex.I * t)))) =
      mel ψ t * ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
        ((χ (k : ZMod (m' z₀ mAP)) * (k : ℂ) ^ (-(Complex.I * t))) *
          ∏ i, (χ ((p i : ℕ) : ZMod (m' z₀ mAP)) * ((p i : ℕ) : ℂ) ^ (-(Complex.I * t)))) := by
    intro p hp k hk
    have e1 : (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ)) =
        ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ)) * (((k * ∏ i, p i : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; ring
    have e2 : (((k * ∏ i, p i : ℕ) : ℝ) : ℂ) ^ (-(Complex.I * t)) =
        (k : ℂ) ^ (-(Complex.I * t)) * ∏ i, ((p i : ℕ) : ℂ) ^ (-(Complex.I * t)) := by
      rw [Complex.ofReal_natCast, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        natCast_prod_cpow]
    have e3 : χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) =
        χ (k : ZMod (m' z₀ mAP)) * ∏ i, χ ((p i : ℕ) : ZMod (m' z₀ mAP)) := by
      rw [Nat.cast_mul, map_mul, chi_natCast_prod]
    rw [e1, Complex.mul_cpow_ofReal_nonneg hg0 (Nat.cast_nonneg _), e2, e3,
      Finset.prod_mul_distrib]
    ring
  have hQ : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      ∏ i, (χ ((p i : ℕ) : ZMod (m' z₀ mAP)) * ((p i : ℕ) : ℂ) ^ (-(Complex.I * t))) =
      Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1) := by
    have := Finset.prod_univ_sum (fun _ : Fin (4 * u₀ - 1) => redPrimes y₁ (m' z₀ mAP))
      (fun _ (x : ℕ) => χ (x : ZMod (m' z₀ mAP)) * (x : ℂ) ^ (-(Complex.I * t)))
    unfold redTuples
    refine this.symm.trans ?_
    unfold Qpoly
    simp
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (hterm p hp))]
  have hfin : mel ψ t * ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
      (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1)) =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        mel ψ t * ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
        ((χ (k : ZMod (m' z₀ mAP)) * (k : ℂ) ^ (-(Complex.I * t))) *
          ∏ i, (χ ((p i : ℕ) : ZMod (m' z₀ mAP)) * ((p i : ℕ) : ℂ) ^ (-(Complex.I * t)))) := by
    rw [← hQ, Apoly, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  exact hfin.symm

/-- Sums of integrals over a double index set. -/
theorem sum_sum_integral {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ t, Integrable (f i j)) :
    ∑ i ∈ s, ∑ j ∈ t, ∫ x, f i j x = ∫ x, ∑ i ∈ s, ∑ j ∈ t, f i j x := by
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hf i hi j hj))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j hj => hf i hi j hj)]

end AP4a

/-! ### Helpers for the restored tuples (`prin_restore_gap`) -/

namespace AP4a

theorem sum_pi_inv (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin n => S), (1 : ℝ) / ((∏ i, p i : ℕ) : ℝ) =
      (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) ^ n := by
  have h1 : ∀ p : Fin n → ℕ,
      (1 : ℝ) / ((∏ i, p i : ℕ) : ℝ) = ∏ i, (1 : ℝ) / ((p i : ℕ) : ℝ) := by
    intro p
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  simp_rw [h1]
  have := Finset.prod_univ_sum (fun _ : Fin n => S) (fun _ (q : ℕ) => (1 : ℝ) / (q : ℝ))
  refine Eq.trans this.symm ?_
  simp

theorem pow_sub_pow_le {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ n - a ^ n ≤ n * b ^ (n - 1) * (b - a) := by
  rw [← geom_sum₂_mul b a n]
  have hb : 0 ≤ b := ha.trans hab
  have hterm : ∀ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) ≤ b ^ (n - 1) := by
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc b ^ i * a ^ (n - 1 - i) ≤ b ^ i * b ^ (n - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb _)
      _ = b ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have hsum : ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) ≤ n * b ^ (n - 1) :=
    (Finset.sum_le_sum hterm).trans (by simp)
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 hab)

theorem card_bad_le (y₁ z₀ mAP : ℕ) (hm : 0 < mAP) :
    ((dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ (omega mAP : ℝ) := by
  classical
  have hsub : dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP) ⊆ (m' z₀ mAP).primeFactors := by
    intro p hp
    obtain ⟨hpD, hpS⟩ := Finset.mem_sdiff.1 hp
    have hpp := (Weight.mem_primes.1 hpD).1
    have hdvd : p ∣ m' z₀ mAP := by
      by_contra hnd
      exact hpS (Finset.mem_filter.2 ⟨hpD, hnd⟩)
    exact Nat.mem_primeFactors.2 ⟨hpp, hdvd, (m'_pos hm).ne'⟩
  have h2 : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
    Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_le_card h2)

/-- Numerical core of the restored-tuples step:
`240 · 4u₀ · √u₀ · ln N · ln y₁ · e^{34 (ln ln N)²} ≤ y₁`. -/
theorem gap_key {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ u₀ : ℕ}
    (hA : P.Admissible y₁ u₀) :
    240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) * exp (34 * P.llN ^ 2) ≤ y₁ := by
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by have := hL.loglog; linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hL0 : 0 ≤ log (P.N : ℝ) := by linarith
  have hly0 : 0 ≤ log (y₁ : ℝ) := by linarith
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have h4 : 4 * (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  have hu1 : (1 : ℝ) ≤ u₀ := by linarith
  have hs0 : 0 ≤ sqrt (u₀ : ℝ) := Real.sqrt_nonneg _
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have : sqrt (u₀ : ℝ) ≤ u₀ := Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  set E := exp (34 * P.llN ^ 2) with hE
  have hE0 : 0 ≤ E := (exp_pos _).le
  have h1 : 240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) * E ≤
      240 * log (P.N : ℝ) ^ 3 * log (y₁ : ℝ) * E := by
    have hab : (4 * (u₀ : ℝ)) * sqrt u₀ ≤ log (P.N : ℝ) * log (P.N : ℝ) :=
      mul_le_mul h4 hsu hs0 hL0
    have hM : 0 ≤ 240 * log (P.N : ℝ) * log (y₁ : ℝ) * E :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) hly0) hE0
    calc 240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) * E
        = ((4 * (u₀ : ℝ)) * sqrt u₀) * (240 * log (P.N : ℝ) * log (y₁ : ℝ) * E) := by ring
      _ ≤ (log (P.N : ℝ) * log (P.N : ℝ)) * (240 * log (P.N : ℝ) * log (y₁ : ℝ) * E) :=
          mul_le_mul_of_nonneg_right hab hM
      _ = _ := by ring
  -- exponential bounds
  have h240 : (240 : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    linarith [add_one_le_exp (Lambda13 (P.N : ℝ) / 2)]
  have hL3 : log (P.N : ℝ) ^ 3 ≤ exp (3 * Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) ^ 3 ≤ (exp (Lambda13 (P.N : ℝ) / 2)) ^ 3 :=
          pow_le_pow_left₀ hL0 hlogNle 3
      _ = exp (3 * Lambda13 (P.N : ℝ) / 2) := by
          rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hEb : E ≤ exp (Lambda13 (P.N : ℝ) / 2) := exp_le_exp.2 (by linarith)
  have hlyb : log (y₁ : ℝ) ≤ exp (log (y₁ : ℝ) / 2 + 1) := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h3 : log (y₁ : ℝ) ≤ 2 * exp (log (y₁ : ℝ) / 2) := by
      linarith [add_one_le_exp (log (y₁ : ℝ) / 2)]
    rw [exp_add]
    nlinarith [exp_pos (log (y₁ : ℝ) / 2)]
  have hb1 : 240 * log (P.N : ℝ) ^ 3 ≤
      exp (Lambda13 (P.N : ℝ) / 2) * exp (3 * Lambda13 (P.N : ℝ) / 2) :=
    mul_le_mul h240 hL3 (pow_nonneg hL0 3) (exp_pos _).le
  have hb2 : 240 * log (P.N : ℝ) ^ 3 * log (y₁ : ℝ) ≤
      (exp (Lambda13 (P.N : ℝ) / 2) * exp (3 * Lambda13 (P.N : ℝ) / 2)) *
        exp (log (y₁ : ℝ) / 2 + 1) :=
    mul_le_mul hb1 hlyb hly0 (by positivity)
  have hb3 : 240 * log (P.N : ℝ) ^ 3 * log (y₁ : ℝ) * E ≤
      ((exp (Lambda13 (P.N : ℝ) / 2) * exp (3 * Lambda13 (P.N : ℝ) / 2)) *
        exp (log (y₁ : ℝ) / 2 + 1)) * exp (Lambda13 (P.N : ℝ) / 2) :=
    mul_le_mul hb2 hEb hE0 (by positivity)
  have hb4 : ((exp (Lambda13 (P.N : ℝ) / 2) * exp (3 * Lambda13 (P.N : ℝ) / 2)) *
        exp (log (y₁ : ℝ) / 2 + 1)) * exp (Lambda13 (P.N : ℝ) / 2) =
      exp (Lambda13 (P.N : ℝ) / 2 + 3 * Lambda13 (P.N : ℝ) / 2 + (log (y₁ : ℝ) / 2 + 1) +
        Lambda13 (P.N : ℝ) / 2) := by
    rw [← exp_add, ← exp_add, ← exp_add]
  calc _ ≤ 240 * log (P.N : ℝ) ^ 3 * log (y₁ : ℝ) * E := h1
    _ ≤ _ := hb3
    _ = _ := hb4
    _ ≤ exp (log (y₁ : ℝ)) := exp_le_exp.2 (by linarith)
    _ = y₁ := exp_log hy0

end AP4a

/-! ### Helpers for the heavy characters -/

namespace AP4a

/-- `∏_{p ∈ S} p/(p−1) ≤ |S| + 1` for a finite set of integers `≥ 2`. -/
theorem prod_div_le_card_add_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self _ _)
    have hk : s.card + 2 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.2 ⟨hs2 p hp, hlt p hp⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have ih' := ih hs2
    have ha2R : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have hak : (0 : ℝ) < (a : ℝ) - 1 := by linarith
    have hP0 : 0 ≤ ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hs2 p hp
        exact div_nonneg (by linarith) (by linarith)
    have hakk : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    have hfrac : (a : ℝ) / ((a : ℝ) - 1) ≤ ((s.card : ℝ) + 2) / ((s.card : ℝ) + 1) := by
      rw [div_le_div_iff₀ hak hk0]
      nlinarith
    calc (a : ℝ) / ((a : ℝ) - 1) * ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (((s.card : ℝ) + 2) / ((s.card : ℝ) + 1)) * ((s.card : ℝ) + 1) :=
          mul_le_mul hfrac ih' hP0 (by positivity)
      _ = (s.card : ℝ) + 2 := by field_simp
      _ = ((s.card + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- `m/φ(m) ≤ ω(m) + 1`. -/
theorem totient_ratio_le (m : ℕ) (hm : 0 < m) :
    (m : ℝ) / (Nat.totient m : ℝ) ≤ (omega m : ℝ) + 1 := by
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 hm
  have hp2 : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hA : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.2 (by have := hp2 p hp; omega)
  have hB : (0 : ℝ) < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
      linarith
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.totient_mul_prod_primeFactors m)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have hB' : ∏ p ∈ m.primeFactors, (((p - 1 : ℕ) : ℝ)) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (by have := hp2 p hp; omega), Nat.cast_one]
  rw [hB'] at h
  calc (m : ℝ) / (Nat.totient m : ℝ)
      = (∏ p ∈ m.primeFactors, (p : ℝ)) / (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) := by
        rw [div_eq_div_iff hφ.ne' hB.ne']; linarith
    _ = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := (Finset.prod_div_distrib _ _).symm
    _ ≤ _ := prod_div_le_card_add_one _ hp2

theorem eventually_ll4_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, (log (log (N : ℝ))) ^ 4 ≤ δ * Lambda13 (N : ℝ) := by
  filter_upwards [eventually_loglog_ge (29160 / δ + 1), eventually_log_ge (exp 1)] with N hll hlog
  have hxδ : 29160 / δ ≤ log (log (N : ℝ)) := by
    have : 0 < 29160 / δ := by positivity
    linarith
  have hx : 0 ≤ log (log (N : ℝ)) := by
    have : 0 < 29160 / δ := by positivity
    linarith
  have hΛ := rpow_third_le_Lambda13 hlog
  have h2 : (log (N : ℝ)) ^ ((1 : ℝ) / 3) = exp (log (log (N : ℝ)) / 3) := by
    rw [Real.rpow_def_of_pos (lt_of_lt_of_le (exp_pos 1) hlog)]; congr 1; ring
  have h3 := Real.pow_div_factorial_le_exp (log (log (N : ℝ)) / 3) (by positivity) 5
  have h5fact : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5fact, div_le_iff₀ (by norm_num : (0 : ℝ) < 120)] at h3
  have h4 : (log (log (N : ℝ))) ^ 5 ≤ 29160 * exp (log (log (N : ℝ)) / 3) := by
    have e : (log (log (N : ℝ)) / 3) ^ 5 = (log (log (N : ℝ))) ^ 5 / 243 := by ring
    rw [e] at h3
    linarith
  have h5 : 29160 ≤ δ * log (log (N : ℝ)) := by
    have := (div_le_iff₀ hδ).1 hxδ
    linarith
  have hE0 := exp_pos (log (log (N : ℝ)) / 3)
  have hEΛ : exp (log (log (N : ℝ)) / 3) ≤ Lambda13 (N : ℝ) := by rw [← h2]; exact hΛ
  nlinarith [mul_le_mul_of_nonneg_left h5 (pow_nonneg hx 4),
    mul_le_mul_of_nonneg_left h4 hδ.le, mul_le_mul_of_nonneg_left hEΛ hδ.le]

/-- `z^{2ℓ₀} ≤ exp(3000 δ Λ)` when `(ln ln N)^4 ≤ δ Λ`. -/
theorem zc_le {P : Params} (hL : LargeN P.N) {δ : ℝ}
    (hll4 : P.llN ^ 4 ≤ δ * Lambda13 (P.N : ℝ)) : zc P ≤ exp (3000 * δ * Lambda13 (P.N : ℝ)) := by
  have h1 := one_le_llN_sq hL
  have hx : (1 : ℝ) ≤ exp (40 * P.llN ^ 2) := one_le_exp (by linarith)
  have hceil1 : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ exp (41 * P.llN ^ 2) := by
    have := (Nat.ceil_lt_add_one (exp_pos (40 * P.llN ^ 2)).le).le
    have h2 : exp (41 * P.llN ^ 2) = exp (40 * P.llN ^ 2) * exp (P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3 : P.llN ^ 2 + 1 ≤ exp (P.llN ^ 2) := add_one_le_exp _
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (40 * P.llN ^ 2)).le,
      mul_nonneg (exp_pos (40 * P.llN ^ 2)).le (by linarith : (0 : ℝ) ≤ P.llN ^ 2 - 1)]
  have hceil2 : ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) ≤ 36 * P.llN ^ 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 35 * P.llN ^ 2)).le
    linarith
  unfold zc
  calc ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊)
      ≤ (exp (41 * P.llN ^ 2)) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hceil1 _
    _ = exp (((2 * ⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) * (41 * P.llN ^ 2)) := by rw [← exp_nat_mul]
    _ ≤ exp (3000 * δ * Lambda13 (P.N : ℝ)) := by
        refine exp_le_exp.2 ?_
        have : ((2 * ⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) ≤ 72 * P.llN ^ 2 := by
          push_cast; linarith
        have hl0 : (0 : ℝ) ≤ 41 * P.llN ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right this hl0
        nlinarith [hll4]

/-- Numerical core of the heavy-character step (sum over tuples of the second term). -/
theorem heavy_num2 {Lm ly zc s L ll2 uk : ℝ} (hLm : 10 ^ 4 ≤ Lm) (hly : 17 * Lm ≤ ly)
    (hzc : zc ≤ exp (Lm / 10)) (hzc0 : 0 ≤ zc) (hs : 0 ≤ s) (hsL : s ≤ L)
    (hL : L ≤ exp (Lm / 2)) (hll : 34 * ll2 ≤ Lm / 10) (hu : uk ≤ Lm / 100) :
    1440 * zc * s * L * exp (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5)) ≤ 1 := by
  have hL0 : 0 ≤ L := hs.trans hsL
  have hsL' : s * L ≤ exp Lm := by
    calc s * L ≤ L * L := mul_le_mul_of_nonneg_right hsL hL0
      _ ≤ exp (Lm / 2) * exp (Lm / 2) := mul_le_mul hL hL (hL0) (exp_pos _).le
      _ = exp Lm := by rw [← exp_add]; congr 1; ring
  have h1440 : (1440 : ℝ) ≤ exp 1440 := by linarith [add_one_le_exp (1440 : ℝ)]
  have h1 : 1440 * zc * (s * L) ≤ exp 1440 * exp (Lm / 10) * exp Lm :=
    mul_le_mul (mul_le_mul h1440 hzc hzc0 (exp_pos _).le) hsL' (mul_nonneg hs hL0)
      (by positivity)
  have h2 : 1440 * zc * s * L * exp (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5)) ≤
      exp 1440 * exp (Lm / 10) * exp Lm * exp (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5)) := by
    have : 1440 * zc * s * L = 1440 * zc * (s * L) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have h3 : exp 1440 * exp (Lm / 10) * exp Lm *
      exp (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5)) =
      exp (1440 + Lm / 10 + Lm + (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5))) := by
    rw [← exp_add, ← exp_add, ← exp_add]
  have h4 : exp (1440 + Lm / 10 + Lm + (34 * ll2 + (-(ly / 10) + uk + 2 + Lm / 5))) ≤ 1 := by
    rw [exp_le_one_iff]; linarith
  linarith

end AP4a


/-- `z₀ ≥ exp(4u₀(ln y₁ − κ₀) − 2)` and `z₀ > 0`. -/
theorem AP4aHyp.z_lower {P : Params} {y₁ u₀ z₀ R mAP : ℕ} (hA : AP4aHyp P y₁ u₀ z₀ R mAP)
    (hX : 0 < X0 z₀ R mAP) :
    (0 : ℝ) < z₀ ∧ exp (4 * u₀ * (log y₁ - κ0) - 2) ≤ z₀ := by
  have hz := hA.1.2.2.2
  have hz0 : (0 : ℝ) < z₀ := by
    have : (0 : ℝ) ≤ mAP * R := by positivity
    unfold X0 at hX; linarith
  have hlogz : 4 * u₀ * (log y₁ - κ0) - 2 ≤ log (z₀ : ℝ) := by
    have := (abs_le.1 hz).2; linarith
  exact ⟨hz0, (Real.le_log_iff_exp_le hz0).1 hlogz⟩

/-- `X₀ ≥ z₀/2` (from `H ≤ X₀ e^{−29(ln ln N)²}`). -/
theorem AP4aHyp.X0_ge_half {P : Params} (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : AP4aHyp P y₁ u₀ z₀ R mAP) (hX : 0 < X0 z₀ R mAP) :
    (z₀ : ℝ) / 2 ≤ X0 z₀ R mAP := by
  have hhi := hA.2.2.2.2
  have he29 := AP4a.exp_neg29_le_half hL
  have hHdef : H mAP R = 2 * ((mAP : ℝ) * R) := by unfold H; ring
  have h1 := hhi.trans (mul_le_mul_of_nonneg_left he29 hX.le)
  have h2 : X0 z₀ R mAP = z₀ - mAP * R := rfl
  linarith

/-- `2R + 1 ≥ 4 e^{34 (ln ln N)²}` (the paper's `R ≥ y₁^{20}`, `paper.txt:1700`). -/
theorem AP4a.R_large {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : AP4aHyp P y₁ u₀ z₀ R mAP) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP) :
    4 * exp (34 * P.llN ^ 2) ≤ 2 * (R : ℝ) + 1 := by
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  obtain ⟨⟨hadm, -, -, hz⟩, hQ, -, hlo, hhi⟩ := hA
  obtain ⟨hBy, -, hu, -, -, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hly := AP4a.logy_ge hP hL hBy
  have hy1' := AP4a.one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hy1 : 1 ≤ y₁ := by exact_mod_cast hy1'.le
  have hκ := Params.κ0_bounds
  have hll2 := AP4a.llN_sq_le hL
  have hHdef : H mAP R = 2 * ((mAP : ℝ) * R) := by unfold H; ring
  have hyp : (y₁ : ℝ) ^ u₀ = exp (u₀ * log y₁) := by rw [exp_nat_mul, exp_log hy0]
  have hmq : (mAP : ℝ) ≤ exp (u₀ * log y₁) := by
    rw [← hyp]; exact_mod_cast hQ.trans (QAP_le_pow u₀ hy1)
  have hHlow : (z₀ : ℝ) / 2 * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R :=
    le_trans (mul_le_mul_of_nonneg_right hX2 (exp_pos _).le) hlo
  have hmul : H mAP R ≤ (mAP : ℝ) * (2 * R + 1) := by
    rw [hHdef]; nlinarith [(Nat.cast_nonneg mAP : (0 : ℝ) ≤ mAP)]
  have hexp10 : (8 : ℝ) ≤ exp 10 := by linarith [add_one_le_exp (10 : ℝ)]
  have hlin : 34 * P.llN ^ 2 + u₀ * log y₁ + 10 ≤
      (4 * u₀ * (log y₁ - κ0) - 2) + (-1 / 5 * Lambda13 (P.N : ℝ)) := by
    have h1 : 10 * (3 * log (y₁ : ℝ) - 4 * κ0) ≤ u₀ * (3 * log (y₁ : ℝ) - 4 * κ0) :=
      mul_le_mul_of_nonneg_right hu10 (by linarith [hκ.2])
    nlinarith [hκ.2]
  have e1 : 8 * (exp (34 * P.llN ^ 2) * exp (u₀ * log y₁)) ≤
      exp (4 * u₀ * (log y₁ - κ0) - 2) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
    rw [← exp_add, ← exp_add]
    calc 8 * exp (34 * P.llN ^ 2 + u₀ * log y₁)
        ≤ exp 10 * exp (34 * P.llN ^ 2 + u₀ * log y₁) :=
          mul_le_mul_of_nonneg_right hexp10 (exp_pos _).le
      _ = exp (34 * P.llN ^ 2 + u₀ * log y₁ + 10) := by rw [← exp_add, add_comm]
      _ ≤ _ := exp_le_exp.2 hlin
  have hA1 : 8 * (exp (34 * P.llN ^ 2) * exp (u₀ * log y₁)) ≤
      2 * ((z₀ : ℝ) / 2 * exp (-1 / 5 * Lambda13 (P.N : ℝ))) := by
    calc _ ≤ _ := e1
      _ ≤ (z₀ : ℝ) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) :=
          mul_le_mul_of_nonneg_right hz1 (exp_pos _).le
      _ = _ := by ring
  have hmain : 4 * exp (34 * P.llN ^ 2) * exp (u₀ * log y₁) ≤
      (2 * (R : ℝ) + 1) * exp (u₀ * log y₁) := by
    calc 4 * exp (34 * P.llN ^ 2) * exp (u₀ * log y₁)
        ≤ (z₀ : ℝ) / 2 * exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by linarith
      _ ≤ H mAP R := hHlow
      _ ≤ (mAP : ℝ) * (2 * R + 1) := hmul
      _ ≤ exp (u₀ * log y₁) * (2 * R + 1) :=
          mul_le_mul_of_nonneg_right hmq (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hmain (exp_pos _)

/-! ### Skeleton steps of Lemma 3.5(4)(a) (Pass 1, D9) -/

/-- **L3.5(4a) step (parameters)** (`paper.txt:1661–1690`): `m_AP ≥ 1` and `X₀ > 0` (both
because `g_AP ≤ y₁^{3/10}` while `z₀ ≈ y₁^{4u₀}`, and `L_N(1/3,−1/5) < e^{−29(ln ln N)²}`), and
`δ₁ ∈ (0, 1/2]`, `η₁ ∈ (0, 1/8]`, so Lemma 3.1 applies. -/
theorem lemma_3_5_4a_step_params : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      0 < mAP ∧ 0 < X0 z₀ R mAP ∧ δ1 z₀ R mAP ∈ Set.Ioc 0 (1 / 2) ∧ η1 P ∈ Set.Ioc 0 (1 / 8) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_exp_loglog_le (a := 30) (η := 1 / 8) (by norm_num)
    (by norm_num), eventually_exp_loglog_le (a := 29) (η := 1 / 2) (by norm_num) (by norm_num)]
    with N hL h30 h29 P hPN hP y₁ u₀ z₀ R mAP hA
  subst hPN
  obtain ⟨⟨hadm, -, -, hz⟩, -, -, hlo, hhi⟩ := hA
  obtain ⟨hBy, -, hu, -, -, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  -- `log y₁ ≥ 1`
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hy0 : (0 : ℝ) < y₁ := lt_of_lt_of_le (rpow_pos_of_pos hB0 _) hBy
  have hly : 1 ≤ log (y₁ : ℝ) := by
    have h1 : log ((P.B : ℝ) ^ (0.99 : ℝ)) ≤ log y₁ := log_le_log (rpow_pos_of_pos hB0 _) hBy
    rw [log_rpow hB0] at h1
    nlinarith
  have hκ := Params.κ0_bounds
  -- `z₀ > 0`
  have hz0 : (0 : ℝ) < z₀ := by
    rcases Nat.eq_zero_or_pos z₀ with h | h
    · exfalso
      rw [h] at hz
      simp only [Nat.cast_zero, log_zero, sub_zero] at hz
      have := (abs_le.1 hz).2
      nlinarith
    · exact_mod_cast h
  have he29 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hLpos : 0 < L13 P.N (-1 / 5) := exp_pos _
  have hH0 : 0 ≤ H mAP R := by unfold H; positivity
  -- `X₀ > 0`
  have hX : 0 < X0 z₀ R mAP := by
    by_contra h; push Not at h
    have h1 : H mAP R ≤ 0 := hhi.trans (mul_nonpos_of_nonpos_of_nonneg h he29.le)
    have h2 : (mAP : ℝ) * R = 0 := by unfold H at h1 hH0; linarith
    unfold X0 at h; linarith
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX hLpos) hlo
  have hm : 0 < mAP := by
    rcases Nat.eq_zero_or_pos mAP with h | h
    · rw [h] at hHpos; unfold H at hHpos; simp at hHpos
    · exact h
  refine ⟨hm, hX, ⟨div_pos hHpos hX, ?_⟩, ⟨exp_pos _, ?_⟩⟩
  · unfold δ1
    rw [div_le_iff₀ hX]
    have : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by unfold Params.llN; exact h29
    nlinarith
  · unfold η1 Params.llN; exact h30


/-- **L3.5(4a) step (reduction to `m′`)** (`paper.txt:1662–1680`): "Because `g_AP ≤ y₁^{3/10} <
y₁/2`, every representation `n = m₁p₁⋯p_{4u₀−1}` with `g_AP ∣ n` has `gcd(g_AP, p₁⋯p_{4u₀−1}) = 1`,
forcing `g_AP ∣ m₁`", so
`Σ := ∑_{t=−R}^{R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g_AP n′/X₀)`. -/
theorem lemma_3_5_4a_step_reduce : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      F u₀ R * avgW y₁ u₀ z₀ mAP R =
        Sig y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) := by
  refine (lemma_3_5_4a_step_params.and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL))).mono fun P hP ⟨hpar, hL⟩ y₁ u₀ z₀ R mAP hA => ?_
  classical
  obtain ⟨hm0, hX0, ⟨hδ0, -⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  obtain ⟨⟨hadm, -, hgy, -⟩, -, -, -, hhi⟩ := hA
  set G := g z₀ mAP with hG
  set M' := m' z₀ mAP with hM'
  set Z' := z' z₀ mAP with hZ'
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_right _ hm0
  have hGM : G * M' = mAP := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hGZ : G * Z' = z₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hcopZ : Nat.Coprime Z' M' := Nat.coprime_div_gcd_div_gcd hG0
  -- `2G < y₁`
  have hy2 : 2 * G < y₁ := by
    obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
    have hl := hL.lam
    have hBy := hadm.1
    have hy : (1024 : ℝ) ≤ y₁ := by
      refine le_trans ?_ hBy
      rw [rpow_def_of_pos hB0]
      have h2 : (1024 : ℝ) ≤ exp 10 := by
        have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
        rw [this]
        calc (1024 : ℝ) = 2 ^ 10 := by norm_num
          _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
      exact h2.trans (exp_le_exp.2 (by linarith))
    have hy0 : (0 : ℝ) ≤ y₁ := by linarith
    have hsplit : (y₁ : ℝ) = (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      rw [← rpow_add (by linarith)]; norm_num
    have h7 : (128 : ℝ) ≤ (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      have : (1024 : ℝ) ^ ((7 : ℝ) / 10) = 128 := by
        rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      rw [← this]; exact rpow_le_rpow (by norm_num) hy (by norm_num)
    have h3 : 0 < (y₁ : ℝ) ^ ((3 : ℝ) / 10) := rpow_pos_of_pos (by linarith) _
    have hGr : (G : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) := hgy
    have : (2 * G : ℝ) < y₁ := by nlinarith
    exact_mod_cast this
  -- `X₀ + H = z₀ + m R`, `m R ≤ z₀`
  have hXH : X0 z₀ R mAP + H mAP R = z₀ + mAP * R := by unfold X0 H; ring
  have hmR : (mAP : ℝ) * R ≤ z₀ := by
    have h1 : exp (-29 * P.llN ^ 2) ≤ 1 := by
      rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
    have h2 : H mAP R ≤ X0 z₀ R mAP := hhi.trans (mul_le_of_le_one_right hX0.le h1)
    unfold H X0 at h2; linarith
  have hM0 : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h, mul_zero] at hGM; omega
    · exact h
  have hX0' : X0 z₀ R mAP = z₀ - mAP * R := rfl
  -- the key identity
  have hkey : ∀ t : ℤ, (G : ℤ) * (Z' + M' * t) = z₀ + mAP * t := by
    intro t
    have e1 : (G : ℤ) * Z' = z₀ := by exact_mod_cast hGZ
    have e2 : (G : ℤ) * M' = mAP := by exact_mod_cast hGM
    rw [mul_add, e1, ← mul_assoc, e2]
  -- positivity on the window
  have hpos : ∀ t ∈ Finset.Icc (-(R : ℤ)) R, X0 z₀ R mAP ≤ ((z₀ + mAP * t : ℤ) : ℝ) ∧
      ((z₀ + mAP * t : ℤ) : ℝ) ≤ X0 z₀ R mAP + H mAP R := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
    have h1' : -(R : ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t : ℝ) ≤ R := by exact_mod_cast h2
    have hm' : (0 : ℝ) ≤ mAP := by positivity
    rw [hXH, hX0']; push_cast
    constructor <;> nlinarith
  -- LHS as a sum of weights
  have hLHS : F u₀ R * avgW y₁ u₀ z₀ mAP R =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (weight y₁ u₀ ((z₀ : ℤ) + mAP * t).toNat : ℝ) := by
    unfold F avgW
    have hR : (0 : ℝ) < 2 * R + 1 := by positivity
    rw [show (2 * (R : ℝ) + 1) * (4 * u₀).factorial * (1 / (2 * R + 1) *
        ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y₁ u₀ (z₀ + mAP * t) : ℝ)) =
        ∑ t ∈ Finset.Icc (-(R : ℤ)) R, ((4 * u₀).factorial : ℝ) * (wt y₁ u₀ (z₀ + mAP * t) : ℝ) by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      field_simp]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hv : (0 : ℤ) < z₀ + mAP * t := by
      have := (hpos t ht).1
      have : (0 : ℝ) < ((z₀ + mAP * t : ℤ) : ℝ) := lt_of_lt_of_le hX0 this
      exact_mod_cast this
    unfold wt; rw [if_pos hv]
    have hF : ((4 * u₀).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- RHS as a sum over the window
  set C : ℕ → Prop := fun n => X0 z₀ R mAP ≤ (G : ℝ) * n ∧ (G : ℝ) * n ≤ X0 z₀ R mAP + H mAP R
  have hRHS : Sig y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ n ∈ ((win z₀).filter fun n => n ≡ Z' [MOD M']).filter C, w' y₁ u₀ z₀ mAP n := by
    unfold Sig
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.indicator_apply]
    have hiff : (G : ℝ) * n / X0 z₀ R mAP ∈ Set.Icc 1 (1 + δ1 z₀ R mAP) ↔ C n := by
      simp only [Set.mem_Icc, C, δ1]
      rw [le_div_iff₀ hX0, div_le_iff₀ hX0, one_mul, add_mul, one_mul, div_mul_cancel₀ _ hX0.ne']
    by_cases hc : C n
    · rw [if_pos (hiff.2 hc), if_pos hc]; simp
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]; simp
  rw [hLHS, hRHS]
  have hMz : (0 : ℤ) < M' := by exact_mod_cast hM0
  have hGz : (0 : ℝ) < G := by exact_mod_cast hG0
  -- `Z' + M' t > 0` on the window
  have hpos' : ∀ t ∈ Finset.Icc (-(R : ℤ)) R, (0 : ℤ) < Z' + M' * t := by
    intro t ht
    have h1 := (hpos t ht).1
    have h2 : (0 : ℝ) < ((G : ℤ) * (Z' + M' * t) : ℤ) := by
      rw [hkey]; exact lt_of_lt_of_le hX0 h1
    have h3 : (0 : ℤ) < (G : ℤ) * (Z' + M' * t) := by exact_mod_cast h2
    exact pos_of_mul_pos_right h3 (by positivity)
  refine Finset.sum_nbij' (fun t => (Z' + M' * t).toNat) (fun n => ((n : ℤ) - Z') / M')
    ?_ ?_ ?_ ?_ ?_
  · -- maps to
    intro t ht
    have hp := hpos' t ht
    have hn : (((Z' + M' * t).toNat : ℕ) : ℤ) = Z' + M' * t := Int.toNat_of_nonneg hp.le
    have hGn : (G : ℝ) * (((Z' + M' * t).toNat : ℕ) : ℝ) = ((z₀ + mAP * t : ℤ) : ℝ) := by
      have : (G : ℤ) * (((Z' + M' * t).toNat : ℕ) : ℤ) = z₀ + mAP * t := by rw [hn]; exact hkey t
      exact_mod_cast this
    simp only [Finset.mem_coe, Finset.mem_filter, win, Finset.mem_Icc, C]
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_, ?_⟩
    · -- `n ≤ 2 z₀`
      have h1 := (hpos t ht).2
      rw [hXH] at h1
      have h2 : ((G * (Z' + M' * t).toNat : ℕ) : ℝ) ≤ 2 * z₀ := by push_cast; rw [hGn]; linarith
      have h3 : G * (Z' + M' * t).toNat ≤ 2 * z₀ := by exact_mod_cast h2
      nlinarith
    · -- congruence
      rw [Nat.modEq_iff_dvd]
      rw [hn]; exact ⟨-t, by ring⟩
    · rw [hGn]; exact (hpos t ht).1
    · rw [hGn]; exact (hpos t ht).2
  · -- maps back
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, win, Finset.mem_Icc, C] at hn
    obtain ⟨⟨-, hmod⟩, hc1, hc2⟩ := hn
    rw [Nat.modEq_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hmod
    have hk' : ((n : ℤ) - Z') / M' = -k := by
      rw [show (n : ℤ) - Z' = M' * (-k) by linarith, Int.mul_ediv_cancel_left _ hMz.ne']
    rw [hk']
    have hnk : (n : ℤ) = Z' + M' * (-k) := by linarith
    have hGn : ((G : ℝ) * n) = ((z₀ + mAP * (-k) : ℤ) : ℝ) := by
      rw [← hkey, ← hnk]; push_cast; ring
    push_cast at hGn
    rw [hX0'] at hc1
    rw [hXH] at hc2
    have hm' : (0 : ℝ) < mAP := by exact_mod_cast hm0
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · have : (-(R : ℝ)) ≤ (-k : ℤ) := by push_cast; nlinarith
      exact_mod_cast this
    · have : ((-k : ℤ) : ℝ) ≤ R := by push_cast; nlinarith
      exact_mod_cast this
  · intro t ht
    have hp := hpos' t ht
    rw [Int.toNat_of_nonneg hp.le, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hMz.ne']
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter] at hn
    have hmod := hn.1.2
    rw [Nat.modEq_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hmod
    rw [show (n : ℤ) - Z' = M' * (-k) by linarith, Int.mul_ediv_cancel_left _ hMz.ne']
    rw [show (Z' : ℤ) + M' * (-k) = n by linarith]
    simp
  · intro t ht
    have hp := hpos' t ht
    have hn : (((Z' + M' * t).toNat : ℕ) : ℤ) = Z' + M' * t := Int.toNat_of_nonneg hp.le
    have hcop : Nat.Coprime (Z' + M' * t).toNat M' := by
      have hmod : (Z' + M' * t).toNat ≡ Z' [MOD M'] := by
        rw [Nat.modEq_iff_dvd, hn]; exact ⟨-t, by ring⟩
      unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hmod]; exact hcopZ
    rw [w'_eq_weight hG0 hy2 hcop]
    congr 2
    have : ((G * (Z' + M' * t).toNat : ℕ) : ℤ) = z₀ + mAP * t := by
      push_cast; rw [hn]; exact hkey t
    rw [← this, Int.toNat_natCast]


/-! ### Early helpers -/

namespace AP4a

theorem exp_one_ge : (2.7 : ℝ) ≤ exp 1 :=
  (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9).le

theorem w'_coprime {y₁ u₀ z₀ mAP n : ℕ} (h : w' y₁ u₀ z₀ mAP n ≠ 0) :
    Nat.Coprime n (m' z₀ mAP) := by
  unfold w' at h
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (by exact_mod_cast h))
  simp only [redReps, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx
  obtain ⟨⟨-, hp⟩, hc, rfl⟩ := hx
  refine Nat.Coprime.mul_left hc (Nat.Coprime.prod_left fun i _ => ?_)
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (hp i)
  exact (Nat.Prime.coprime_iff_not_dvd (Weight.mem_primes.1 hp1).1).2 hp2



theorem nubarRed_le_nubar (X₀ H : ℝ) (hH : 0 ≤ H) (y₁ u₀ m : ℕ) :
    nubarRed X₀ H y₁ u₀ m ≤ nubar X₀ H y₁ u₀ := by
  unfold nubarRed nubar
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    unfold redTuples at hp
    unfold primeTuples
    rw [Fintype.mem_piFinset] at hp ⊢
    intro i
    exact (Finset.mem_filter.1 (hp i)).1
  · intro p _ _
    positivity

end AP4a

/-! ### Counting infrastructure for the tuple sums (principal and heavy terms) -/

namespace AP4a

/-- `2 g_AP < y₁` (`g_AP ≤ y₁^{3/10}` and `y₁ ≥ 1024`). -/
theorem two_g_lt {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : AP4aHyp P y₁ u₀ z₀ R mAP) : 2 * g z₀ mAP < y₁ := by
  obtain ⟨⟨hadm, -, hgy, -⟩, -, -, -, -⟩ := hA
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hBy := hadm.1
  have hy : (1024 : ℝ) ≤ y₁ := by
    refine le_trans ?_ hBy
    rw [rpow_def_of_pos hB0]
    have h2 : (1024 : ℝ) ≤ exp 10 := by
      have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
    exact h2.trans (exp_le_exp.2 (by linarith))
  have hy0 : (0 : ℝ) ≤ y₁ := by linarith
  have hsplit : (y₁ : ℝ) = (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
    rw [← rpow_add (by linarith)]; norm_num
  have h7 : (128 : ℝ) ≤ (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
    have : (1024 : ℝ) ^ ((7 : ℝ) / 10) = 128 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    rw [← this]; exact rpow_le_rpow (by norm_num) hy (by norm_num)
  have h3 : 0 < (y₁ : ℝ) ^ ((3 : ℝ) / 10) := rpow_pos_of_pos (by linarith) _
  have hGr : (g z₀ mAP : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) := hgy
  have : (2 * g z₀ mAP : ℝ) < y₁ := by nlinarith
  exact_mod_cast this

/-- `{k ∈ I′ : gcd(k, m′) = 1, ℓ ≤ k ≤ h}`. -/
noncomputable def Kwin (y₁ g m : ℕ) (ℓ h : ℝ) : Finset ℕ :=
  (redIntsCop y₁ g m).filter fun k => ℓ ≤ (k : ℝ) ∧ (k : ℝ) ≤ h

theorem mem_redIntsCop_iff {y₁ g m k : ℕ} (hg : 0 < g) :
    k ∈ redIntsCop y₁ g m ↔
      (y₁ : ℝ) / (2 * g) < k ∧ (k : ℝ) ≤ (y₁ : ℝ) / g ∧ Nat.Coprime k m := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  simp only [redIntsCop, redInts, Finset.mem_filter, Finset.mem_Icc]
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * g), le_div_iff₀ hgR]
  constructor
  · rintro ⟨⟨⟨-, -⟩, h1, h2⟩, h3⟩
    refine ⟨?_, ?_, h3⟩
    · have : (y₁ : ℝ) < 2 * g * k := by exact_mod_cast h1
      linarith
    · have : ((g * k : ℕ) : ℝ) ≤ y₁ := by exact_mod_cast h2
      push_cast at this; linarith
  · rintro ⟨h1, h2, h3⟩
    have h1' : y₁ < 2 * g * k := by
      have : (y₁ : ℝ) < 2 * g * k := by linarith
      exact_mod_cast this
    have h2' : g * k ≤ y₁ := by
      have : ((g * k : ℕ) : ℝ) ≤ y₁ := by push_cast; linarith
      exact_mod_cast this
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1'
      · exact h
    refine ⟨⟨⟨hk1, ?_⟩, h1', h2'⟩, h3⟩
    calc k ≤ g * k := Nat.le_mul_of_pos_left k hg
      _ ≤ y₁ := h2'

theorem mem_Kwin_iff {y₁ g m : ℕ} (hg : 0 < g) {ℓ h : ℝ} (k : ℕ) :
    k ∈ Kwin y₁ g m ℓ h ↔ (k : ℤ) ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g))).filter
        (fun n => Int.gcd n m = 1) := by
  classical
  have hgcd : Int.gcd (k : ℤ) m = 1 ↔ Nat.Coprime k m := by
    rw [Int.gcd_natCast_natCast]
  simp only [Kwin, Finset.mem_filter, mem_redIntsCop_iff hg, mem_intsIn, hgcd, Int.cast_natCast,
    le_min_iff]
  by_cases hc : (y₁ : ℝ) / (2 * g) < ℓ
  · have hd : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true := decide_eq_true hc
    rw [if_pos hd, max_eq_left hc.le]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨h4, h5, h2⟩, h3⟩
    · rintro ⟨⟨h4, h5, h2⟩, h3⟩
      exact ⟨⟨lt_of_lt_of_le hc h4, h2, h3⟩, h4, h5⟩
  · have hc' : ℓ ≤ (y₁ : ℝ) / (2 * g) := not_lt.1 hc
    have hnc : ¬ (decide ((y₁ : ℝ) / (2 * g) < ℓ) = true) := by simp [hc]
    rw [if_neg hnc, max_eq_right hc']
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h5, h2⟩, h3⟩
    · rintro ⟨⟨h1, h5, h2⟩, h3⟩
      exact ⟨⟨h1, h2, h3⟩, le_trans hc' h1.le, h5⟩

/-- Sums over `Kwin` are sums over the integers of Lemma 3.3 (`intsIn`). -/
theorem Kwin_sum {y₁ g m : ℕ} (hg : 0 < g) {ℓ h : ℝ} (F : ℤ → ℂ) :
    ∑ k ∈ Kwin y₁ g m ℓ h, F (k : ℤ) =
      ∑ n ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1), F n := by
  classical
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  refine Finset.sum_bij (fun k _ => (k : ℤ)) (fun k hk => (mem_Kwin_iff hg k).1 hk)
    ?_ ?_ ?_
  · intro a _ b _ hab; exact_mod_cast hab
  · intro z hz
    have hz1 := (mem_intsIn _ _ _ z).1 (Finset.mem_filter.1 hz).1
    have hpos : 0 ≤ z := by
      have h1 : (0 : ℝ) ≤ (z : ℝ) := by
        by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
        · rw [if_pos hcl] at hz1
          exact le_trans (le_trans hc0 (le_max_right _ _)) hz1.1
        · rw [if_neg hcl] at hz1
          exact le_trans (le_trans hc0 (le_max_right _ _)) hz1.1.le
      exact_mod_cast h1
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hpos⟩
    rw [mem_Kwin_iff hg, Int.toNat_of_nonneg hpos]
    exact hz
  · intro k _; rfl

/-- **Lemma 3.3(1) on a window of `I′`** (principal-term count). -/
theorem Kwin_count {y₁ g m : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {ℓ h z : ℝ} {ℓ0 : ℕ} (hℓ : 0 ≤ ℓ)
    (hz : 16 ≤ z) (hℓ0 : 8 * log (log z) ≤ ℓ0) :
    |((Kwin y₁ g m ℓ h).card : ℝ) - (Nat.totient m : ℝ) / m *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g)))| ≤
      (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) + 2 * z ^ (2 * ℓ0) +
          omega m := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  have hα0 : 0 ≤ max ℓ ((y₁ : ℝ) / (2 * g)) := le_trans hℓ (le_max_left _ _)
  have hcard : ((Kwin y₁ g m ℓ h).card : ℝ) =
      (((intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1)).card : ℝ) := by
    have := Kwin_sum (y₁ := y₁) (m := m) hg (ℓ := ℓ) (h := h) (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rcases le_or_gt (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) with hαβ | hαβ
  · have h3 := lemma_3_3_1 z ℓ0 m (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) hz hℓ0 hm hα0 hαβ
    rw [hcard, max_eq_right (sub_nonneg.2 hαβ)]
    exact h3
  · have hempty : (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
      have hn1 := (mem_intsIn _ _ _ n).1 (Finset.mem_filter.1 hn).1
      by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
      · rw [if_pos hcl] at hn1; linarith [hn1.1, hn1.2]
      · rw [if_neg hcl] at hn1; linarith [hn1.1, hn1.2]
    have hz0 : (0 : ℝ) < z := by linarith
    have h1 : (0 : ℝ) ≤ z ^ (2 * ℓ0) := pow_nonneg hz0.le _
    have h2 : (0 : ℝ) ≤ (omega m : ℝ) := Nat.cast_nonneg _
    rw [hcard, hempty, max_eq_left (by linarith)]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith

/-- **Lemma 3.3(2) on a window of `I′`** (heavy-character count). -/
theorem Kwin_chi (hPV : PolyaVinogradov) {y₁ g m : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {ℓ h z : ℝ}
    {ℓ0 : ℕ} (hℓ : 0 ≤ ℓ) (hz : 16 ≤ z) (hℓ0 : 8 * log (log z) ≤ ℓ0) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) (hrm : r ∣ m) :
    ‖∑ k ∈ Kwin y₁ g m ℓ h, χ (k : ZMod r)‖ ≤
      (omega m / z + exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) +
        z ^ (2 * ℓ0) * sqrt r * log r + z ^ (2 * ℓ0) + omega m := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  have hα0 : 0 ≤ max ℓ ((y₁ : ℝ) / (2 * g)) := le_trans hℓ (le_max_left _ _)
  have hz0 : (0 : ℝ) < z := by linarith
  have hsum : ∑ k ∈ Kwin y₁ g m ℓ h, χ (k : ZMod r) =
      ∑ n ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1), χ (n : ZMod r) := by
    have := Kwin_sum (y₁ := y₁) (m := m) hg (ℓ := ℓ) (h := h) (fun n : ℤ => χ (n : ZMod r))
    simpa only [Int.cast_natCast] using this
  rcases le_or_gt (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) with hαβ | hαβ
  · have h3 := lemma_3_3_2 hPV z ℓ0 m (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) hz hℓ0 hm hα0 hαβ r χ hr hχ hrm
    rw [hsum, max_eq_right (sub_nonneg.2 hαβ)]
    exact h3
  · have hempty : (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
      have hn1 := (mem_intsIn _ _ _ n).1 (Finset.mem_filter.1 hn).1
      by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
      · rw [if_pos hcl] at hn1; linarith [hn1.1, hn1.2]
      · rw [if_neg hcl] at hn1; linarith [hn1.1, hn1.2]
    rw [hsum, hempty, Finset.sum_empty, norm_zero]
    have hr0 : (0 : ℝ) ≤ log r := Real.log_nonneg (by exact_mod_cast hr.le)
    have h1 : 0 ≤ (omega m / z + exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) :=
      mul_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hz0.le) (exp_pos _).le)
        (le_max_left _ _)
    have h3 : 0 ≤ z ^ (2 * ℓ0) := pow_nonneg hz0.le _
    have h2 : 0 ≤ z ^ (2 * ℓ0) * sqrt r * log r :=
      mul_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _)) hr0
    have h4 : (0 : ℝ) ≤ omega m := Nat.cast_nonneg _
    linarith

theorem win_iff {g P k : ℕ} {X0' : ℝ} (hX : 0 < X0') (hg : 0 < g) (hP : 0 < P) (lo hi : ℝ) :
    ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0' ∈ Set.Icc lo hi) ↔
      (lo * X0' / (g * P) ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi * X0' / (g * P)) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have e : (g : ℝ) * ((k * P : ℕ) : ℝ) = (k : ℝ) * (g * P) := by push_cast; ring
  rw [Set.mem_Icc, e, le_div_iff₀ hX, div_le_iff₀ hX, div_le_iff₀ hq, le_div_iff₀ hq]

/-- The window of `P(y₁)`-tuple counts: `|{k ∈ I′ : lo ≤ g P k / X₀ ≤ hi}|`. -/
theorem sum_indicator_Icc {y₁ g m : ℕ} {X0' : ℝ} (hX : 0 < X0') (hg : 0 < g) {P : ℕ}
    (hP : 0 < P) (lo hi : ℝ) :
    ∑ k ∈ redIntsCop y₁ g m, (Set.Icc lo hi).indicator (1 : ℝ → ℝ)
        ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0') =
      ((Kwin y₁ g m (lo * X0' / (g * P)) (hi * X0' / (g * P))).card : ℝ) := by
  classical
  have hiff : ∀ k : ℕ, ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0' ∈ Set.Icc lo hi) ↔
      (lo * X0' / (g * P) ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi * X0' / (g * P)) := fun k =>
    win_iff hX hg hP lo hi
  calc ∑ k ∈ redIntsCop y₁ g m, (Set.Icc lo hi).indicator (1 : ℝ → ℝ)
        ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0')
      = ∑ k ∈ redIntsCop y₁ g m, (if (lo * X0' / (g * P) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ hi * X0' / (g * P)) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Set.indicator_apply, Pi.one_apply]
        exact if_congr (hiff k) rfl rfl
    _ = _ := by rw [Finset.sum_boole] <;> rfl

/-- The window length, rescaled: `max 0 (min (b/(gP)) (y₁/g) − max (a/(gP)) (y₁/(2g))) =
max 0 (min b (y₁P) − max a (y₁P/2)) / (gP)`. -/
theorem win_len {y₁ g P : ℕ} (hg : 0 < g) (hP : 0 < P) (a b : ℝ) :
    max 0 (min (b / (g * P)) ((y₁ : ℝ) / g) - max (a / (g * P)) ((y₁ : ℝ) / (2 * g))) =
      max 0 (min b (y₁ * P) - max a (y₁ * P / 2)) / (g * P) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have e1 : (y₁ : ℝ) / g = (y₁ * P) / (g * P) := (mul_div_mul_right _ _ hPR.ne').symm
  have e2 : (y₁ : ℝ) / (2 * g) = (y₁ * P / 2) / (g * P) := by
    field_simp
  rw [e1, e2, min_div_div_right hq.le, max_div_div_right hq.le, ← sub_div]
  have := max_div_div_right hq.le 0 (min b (y₁ * P) - max a (y₁ * P / 2))
  rwa [zero_div] at this

/-- `ψ`-sum over `ℕ` as a sum over prime tuples, for `χ = 1` (the principal character). -/
theorem Mψ_eq_tuples (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP)
    (hXz : X0 z₀ R mAP ≤ z₀) (ψ : ℝ → ℝ) (hψ : ∀ u, 0 < u → ψ u ≠ 0 → u ≤ 2) :
    Mψ y₁ u₀ z₀ R mAP ψ =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) := by
  classical
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  haveI : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hM : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) = Sχ y₁ u₀ z₀ R mAP 1 ψ := by
    unfold Mψ Sχ; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w' y₁ u₀ z₀ mAP n = 0
    · simp [hw]
    · have hun : IsUnit (n : ZMod (m' z₀ mAP)) :=
        (ZMod.isUnit_iff_coprime n (m' z₀ mAP)).2 (w'_coprime hw)
      rw [MulChar.one_apply hun, mul_one]
  have h1 := Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz 1 ψ hψ
  have hone : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
      (1 : DirichletCharacter ℂ (m' z₀ mAP)) ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) = 1 := by
    intro p hp k hk
    have hkc : Nat.Coprime k (m' z₀ mAP) := (Finset.mem_filter.1 hk).2
    have hpc : Nat.Coprime (∏ i, p i) (m' z₀ mAP) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)
      exact (Nat.Prime.coprime_iff_not_dvd (Weight.mem_primes.1 hp1).1).2 hp2
    have hun : IsUnit ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.mul_left hkc hpc)
    exact MulChar.one_apply hun
  apply Complex.ofReal_injective
  rw [hM, h1]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk => ?_
  rw [hone p hp k hk, one_mul]

end AP4a

/-! ### Numerical and analytic helpers for the principal and heavy steps -/

namespace AP4a

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  have h2 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  exact h.trans h2

/-- No primitive character has conductor `2`. -/
theorem prim_ne_two {r : ℕ} (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hr : r = 2) :
    False := by
  subst hr
  have h1 : χ = 1 := by
    refine MulChar.ext' fun a => ?_
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      rw [show u = 1 from Subsingleton.elim u 1]
      simp
    · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit 1 ha]
  have h2 : DirichletCharacter.conductor χ = 1 := by
    rw [h1]; exact DirichletCharacter.conductor_one
  have h3 : DirichletCharacter.conductor χ = 2 := hχ
  omega

theorem exp_two_ge : (4 : ℝ) ≤ exp 2 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
    _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) exp_one_ge 2

theorem exp_seven_ge : (1000 : ℝ) ≤ exp 7 := by
  have h : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (1000 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) exp_one_ge 7

theorem exp_four_ge : (41 : ℝ) ≤ exp 4 := by
  have h : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (41 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) exp_one_ge 4

/-- `4 ln N ≤ e^{5 (ln ln N)²}` and `96 ln N ≤ e^{(ln ln N)²}`. -/
theorem lnN_le_exp {P : Params} (hL : LargeN P.N) :
    4 * log (P.N : ℝ) ≤ exp (5 * P.llN ^ 2) ∧ 1000 * log (P.N : ℝ) ≤ exp (P.llN ^ 2) := by
  have hll := hL.loglog
  have hL0 : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hlogN : log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log hL0).symm
  have hsq : log (log (P.N : ℝ)) + 7 ≤ P.llN ^ 2 := by
    unfold Params.llN; nlinarith
  constructor
  · calc 4 * log (P.N : ℝ) = 4 * exp (log (log (P.N : ℝ))) := by rw [← hlogN]
      _ ≤ exp 2 * exp (log (log (P.N : ℝ))) :=
          mul_le_mul_of_nonneg_right exp_two_ge (exp_pos _).le
      _ = exp (2 + log (log (P.N : ℝ))) := (exp_add _ _).symm
      _ ≤ exp (5 * P.llN ^ 2) := exp_le_exp.2 (by nlinarith)
  · calc 1000 * log (P.N : ℝ) = 1000 * exp (log (log (P.N : ℝ))) := by rw [← hlogN]
      _ ≤ exp 7 * exp (log (log (P.N : ℝ))) :=
          mul_le_mul_of_nonneg_right exp_seven_ge (exp_pos _).le
      _ = exp (7 + log (log (P.N : ℝ))) := (exp_add _ _).symm
      _ ≤ exp (P.llN ^ 2) := exp_le_exp.2 (by linarith)

/-- Facts on `z = ⌈e^{40(ln ln N)²}⌉` and `ℓ₀ = ⌈35(ln ln N)²⌉` (`paper.txt:1706`). -/
theorem z_facts {P : Params} (hL : LargeN P.N) :
    16 ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ∧
    8 * log (log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) ∧
    exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ∧
    35 * P.llN ^ 2 ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) := by
  have h1 := one_le_llN_sq hL
  have hz_ge : exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hl_ge : 35 * P.llN ^ 2 ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hz16 : (16 : ℝ) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by
    have := add_one_le_exp (40 * P.llN ^ 2)
    linarith
  refine ⟨hz16, ?_, hz_ge, hl_ge⟩
  have hzpos : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hz_le : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ exp (41 * P.llN ^ 2) := by
    have := (Nat.ceil_lt_add_one (exp_pos (40 * P.llN ^ 2)).le).le
    have h2 : exp (41 * P.llN ^ 2) = exp (40 * P.llN ^ 2) * exp (P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3 : P.llN ^ 2 + 1 ≤ exp (P.llN ^ 2) := add_one_le_exp _
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (40 * P.llN ^ 2)).le,
      mul_nonneg (exp_pos (40 * P.llN ^ 2)).le (by linarith : (0 : ℝ) ≤ P.llN ^ 2 - 1)]
  have hlz : log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ 41 * P.llN ^ 2 := by
    calc log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ log (exp (41 * P.llN ^ 2)) :=
          Real.log_le_log hzpos hz_le
      _ = 41 * P.llN ^ 2 := Real.log_exp _
  have hlz0 : 0 < log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have h2 : log (log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) ≤ log (41 * P.llN ^ 2) :=
    Real.log_le_log hlz0 hlz
  have h3 : log (41 * P.llN ^ 2) = log 41 + log (P.llN ^ 2) :=
    Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < P.llN ^ 2).ne'
  have h4 : log (41 : ℝ) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_four_ge
  have h5 : log (P.llN ^ 2) ≤ P.llN ^ 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- `ω/z ≤ ½ e^{−35(ln ln N)²}` for `ω ≤ 2 ln N` (`z ≥ e^{40(ln ln N)²}`). -/
theorem z_coef {P : Params} (hL : LargeN P.N) {w : ℝ} (hw : w ≤ 2 * log (P.N : ℝ)) :
    w / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ (1 / 2) * exp (-35 * P.llN ^ 2) := by
  obtain ⟨hz16, -, hz_ge, -⟩ := z_facts hL
  have hz0 : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hb := (lnN_le_exp hL).1
  rw [div_le_iff₀ hz0]
  have e : exp (-35 * P.llN ^ 2) * exp (40 * P.llN ^ 2) = exp (5 * P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left hz_ge (exp_pos (-35 * P.llN ^ 2)).le
  nlinarith [h1, e, hb]

/-- `z^{2ℓ₀} ≥ e^{40 (ln ln N)²}`. -/
theorem zc_ge {P : Params} (hL : LargeN P.N) : exp (40 * P.llN ^ 2) ≤ zc P := by
  obtain ⟨hz16, -, hz_ge, -⟩ := z_facts hL
  have hz1 : (1 : ℝ) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have h2 : 1 ≤ 2 * ⌈35 * P.llN ^ 2⌉₊ := by
    have : 1 ≤ ⌈35 * P.llN ^ 2⌉₊ := by
      rw [Nat.one_le_ceil_iff]; have := one_le_llN_sq hL; linarith
    omega
  unfold zc
  calc exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := hz_ge
    _ = ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hz1 h2

/-- **Abel summation against a smooth cutoff** with total variation `2`: if the partial sums of
`c'` are bounded by `M` on `[1/2, b]`, then `|∑_k ψ(cc·k) c'_k| ≤ 3M`. -/
theorem abel_psi {ψ : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 ψ (Set.Ioi 0))
    (hr : ∀ u : ℝ, 0 < u → ψ u ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∫ u in Set.Ioi (0 : ℝ), |deriv ψ u| = 2) {cc : ℝ} (hcc : 0 < cc)
    (c' : ℕ → ℂ) (hc0 : c' 0 = 0) {b M : ℝ} (hb : 1 / 2 ≤ b)
    (hM : ∀ t ∈ Set.Icc (1 / 2 : ℝ) b, ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ M) :
    ‖∑ k ∈ Finset.Ioc 0 ⌊b⌋₊, (ψ (cc * k) : ℂ) * c' k‖ ≤ 3 * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (1 / 2) ⟨le_rfl, hb⟩)
  have hvi : MeasureTheory.IntegrableOn (fun u : ℝ => |deriv ψ u|) (Set.Ioi 0) := by
    by_contra hnot
    have h0 := MeasureTheory.integral_undef hnot
    have : (2 : ℝ) = 0 := hv.symm.trans h0
    norm_num at this
  have hψd : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ ψ x := fun x hx =>
    (hcd.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)
  obtain ⟨f, hfe⟩ : ∃ f : ℝ → ℂ, f = fun u : ℝ => ((ψ (cc * u) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hf_cd : ContDiffOn ℝ 1 f (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (fun u : ℝ => ψ (cc * u)) (Set.Ioi 0) :=
      hcd.comp (f := fun u : ℝ => cc * u) (contDiffOn_const.mul contDiffOn_id)
        (fun u hu => mul_pos hcc hu)
    rw [hfe]
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).congr ?_
    intro u _
    simp
  have hf_diff : ∀ t ∈ Set.Icc (1 / 2 : ℝ) b, DifferentiableAt ℝ f t := fun t ht =>
    (hf_cd.differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds (by linarith [ht.1]))
  have hf_dc : ContinuousOn (deriv f) (Set.Ioi 0) :=
    hf_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (1 / 2 : ℝ) b) :=
    (hf_dc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c' (f := f) (a := 1 / 2) (b := b)
    (by norm_num) hb hf_diff hf_int
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, hc0, mul_zero, sub_zero] at habel
  have habel' : ∑ k ∈ Finset.Ioc 0 ⌊b⌋₊, (ψ (cc * k) : ℂ) * c' k =
      f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k) -
        ∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k := by
    subst hfe
    exact habel
  -- the derivative of `f`
  have hderivnorm : ∀ t : ℝ, 0 < t → ‖deriv f t‖ = cc * |deriv ψ (cc * t)| := by
    intro t ht
    have e1 : deriv (fun u : ℝ => ((ψ (cc * u) : ℝ) : ℂ)) t =
        cc • deriv (fun v : ℝ => ((ψ v : ℝ) : ℂ)) (cc * t) :=
      deriv_comp_mul_left cc (fun v : ℝ => ((ψ v : ℝ) : ℂ)) t
    have e2 : deriv (fun v : ℝ => ((ψ v : ℝ) : ℂ)) (cc * t) = ((deriv ψ (cc * t) : ℝ) : ℂ) :=
      (hψd _ (mul_pos hcc ht)).hasDerivAt.ofReal_comp.deriv
    rw [hfe, e1, e2, norm_smul, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_pos hcc]
  have hTV : ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ ≤ 2 := by
    have e : ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ =
        ∫ t in Set.Ioc (1 / 2 : ℝ) b, cc * |deriv ψ (cc * t)| := by
      refine MeasureTheory.integral_congr_ae ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
      exact Filter.Eventually.of_forall fun t ht => hderivnorm t (by linarith [ht.1])
    have h1 : ∫ t in (1 / 2 : ℝ)..b, cc * |deriv ψ (cc * t)| =
        ∫ v in (cc * (1 / 2))..(cc * b), |deriv ψ v| := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun v => |deriv ψ v|) hcc.ne', smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hcc.ne', one_mul]
    have hle : cc * (1 / 2) ≤ cc * b := mul_le_mul_of_nonneg_left hb hcc.le
    rw [e, ← intervalIntegral.integral_of_le hb, h1, intervalIntegral.integral_of_le hle]
    refine le_trans (MeasureTheory.setIntegral_mono_set hvi ?_ ?_) hv.le
    · exact Filter.Eventually.of_forall fun v => abs_nonneg _
    · refine Filter.Eventually.of_forall fun v (hv' : v ∈ Set.Ioc (cc * (1 / 2)) (cc * b)) => ?_
      show v ∈ Set.Ioi (0 : ℝ)
      exact lt_of_le_of_lt (by linarith : (0 : ℝ) ≤ cc * (1 / 2)) hv'.1
  have h1 : ‖f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k)‖ ≤ M := by
    rw [norm_mul, hfe]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hb0 : 0 < b := by linarith
    have := hr (cc * b) (mul_pos hcc hb0)
    rw [abs_of_nonneg this.1]
    calc ψ (cc * b) * ‖∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k‖ ≤ 1 * M :=
          mul_le_mul this.2 (hM b ⟨hb, le_rfl⟩) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have h2 : ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ 2 * M := by
    have hint2 : MeasureTheory.IntegrableOn (fun t => M * ‖deriv f t‖) (Set.Ioc (1 / 2 : ℝ) b) :=
      ((hf_int.mono_set Set.Ioc_subset_Icc_self).norm).const_mul M
    calc ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖
        ≤ ∫ t in Set.Ioc (1 / 2 : ℝ) b, M * ‖deriv f t‖ := by
          refine MeasureTheory.norm_integral_le_of_norm_le hint2 ?_
          refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [norm_mul]
          calc ‖deriv f t‖ * ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ ‖deriv f t‖ * M :=
                mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
            _ = M * ‖deriv f t‖ := mul_comm _ _
      _ = M * ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left hTV hM0
      _ = 2 * M := mul_comm _ _
  rw [habel']
  calc _ ≤ ‖f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k)‖ +
        ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ :=
        norm_sub_le _ _
    _ ≤ 3 * M := by linarith

/-- A window count (upper bound), from Lemma 3.3(1) (used for the edge intervals):
`|{k ∈ Kwin}| ≤ (φ(m)/m + E₁) · (hi − lo)^+ X₀/(gP) + 2z^{2ℓ₀} + ω(m)`. -/
theorem win_cnt_le {y₁ g m P : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {X0' z : ℝ} {ℓ0 : ℕ}
    (hX : 0 < X0') (hP : 0 < P) {lo hi : ℝ} (hlo : 0 ≤ lo) (hz : 16 ≤ z)
    (hℓ0 : 8 * log (log z) ≤ ℓ0) :
    ((Kwin y₁ g m (lo * X0' / (g * P)) (hi * X0' / (g * P))).card : ℝ) ≤
      ((Nat.totient m : ℝ) / m + (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ)))) *
        max 0 (hi * X0' / (g * P) - lo * X0' / (g * P)) + 2 * z ^ (2 * ℓ0) + omega m := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have hℓ : 0 ≤ lo * X0' / (g * P) := div_nonneg (mul_nonneg hlo hX.le) hq.le
  have h := Kwin_count (y₁ := y₁) (g := g) (m := m) hg hm (h := hi * X0' / (g * P)) hℓ hz hℓ0
  obtain ⟨h1, h2⟩ := abs_le.1 h
  set Lp := max 0 (min (hi * X0' / (g * P)) ((y₁ : ℝ) / g) -
    max (lo * X0' / (g * P)) ((y₁ : ℝ) / (2 * g))) with hLp
  have hLp0 : 0 ≤ Lp := le_max_left _ _
  have hLp1 : Lp ≤ max 0 (hi * X0' / (g * P) - lo * X0' / (g * P)) := by
    refine max_le_max le_rfl ?_
    exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  have hφ0 : (0 : ℝ) ≤ (Nat.totient m : ℝ) / m := by positivity
  have hE0 : (0 : ℝ) ≤ 2 * omega m / z + 2 * exp (-(ℓ0 : ℝ)) := by
    have : (0 : ℝ) < z := by linarith
    positivity
  have hC0 : (0 : ℝ) ≤ (Nat.totient m : ℝ) / m + (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ))) := by
    linarith
  have := mul_le_mul_of_nonneg_left hLp1 hC0
  nlinarith [h2, this, hLp0]

end AP4a

/-! ### Algebraic helpers for the tuple sums of the principal term -/

namespace AP4a

/-- `ω/z + e^{−ℓ₀} ≤ (3/2) e^{−35(ln ln N)²}` for `ω ≤ 2 ln N`. -/
theorem coef_le {P : Params} (hL : LargeN P.N) {w : ℝ} (hw : w ≤ 2 * log (P.N : ℝ)) :
    w / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤
      (3 / 2) * exp (-35 * P.llN ^ 2) := by
  obtain ⟨-, -, -, hl_ge⟩ := z_facts hL
  have h1 := z_coef hL hw
  have h2 : exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ exp (-35 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith)
  linarith

/-- Sum of per-tuple estimates `|C_p − c L_p| ≤ E L_p + w`. -/
theorem abs_sum_sub_le {ι : Type*} (T : Finset ι) (Cf Lf : ι → ℝ) (c E w : ℝ)
    (h : ∀ p ∈ T, |Cf p - c * Lf p| ≤ E * Lf p + w) :
    |∑ p ∈ T, Cf p - c * ∑ p ∈ T, Lf p| ≤ E * ∑ p ∈ T, Lf p + (T.card : ℝ) * w := by
  have e : ∑ p ∈ T, Cf p - c * ∑ p ∈ T, Lf p = ∑ p ∈ T, (Cf p - c * Lf p) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [e]
  calc |∑ p ∈ T, (Cf p - c * Lf p)| ≤ ∑ p ∈ T, |Cf p - c * Lf p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, (E * Lf p + w) := Finset.sum_le_sum h
    _ = E * ∑ p ∈ T, Lf p + (T.card : ℝ) * w := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

theorem mul_one_div_mul_cancel {a S : ℝ} (ha : a ≠ 0) : a * (1 / a * S) = S := by
  rw [← mul_assoc, mul_one_div_cancel ha, one_mul]

/-- Final algebra of the Brun step: `E₁ S₁ ≤ ¼ e^{−34(ln ln N)²} ν D`. -/
theorem brun_E1_bound {E1 e S1 F φ m R nbr lnN ν D e34 : ℝ} (hE1 : E1 ≤ 3 * e) (he : 0 ≤ e)
    (hS1 : S1 = 2 * F * m * R * nbr) (hF : 0 ≤ F) (hm : m ≤ 3 * lnN * φ) (hm0 : 0 ≤ m)
    (hφ : 0 ≤ φ) (hR : 0 ≤ R) (hn0 : 0 ≤ nbr) (hn : nbr ≤ 2 * ν) (hν : 0 ≤ ν) (hlnN : 0 ≤ lnN)
    (hD : D = (2 * R + 1) * F * φ) (h96 : 72 * lnN * e ≤ e34) (hE10 : 0 ≤ E1) :
    E1 * S1 ≤ (1 / 4) * e34 * ν * D := by
  have h1 : 2 * F * m ≤ 2 * F * (3 * lnN * φ) := mul_le_mul_of_nonneg_left hm (by linarith)
  have h2 : 2 * F * m * R ≤ 2 * F * (3 * lnN * φ) * R := mul_le_mul_of_nonneg_right h1 hR
  have hpos : 0 ≤ 2 * F * (3 * lnN * φ) * R :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hlnN) hφ)) hR
  have h3 : 2 * F * m * R * nbr ≤ 2 * F * (3 * lnN * φ) * R * (2 * ν) :=
    mul_le_mul h2 hn hn0 hpos
  have h4 : E1 * S1 ≤ (3 * e) * (2 * F * (3 * lnN * φ) * R * (2 * ν)) := by
    rw [hS1]
    exact mul_le_mul hE1 h3 (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hF) hm0) hR) hn0)
      (by linarith)
  have hD2 : 2 * (F * φ * R) ≤ D := by
    rw [hD]; nlinarith [mul_nonneg hF hφ]
  have hc0 : 0 ≤ 18 * e * lnN * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) he) hlnN) hν
  have h5 : 18 * e * lnN * ν * (2 * (F * φ * R)) ≤ 18 * e * lnN * ν * D :=
    mul_le_mul_of_nonneg_left hD2 hc0
  have h6 : (3 * e) * (2 * F * (3 * lnN * φ) * R * (2 * ν)) =
      18 * e * lnN * ν * (2 * (F * φ * R)) := by ring
  have hνD : 0 ≤ ν * D := by
    have : 0 ≤ D := by rw [hD]; exact mul_nonneg (mul_nonneg (by linarith) hF) hφ
    exact mul_nonneg hν this
  have h7 : 18 * e * lnN * ν * D ≤ (1 / 4) * e34 * ν * D := by
    have := mul_le_mul_of_nonneg_right h96 hνD
    nlinarith [this]
  linarith

end AP4a

namespace AP4a

/-- Final algebra of the edge step. -/
theorem edge_E_bound {φ m E1 η g Sinv F ν R u lnN D e29 : ℝ}
    (hm0 : 0 < m) (hg0 : 0 < g) (hS : Sinv ≤ 10 * u * F * ν) (hS0 : 0 ≤ Sinv) (hu : u ≤ lnN)
    (hu0 : 0 ≤ u) (hE10 : 0 ≤ E1) (h3E : 3 * lnN * E1 ≤ 1) (hmφ : m ≤ 3 * lnN * φ)
    (hφ : 0 ≤ φ) (hη : 0 ≤ η) (hF : 0 ≤ F) (hν : 0 ≤ ν) (hR : 0 ≤ R) (hlnN : 0 ≤ lnN)
    (hD : D = (2 * R + 1) * F * φ) (he : 1000 * lnN * η ≤ e29) :
    (φ / m + E1) * (8 * η * (2 * (g * m) * R) / g) * Sinv ≤ (1 / 4) * e29 * ν * D := by
  have e1 : (φ / m + E1) * (8 * η * (2 * (g * m) * R) / g) = 16 * η * R * (φ + E1 * m) := by
    have hm' : m ≠ 0 := hm0.ne'
    have hg' : g ≠ 0 := hg0.ne'
    first | (field_simp; ring) | field_simp
  rw [e1]
  have h1 : E1 * m ≤ E1 * (3 * lnN * φ) := mul_le_mul_of_nonneg_left hmφ hE10
  have h2 : E1 * (3 * lnN * φ) ≤ φ := by
    calc E1 * (3 * lnN * φ) = (3 * lnN * E1) * φ := by ring
      _ ≤ 1 * φ := mul_le_mul_of_nonneg_right h3E hφ
      _ = φ := one_mul _
  have h3 : φ + E1 * m ≤ 2 * φ := by linarith
  have hc0 : 0 ≤ 16 * η * R := mul_nonneg (mul_nonneg (by norm_num) hη) hR
  have h4 : 16 * η * R * (φ + E1 * m) ≤ 16 * η * R * (2 * φ) :=
    mul_le_mul_of_nonneg_left h3 hc0
  have h5 : 16 * η * R * (φ + E1 * m) * Sinv ≤ 16 * η * R * (2 * φ) * (10 * u * F * ν) :=
    mul_le_mul h4 hS hS0 (mul_nonneg hc0 (by linarith))
  have h6 : 16 * η * R * (2 * φ) * (10 * u * F * ν) ≤ 16 * η * R * (2 * φ) * (10 * lnN * F * ν) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 (by linarith))
    have := mul_le_mul_of_nonneg_right hu (mul_nonneg hF hν)
    nlinarith [this]
  have hT0 : 0 ≤ η * lnN * R * φ * F * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη hlnN) hR) hφ) hF) hν
  have hνD : 0 ≤ ν * D := by
    have : 0 ≤ D := by rw [hD]; exact mul_nonneg (mul_nonneg (by linarith) hF) hφ
    exact mul_nonneg hν this
  have h7 := mul_le_mul_of_nonneg_right he hνD
  have h8 : 1000 * lnN * η * (ν * D) = 2000 * (η * lnN * R * φ * F * ν) +
      1000 * (η * lnN * φ * F * ν) := by rw [hD]; ring
  have h9 : 0 ≤ η * lnN * φ * F * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη hlnN) hφ) hF) hν
  have h10 : 16 * η * R * (2 * φ) * (10 * lnN * F * ν) = 320 * (η * lnN * R * φ * F * ν) := by ring
  nlinarith [h5, h6, h7, h8, h9, h10, hT0]

end AP4a

/-- **L3.5(4a) step (tuple-count error terms)**: the per-tuple additive errors of Lemma 3.3 (at most
`12 z^{2ℓ₀} y₁^{3/5}` each, e.g. `6 z^{2ℓ₀} √r ln r` with `r ≤ y₁^{3/5}`) summed over all tuples
in `P(y₁)^{4u₀−1}` and divided by `D` are `≤ ½ e^{−34(ln ln N)²} ν(z₀)` (this is the second part of
`heavy_sum`, stated generally). -/
theorem lemma_3_5_4a_step_card_err (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ A2 : ℝ,
      A2 ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) →
        A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
          (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_sandwich hC.pnt)).and
    (EvParams.of_eventually
      (Φ := fun P => LargeN P.N ∧ P.llN ^ 4 ≤ (1 / 30000) * Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_ll4_le (δ := 1 / 30000) (by norm_num)]
        with N hL h4 P hPN _
      subst hPN; exact ⟨hL, h4⟩))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hL, hll4⟩ y₁ u₀ z₀ R mAP hA A2 hA2gen
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hω := hA.1.2.1
  have hgy := hA.1.2.2.1
  have hu1 := hA.one_le_u₀
  have hD := D_pos u₀ z₀ R mAP hm
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have : sqrt (u₀ : ℝ) ≤ u₀ := Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith only [h4u, hUpsΛ]
  have hκ := Params.κ0_bounds
  have hzc0 : 0 ≤ zc P := by unfold zc; positivity

  -- `D`, `H`, `g`, `m'`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- `m' ≤ 3 ln N · φ(m')`
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith) hφpos.le
    linarith
  -- `Z^n ≤ 10 √u₀ (4u₀)! ν`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  -- second part: `A2 |P|^n ≤ ½ e ν D`
  have hpart2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    -- cardinality of `P(y₁)`
    have hPc : ((dyadicPrimes y₁).card : ℝ) ≤ y₁ * ZP y₁ := by
      have hq : ∀ q ∈ dyadicPrimes y₁, (1 : ℝ) ≤ y₁ * (1 / (q : ℝ)) := by
        intro q hq
        obtain ⟨hqp, -, hqy⟩ := Weight.mem_primes.1 hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
        have : (q : ℝ) ≤ y₁ := by exact_mod_cast hqy
        rw [mul_one_div, le_div_iff₀ hq0]; linarith
      calc ((dyadicPrimes y₁).card : ℝ) = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) := by simp
        _ ≤ ∑ q ∈ dyadicPrimes y₁, (y₁ : ℝ) * (1 / (q : ℝ)) := Finset.sum_le_sum hq
        _ = y₁ * ZP y₁ := by rw [← Finset.mul_sum]; rfl
    have hPcn : ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
          nu z₀ y₁ u₀) := by
      calc _ ≤ ((y₁ : ℝ) * ZP y₁) ^ (4 * u₀ - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _
        _ = (y₁ : ℝ) ^ (4 * u₀ - 1) * ZP y₁ ^ (4 * u₀ - 1) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hZn (pow_nonneg hy0.le _)
    have hy35 : (y₁ : ℝ) ^ ((3 : ℝ) / 5) = exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) :=
      Real.rpow_def_of_pos hy0 _
    have hcastn : ((4 * u₀ - 1 : ℕ) : ℝ) = 4 * (u₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * u₀)]; norm_num
    have hyn : (y₁ : ℝ) ^ (4 * u₀ - 1) = exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
      rw [← hcastn, exp_nat_mul, exp_log hy0]
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 -
        Lambda13 (P.N : ℝ) / 5 := ⟨_, rfl⟩
    have hHW : (1 / 2) * exp W ≤ H mAP R := by
      have e1 : exp W = exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2) *
          exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add, hW]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_right hz1 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h2 := mul_le_mul_of_nonneg_right hX2 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h3 : X0 z₀ R mAP * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R := hlo
      rw [e1]
      linarith only [h1, h2, h3]
    have hgb : (g z₀ mAP : ℝ) ≤ exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) := by
      have h := hgy
      rw [Real.rpow_def_of_pos hy0] at h
      exact h
    have hDlow : H mAP R * ((4 * u₀).factorial : ℝ) ≤
        3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * D u₀ z₀ R mAP := by
      rw [hDd, hHg]
      have hk : 0 ≤ (g z₀ mAP : ℝ) * (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) :=
        mul_nonneg (mul_nonneg hgR.le (by positivity)) hFpos.le
      linarith only [mul_le_mul_of_nonneg_left hmφ hk,
        mul_nonneg (mul_nonneg hgR.le hFpos.le) hm'R.le]
    have hzc : zc P ≤ exp (Lambda13 (P.N : ℝ) / 10) :=
      (zc_le hL hll4).trans (exp_le_exp.2 (by linarith))
    have hnum2 := heavy_num2 (Lm := Lambda13 (P.N : ℝ)) (ly := log (y₁ : ℝ)) (zc := zc P)
      (s := sqrt (u₀ : ℝ)) (L := log (P.N : ℝ)) (ll2 := P.llN ^ 2) (uk := 4 * (u₀ : ℝ) * κ0)
      hl hly hzc hzc0 hs0.le hsu hlogNle (by linarith)
      (by linarith only [mul_le_mul_of_nonneg_left hκ.2.le (by linarith only [hu10] : (0 : ℝ) ≤ u₀), hu0Λ])
    have hMnn : 0 ≤ 720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hzc0) hs0.le)
        (mul_nonneg (exp_pos _).le (exp_pos _).le)
    have hA : 720 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
        exp (-34 * P.llN ^ 2) * H mAP R := by
      have e2 : exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
          Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W) =
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
            exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, hW]; congr 1; ring
      have hid : 2 * (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) *
          (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))))) =
          (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) := by
        calc _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
                exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) := by ring
          _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
                Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W)) := by rw [e2]
          _ = _ := by ring
      have hbound2 : (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) ≤
          1 * (exp (-34 * P.llN ^ 2) * exp W) :=
        mul_le_mul_of_nonneg_right hnum2 (by positivity)
      have hgY : (g z₀ mAP : ℝ) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
          (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) ≤
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_right hgb hMnn
      have hWH := mul_le_mul_of_nonneg_left hHW he0.le
      linarith only [hid, hbound2, hgY, hWH]
    have hA2' : A2 ≤ 12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) := by
      rw [← hy35]; exact hA2gen
    have h2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5))) *
          (exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) *
            (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀)) := by
      refine mul_le_mul hA2' ?_ (pow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (mul_nonneg (by norm_num) hzc0) (exp_pos _).le)
      rw [← hyn]; exact hPcn
    have hc0 : 0 < 3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) := mul_pos (mul_pos (by norm_num) hgR) hL0
    refine le_of_mul_le_mul_left ?_ hc0
    have hnf : 0 ≤ nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := mul_nonneg hν0 hFpos.le
    have h3 := mul_le_mul_of_nonneg_right
      (show 360 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
          (1 / 2) * (exp (-34 * P.llN ^ 2) * H mAP R) by linarith [hA]) hnf
    have h4 := mul_le_mul_of_nonneg_left hDlow
      (show 0 ≤ (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀) from
        mul_nonneg (by norm_num) (mul_nonneg he0.le hν0))
    have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
    linarith [h3, h4, h5]
  exact hpart2

/-- **L3.5(4a) step (principal term, Brun part)** (`paper.txt:1714–1735`): for the indicator
`1_{[1,1+δ₁]}` (so `M_prin = ∑_{X₀ ≤ g n′ ≤ X₀+H} w′(n′)`), Lemma 3.3(1) on each `J_P`, the
`φ(m′)` cancellation `(g m′)^{-1} = 2R/H`, `φ(m′) ≤ 3 ln N`, `y₁ H ≤ y₁^{-0.68} …` and the
count of `P` with `J_P ≠ ∅` give
`|M_prin/D − (2R/(2R+1)) ν̄_{m′}(X₀, H)| ≤ e^{−34(ln ln N)²} ν(z₀)`
(`ν̄_{m′}` = `nubarRed`, the sum over `P_{m′}(y₁)^{4u₀−1}`). -/
theorem lemma_3_5_4a_step_prin_brun (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      |Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) / D u₀ z₀ R mAP -
          (2 * (R : ℝ) / (2 * R + 1)) *
            nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP)| ≤
        exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_continuity hC.pnt)).and
    ((lemma_3_5_4a_step_card_err hC).and
      (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
        filter_upwards [eventually_LargeN] with N hL P hPN _
        subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hcont⟩, hcerr, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h28 : exp (-28 * P.llN ^ 2) ≤ 1 := by
    rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
  have hnb : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤ 2 * nu z₀ y₁ u₀ := by
    have h1 := (abs_le.1 hc).2
    nlinarith [mul_le_mul_of_nonneg_right h28 hν0]
  have hnbr_le := nubarRed_le_nubar (X0 z₀ R mAP) (H mAP R) hHpos.le y₁ u₀ (m' z₀ mAP)
  have hnbr0 : 0 ≤ nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have := hHpos.le
    unfold nubarRed
    positivity
  have hnbr2 : nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤ 2 * nu z₀ y₁ u₀ :=
    hnbr_le.trans hnb
  -- basic positivity
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
    unfold δ1; exact div_mul_cancel₀ _ hX.ne'
  have hb' : (1 + δ1 z₀ R mAP) * X0 z₀ R mAP = X0 z₀ R mAP + H mAP R := by
    rw [add_mul, one_mul, hδX]
  have hLn : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith [hA.1.2.1, hL.logN]) hφpos.le
    linarith
  -- the numerical constants `z`, `ℓ₀`
  obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
  have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    exact h2.trans hA.1.2.1
  have hcoef := coef_le hL hωm
  have hz0' : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hE1def : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) =
      2 * ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) := mul_div_assoc _ _ _
  have hE1 : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ 3 * exp (-35 * P.llN ^ 2) := by
    linarith
  have hE10 : 0 ≤ 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by positivity
  have hzc := zc_ge hL
  have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
  have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
    have hb5 := (lnN_le_exp hL).1
    have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
      exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
    linarith
  have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
  -- the tuples
  have hpr : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ i, (p i).Prime := fun p hp i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), 0 < ∏ i, p i := fun p hp =>
    Finset.prod_pos fun i _ => (hpr p hp i).pos
  have hsupp2 : ∀ u : ℝ, 0 < u →
      (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u ≠ 0 → u ≤ 2 := by
    intro u hu hne
    by_contra hlt
    push Not at hlt
    apply hne
    rw [Set.indicator_of_notMem]
    intro hmem
    linarith [hmem.2]
  have hMind := Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz
    ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) hsupp2
  obtain ⟨Lf, hLf⟩ : ∃ Lf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Lf p =
      max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) /
        ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Cf p =
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (1 * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hMind' : Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p := by
    rw [hMind]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hCf]
    exact sum_indicator_Icc hX hg (hPpos p hp) 1 (1 + δ1 z₀ R mAP)
  have hpt : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      |Cf p - (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * Lf p| ≤
        (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
          2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) * Lf p +
          (2 * zc P + (omega (m' z₀ mAP) : ℝ)) := by
    intro p hp
    have hPp := hPpos p hp
    have hPR : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hPp
    have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ) := mul_pos hgR hPR
    have hℓ : 0 ≤ 1 * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) :=
      div_nonneg (by linarith) hq.le
    have hK := Kwin_count (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) hg hm'pos
      (h := (1 + δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
      hℓ hz16 hℓ0
    have hwl := win_len (y₁ := y₁) hg hPp (1 * X0 z₀ R mAP) ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP)
    have e : max 0 (min ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (1 * X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) =
        max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) := by
      rw [one_mul, hb']
    rw [hwl, e, ← hLf p] at hK
    rw [hCf p]
    rw [hzcd] at hK
    linarith
  have hsum := abs_sum_sub_le (redTuples y₁ u₀ (m' z₀ mAP)) Cf Lf
    ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP)
    (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (2 * zc P + (omega (m' z₀ mAP) : ℝ)) hpt
  rw [← hMind'] at hsum
  -- `g · ∑ L = F H ν̄_red`
  have hS1g : (g z₀ mAP : ℝ) * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p =
      ((4 * u₀).factorial : ℝ) * H mAP R *
        nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have hFH : ((4 * u₀).factorial : ℝ) * H mAP R ≠ 0 := (mul_pos hFpos hHpos).ne'
    have e1 : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (g z₀ mAP : ℝ) * Lf p =
        max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) / ((∏ i, p i : ℕ) : ℝ) := by
      intro p hp
      rw [hLf p, ← mul_div_assoc, mul_div_mul_left _ _ hgR.ne']
    rw [Finset.mul_sum, Finset.sum_congr rfl e1]
    unfold nubarRed
    exact (mul_one_div_mul_cancel hFH).symm
  have hS1 : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p =
      2 * ((4 * u₀).factorial : ℝ) * m' z₀ mAP * R *
        nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    refine mul_left_cancel₀ hgR.ne' ?_
    rw [hS1g, hHg]; ring
  have hLf0 : ∀ p, 0 ≤ Lf p := fun p => by
    rw [hLf p]
    exact div_nonneg (le_max_left _ _) (mul_nonneg hgR.le (Nat.cast_nonneg _))
  -- the identity for the main term
  have hcD : (2 * (R : ℝ) / (2 * R + 1)) *
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) * D u₀ z₀ R mAP =
      (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p := by
    rw [hDd, hS1]
    have h2R : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    have hm'0 : (m' z₀ mAP : ℝ) ≠ 0 := hm'R.ne'
    first | (field_simp; ring) | field_simp
  -- the tuple-count error term
  have hcard : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) ≤
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSD
    have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
        ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [Fintype.card_piFinset]; simp
    rw [hcardT]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _
  have hy1 : (1 : ℝ) ≤ y₁ := by
    have hy2 := two_g_lt hP hL hA
    have : 1 ≤ y₁ := by omega
    exact_mod_cast this
  have hA2 : 2 * zc P + (omega (m' z₀ mAP) : ℝ) ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hy1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h1 hzc0, hωzc, hzc0]
  have hce := hcerr y₁ u₀ z₀ R mAP hA _ hA2
  have hN : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) * (2 * zc P + (omega (m' z₀ mAP) : ℝ)) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have h0 : 0 ≤ 2 * zc P + (omega (m' z₀ mAP) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (omega (m' z₀ mAP)); linarith
    calc _ ≤ ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * (2 * zc P + (omega (m' z₀ mAP) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard h0
      _ = (2 * zc P + (omega (m' z₀ mAP) : ℝ)) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) :=
          mul_comm _ _
      _ ≤ _ := hce
  -- the `E₁` term
  have h1000 := (lnN_le_exp hL).2
  have h96 : 72 * log (P.N : ℝ) * exp (-35 * P.llN ^ 2) ≤ exp (-34 * P.llN ^ 2) := by
    have e : exp (P.llN ^ 2) * exp (-35 * P.llN ^ 2) = exp (-34 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h1000 (exp_pos (-35 * P.llN ^ 2)).le
    linarith only [this, e, mul_pos hLn (exp_pos (-35 * P.llN ^ 2))]
  have hE1S := brun_E1_bound (E1 := 2 * (omega (m' z₀ mAP) : ℝ) /
      ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + 2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (e := exp (-35 * P.llN ^ 2)) (S1 := ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p)
    (F := ((4 * u₀).factorial : ℝ)) (φ := (Nat.totient (m' z₀ mAP) : ℝ)) (m := (m' z₀ mAP : ℝ))
    (R := (R : ℝ)) (nbr := nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP))
    (lnN := log (P.N : ℝ)) (ν := nu z₀ y₁ u₀) (D := D u₀ z₀ R mAP)
    (e34 := exp (-34 * P.llN ^ 2)) hE1 (exp_pos _).le hS1 hFpos.le hmφ hm'R.le hφpos.le hRr hnbr0
    hnbr2 hν0 hLn.le hDd h96 hE10
  -- conclusion
  have hid : (2 * (R : ℝ) / (2 * R + 1)) *
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) =
        ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p) /
          D u₀ z₀ R mAP := by
    rw [← hcD]; exact (mul_div_cancel_right₀ _ hD0.ne').symm
  rw [hid, ← sub_div, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have hνD : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  linarith [hsum, hE1S, hN, hνD]


/-- **L3.5(4a) step (principal term, restored tuples)** (`paper.txt:1738–1741`): restoring the
tuples with some `pᵢ ∣ m′` adds at most `(4u₀−1) 2^{ω(m′)} y₁^{-1} Z_P^{4u₀−2}/(4u₀)! ≪
y₁^{-1/2} ν(z₀)` (part (3)). -/
theorem lemma_3_5_4a_step_prin_restore_gap (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ -
          nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
        (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  obtain ⟨y₀, hy₀⟩ := ZP_lower hC.pnt
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_sandwich hC.pnt)).and
    ((admissible_y_ge y₀).and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hyge, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hz0 : (0 : ℝ) < z₀ := by unfold X0 at hX; linarith
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hy : y₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hZlow := hy₀ y₁ hy
  have hu1 : 1 ≤ u₀ := hA.one_le_u₀
  have hω := hA.1.2.1
  have hkey := gap_key hP hL hA.1.1
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hl := hL.lam
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : 0 < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hL.logN
  have hL0 : 0 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  -- the cancellation structure
  have hsub : redTuples y₁ u₀ (m' z₀ mAP) ⊆ primeTuples y₁ u₀ := by
    intro p hp
    unfold redTuples at hp
    unfold primeTuples
    rw [Fintype.mem_piFinset] at hp ⊢
    intro i
    exact (Finset.mem_filter.1 (hp i)).1
  have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
  obtain ⟨T, hT⟩ : ∃ T : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, T p =
      max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
        max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) / ((∏ i, p i : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hnub : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ =
      1 / (((4 * u₀).factorial : ℝ) * H mAP R) * ∑ p ∈ primeTuples y₁ u₀, T p := by
    unfold nubar; simp only [hT]
  have hnubR : nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) =
      1 / (((4 * u₀).factorial : ℝ) * H mAP R) * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p := by
    unfold nubarRed; simp only [hT]
  have hTle : ∀ p : Fin (4 * u₀ - 1) → ℕ,
      T p ≤ H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) := by
    intro p
    rw [hT]
    have hN : max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
        max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) ≤ H mAP R := by
      refine max_le hHpos.le ?_
      linarith [min_le_left (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)),
        le_max_left (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)]
    calc _ = max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
          max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) * (1 / ((∏ i, p i : ℕ) : ℝ)) := by ring
      _ ≤ H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
  have hsd := Finset.sum_sdiff hsub (f := T)
  have hsd' := Finset.sum_sdiff hsub (f := fun p => H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)))
  have hle : ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP), T p ≤
      ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP),
        H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) := Finset.sum_le_sum fun p _ => hTle p
  have hZP : ∑ p ∈ primeTuples y₁ u₀, H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
      H mAP R * ZP y₁ ^ (4 * u₀ - 1) := by
    rw [← Finset.mul_sum]; unfold primeTuples ZP; rw [sum_pi_inv]
  have hZR : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
      H mAP R * (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) := by
    rw [← Finset.mul_sum]; unfold redTuples; rw [sum_pi_inv]
  -- `Z`, `Zr`, `c`
  have hZc := Finset.sum_sdiff hSD (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
  have hZdef : ZP y₁ = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) / (q : ℝ) := rfl
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℝ, Zr = ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
      (1 : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]; exact Finset.sum_nonneg fun q _ => by positivity
  have hZr0 : 0 ≤ Zr := by
    rw [hZr]; exact Finset.sum_nonneg fun q _ => by positivity
  have hZrc : ZP y₁ = c + Zr := by rw [hZdef, hc, hZr]; exact hZc.symm
  have hcb : c ≤ 4 * log (P.N : ℝ) / y₁ := by
    have hq : ∀ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        (1 : ℝ) / (q : ℝ) ≤ 2 / y₁ := by
      intro q hq
      obtain ⟨hqD, -⟩ := Finset.mem_sdiff.1 hq
      obtain ⟨hqp, hq2, -⟩ := Weight.mem_primes.1 hqD
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      rw [div_le_div_iff₀ hq0 hy0]
      have : (y₁ : ℝ) < 2 * q := by exact_mod_cast hq2
      linarith
    have hcard := card_bad_le y₁ z₀ mAP hm
    calc c ≤ ∑ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP), (2 : ℝ) / y₁ := by
          rw [hc]; exact Finset.sum_le_sum hq
      _ = ((dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP)).card : ℝ) * (2 / y₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * log (P.N : ℝ)) * (2 / y₁) :=
          mul_le_mul_of_nonneg_right (hcard.trans hω) (by positivity)
      _ = 4 * log (P.N : ℝ) / y₁ := by ring
  -- the difference
  have hnk : (4 * u₀ - 1 : ℕ) = (4 * u₀ - 2) + 1 := by omega
  have hnk1 : (4 * u₀ - 1 - 1 : ℕ) = 4 * u₀ - 2 := by omega
  have hpw := pow_sub_pow_le (a := Zr) (b := ZP y₁) (4 * u₀ - 1) hZr0 (by linarith)
  rw [hnk1] at hpw
  have hd : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ -
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
      (1 / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * c) := by
    rw [hnub, hnubR, ← mul_sub]
    have h1 : ∑ p ∈ primeTuples y₁ u₀, T p - ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p =
        ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP), T p := by linarith
    have h2 : ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP),
          H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
        H mAP R * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1)) := by
      rw [← hZr] at hZR
      rw [mul_sub]
      linarith
    have hpref : 0 ≤ 1 / (((4 * u₀).factorial : ℝ) * H mAP R) :=
      div_nonneg zero_le_one (mul_pos hFpos hHpos).le
    have hHne : H mAP R ≠ 0 := hHpos.ne'
    have hF0' : ((4 * u₀).factorial : ℝ) ≠ 0 := hFpos.ne'
    have h3 : 1 / (((4 * u₀).factorial : ℝ) * H mAP R) * H mAP R =
        1 / ((4 * u₀).factorial : ℝ) := by
      field_simp
    calc 1 / (((4 * u₀).factorial : ℝ) * H mAP R) *
          (∑ p ∈ primeTuples y₁ u₀, T p - ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p)
        ≤ 1 / (((4 * u₀).factorial : ℝ) * H mAP R) *
          (H mAP R * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hpref
          rw [h1, ← h2]; exact hle
      _ = (1 / ((4 * u₀).factorial : ℝ)) * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1)) := by
          rw [← h3]; ring
      _ ≤ (1 / ((4 * u₀).factorial : ℝ)) *
          (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ZP y₁ - Zr = c := by linarith
          rw [this] at hpw
          exact hpw
  -- final numerics
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have hE1 : exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2) = 1 := by
    rw [← exp_add, show -34 * P.llN ^ 2 + 34 * P.llN ^ 2 = 0 by ring, exp_zero]
  have hk0 : (0 : ℝ) ≤ ((4 * u₀ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk4 : ((4 * u₀ - 1 : ℕ) : ℝ) ≤ 4 * (u₀ : ℝ) := by
    have : (4 * u₀ - 1 : ℕ) ≤ 4 * u₀ := Nat.sub_le _ _
    exact_mod_cast this
  have hkeyR : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) ≤
      exp (-34 * P.llN ^ 2) * y₁ := by
    have h2 : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) ≤
        240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) := by
      have : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) ≤ 240 * (4 * (u₀ : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this hs0.le) hL0.le) hly0.le
    have h3 : exp (-34 * P.llN ^ 2) * (240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) *
        log (y₁ : ℝ) * exp (34 * P.llN ^ 2)) =
        240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) := by
      calc _ = (240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ)) *
            (exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2)) := by ring
        _ = _ := by rw [hE1, mul_one]
    have h4 := mul_le_mul_of_nonneg_left hkey he0.le
    linarith
  have hkZ : ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) ≤
      exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀) := by
    have h60 : (0 : ℝ) < 60 * sqrt u₀ * log (y₁ : ℝ) := mul_pos (mul_pos (by norm_num) hs0) hly0
    have h20 : (0 : ℝ) < 20 * sqrt u₀ := mul_pos (by norm_num) hs0
    have h3ly : (0 : ℝ) < 3 * log (y₁ : ℝ) := by linarith
    have h1 : ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) ≤
        exp (-34 * P.llN ^ 2) / (60 * sqrt u₀ * log y₁) := by
      rw [show ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) =
          4 * ((4 * u₀ - 1 : ℕ) : ℝ) * log (P.N : ℝ) / y₁ by ring,
        div_le_div_iff₀ hy0 h60]
      linarith only [hkeyR]
    have h2 : exp (-34 * P.llN ^ 2) / (60 * sqrt u₀ * log y₁) ≤
        exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀) := by
      have hz : 1 / (3 * log (y₁ : ℝ)) ≤ ZP y₁ := hZlow
      rw [div_le_div_iff₀ h60 h20]
      rw [div_le_iff₀ h3ly] at hz
      linarith only [mul_le_mul_of_nonneg_left hz (mul_pos he0 hs0).le]
    exact h1.trans h2
  have hF0 : ((4 * u₀).factorial : ℝ) ≠ 0 := hFpos.ne'
  have hs00 : sqrt (u₀ : ℝ) ≠ 0 := hs0.ne'
  have hW0 : 0 ≤ ZP y₁ ^ (4 * u₀ - 2) := pow_nonneg hZ0 _
  have hν' : 1 / (10 * sqrt (u₀ : ℝ)) * (ZP y₁ ^ (4 * u₀ - 2) * ZP y₁) /
      ((4 * u₀).factorial : ℝ) ≤ nu z₀ y₁ u₀ := by
    have e : ZP y₁ ^ (4 * u₀ - 1) = ZP y₁ ^ (4 * u₀ - 2) * ZP y₁ := by
      rw [hnk, pow_succ]
    rw [e] at hν
    exact hν
  have hcfin : 0 ≤ ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ) := div_nonneg hW0 hFpos.le
  calc _ ≤ _ := hd
    _ ≤ (1 / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * (4 * log (P.N : ℝ) / y₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb (mul_nonneg hk0 hW0))
          (by positivity)
    _ = (ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁)) := by ring
    _ ≤ (ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ)) *
        (exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀)) :=
        mul_le_mul_of_nonneg_left hkZ hcfin
    _ = (1 / 2) * exp (-34 * P.llN ^ 2) *
        (1 / (10 * sqrt (u₀ : ℝ)) * (ZP y₁ ^ (4 * u₀ - 2) * ZP y₁) /
          ((4 * u₀).factorial : ℝ)) := by
        first | (field_simp; ring) | field_simp
    _ ≤ (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ :=
        mul_le_mul_of_nonneg_left hν' (by positivity)

/-- **L3.5(4a) step (principal term, the factor `2R/(2R+1)`)** (`paper.txt:1700–1702`):
`(2R+1)^{-1} ≤ y₁^{-20}` (as `R ≥ y₁^{20}`) and `ν̄ ≤ 2ν` (part (3)). -/
theorem lemma_3_5_4a_step_prin_restore_factor (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤
        (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_continuity hC.pnt)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hcont⟩, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h28 : exp (-28 * P.llN ^ 2) ≤ 1 := by
    rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
  -- `ν̄ ≤ 2ν`
  have hnb : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤ 2 * nu z₀ y₁ u₀ := by
    have h1 := (abs_le.1 hc).2
    nlinarith [mul_le_mul_of_nonneg_right h28 hν0]
  -- `1/(2R+1) ≤ ¼ e^{−34 (ln ln N)²}`
  have hR := AP4a.R_large hP hL hA hm hX
  have h2R : (0 : ℝ) < 2 * R + 1 := by positivity
  have hinv : 1 / (2 * (R : ℝ) + 1) ≤ (1 / 4) * exp (-34 * P.llN ^ 2) := by
    rw [div_le_iff₀ h2R]
    have e : exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2) = 1 := by
      rw [← exp_add, show -34 * P.llN ^ 2 + 34 * P.llN ^ 2 = 0 by ring, exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left hR (exp_pos (-34 * P.llN ^ 2)).le]
  calc 1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀
      ≤ 1 / (2 * (R : ℝ) + 1) * (2 * nu z₀ y₁ u₀) :=
        mul_le_mul_of_nonneg_left hnb (by positivity)
    _ ≤ (1 / 4) * exp (-34 * P.llN ^ 2) * (2 * nu z₀ y₁ u₀) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by ring

/-- **L3.5(4a) step (principal term, restoring tuples)** (`paper.txt:1736–1741`): `2R/(2R+1) =
1 − O(y₁^{-20})` and the restored tuples. Proved from `_gap` and `_factor`. -/
theorem lemma_3_5_4a_step_prin_restore (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      |(2 * (R : ℝ) / (2 * R + 1)) * nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) -
          nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀| ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_4a_step_prin_restore_gap hC)).and
    (lemma_3_5_4a_step_prin_restore_factor hC)).mono fun P _ h y₁ u₀ z₀ R mAP hA => ?_
  obtain ⟨⟨hpar, hgap⟩, hfac⟩ := h
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hA.2.2.2.1
  have hle := nubarRed_le_nubar (X0 z₀ R mAP) (H mAP R) hHpos.le y₁ u₀ (m' z₀ mAP)
  have hr0 : 0 ≤ nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have := hHpos.le
    unfold nubarRed
    positivity
  have hg := hgap y₁ u₀ z₀ R mAP hA
  have hf := hfac y₁ u₀ z₀ R mAP hA
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hE : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := mul_nonneg (exp_pos _).le hν0
  have h2R : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
  have hc : 2 * (R : ℝ) / (2 * R + 1) = 1 - 1 / (2 * R + 1) := by
    field_simp; ring
  have ha : 0 ≤ 1 / (2 * (R : ℝ) + 1) := by positivity
  have har : 1 / (2 * (R : ℝ) + 1) * nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
      1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ :=
    mul_le_mul_of_nonneg_left hle ha
  have har0 := mul_nonneg ha hr0
  rw [hc, abs_le]
  constructor <;> nlinarith [har, har0, hg, hf, hle, hE]

/-- **L3.5(4a) step (principal term, edges)** (`paper.txt:1744–1752`): Lemma 3.1(1) bounds
`|M±_prin − M_prin|` by the sum of `w′(n′)` over two intervals `g n′ ∈ [X₀ e^{−η₁δ₁}, X₀ e^{η₁δ₁}]`,
`[(X₀+H)e^{−η₁δ₁}, (X₀+H)e^{η₁δ₁}]` of length `≤ 6η₁H`; Lemma 3.3(1) as above gives
`≤ (240 √u₀ η₁ + O(y₁^{-0.65})) ν(z₀) ≤ e^{−29(ln ln N)²} ν(z₀)` after division by `D`. -/
theorem lemma_3_5_4a_step_prin_edge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        |Mψ y₁ u₀ z₀ R mAP ψ / D u₀ z₀ R mAP -
            Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) / D u₀ z₀ R mAP| ≤
          exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_sandwich hC.pnt)).and
    ((lemma_3_5_4a_step_card_err hC).and
      (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
        filter_upwards [eventually_LargeN] with N hL P hPN _
        subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hcerr, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, ⟨hη0, hη⟩⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
    unfold δ1; exact div_mul_cancel₀ _ hX.ne'
  have hLn : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith [hA.1.2.1, hL.logN]) hφpos.le
    linarith
  obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
  have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    exact h2.trans hA.1.2.1
  have hcoef := coef_le hL hωm
  have hz0' : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hE1def : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) =
      2 * ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) := mul_div_assoc _ _ _
  have hE1 : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ 3 * exp (-35 * P.llN ^ 2) := by
    linarith
  have hE10 : 0 ≤ 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by positivity
  have hzc := zc_ge hL
  have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
  have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
    have hb5 := (lnN_le_exp hL).1
    have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
      exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
    linarith
  have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
  have hpr : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ i, (p i).Prime := fun p hp i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), 0 < ∏ i, p i := fun p hp =>
    Finset.prod_pos fun i _ => (hpr p hp i).pos
  -- the two edge windows
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = η1 P * δ1 z₀ R mAP := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact mul_pos (exp_pos _) hδ0
  have hxδ : x ≤ δ1 z₀ R mAP / 8 := by
    rw [hx]
    have := mul_le_mul_of_nonneg_right hη hδ0.le
    linarith
  have hdx : exp x - exp (-x) ≤ 3 * x := by
    have h1 : exp x ≤ 1 + 2 * x := exp_le_one_add_two_mul hx0.le (by linarith)
    have h2 : 1 - x ≤ exp (-x) := by have := add_one_le_exp (-x); linarith
    linarith
  have hdx0 : 0 ≤ exp x - exp (-x) := by
    have : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    linarith
  have hη1 : 0 < η1 P := exp_pos _
  -- pointwise comparison `|ψ − 1_{[1,1+δ₁]}| ≤ 1_A + 1_B`
  have hpw : ∀ u : ℝ, 0 < u →
      |ψ u - (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u| ≤
        (Set.Icc (exp (-x)) (exp x)).indicator (1 : ℝ → ℝ) u +
        (Set.Icc ((1 + δ1 z₀ R mAP) * exp (-x)) ((1 + δ1 z₀ R mAP) * exp x)).indicator
          (1 : ℝ → ℝ) u := by
    obtain ⟨-, -, hsw, -, -, -, hdf⟩ := hψ
    rw [← hx] at hdf
    intro u hu
    have h1 := hsw u hu
    have h2 := hdf u hu
    rcases hψψ with h | h
    · rw [h, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [h, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsupp2 : ∀ u : ℝ, 0 < u →
      (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u ≠ 0 → u ≤ 2 := by
    intro u hu hne
    by_contra hlt
    push Not at hlt
    apply hne
    rw [Set.indicator_of_notMem]
    intro hmem
    linarith [hmem.2]
  have hMdiff : Mψ y₁ u₀ z₀ R mAP ψ - Mψ y₁ u₀ z₀ R mAP
      ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        (ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) -
          (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ)
            ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP)) := by
    rw [Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz ψ (cutoff_supp hδ hψ hψψ),
      Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz _ hsupp2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
  -- per-tuple window counts
  obtain ⟨Cf, hCf⟩ : ∃ Cf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Cf p =
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        (exp x * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) +
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (((1 + δ1 z₀ R mAP) * exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        (((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) := ⟨_, fun _ => rfl⟩
  have hCfp : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        |ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) -
          (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ)
            ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP)| ≤ Cf p := by
    intro p hp
    have hPp := hPpos p hp
    rw [hCf p, ← sum_indicator_Icc hX hg hPp, ← sum_indicator_Icc hX hg hPp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkp : (0 : ℝ) < ((k * ∏ i, p i : ℕ) : ℝ) := by
      have hk0 : 0 < k := by
        have hk' := ((mem_redIntsCop_iff hg).1 hk).1
        have h0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g z₀ mAP) := by positivity
        have : (0 : ℝ) < k := lt_of_le_of_lt h0 hk'
        exact_mod_cast this
      exact_mod_cast Nat.mul_pos hk0 hPp
    exact hpw _ (div_pos (mul_pos hgR hkp) hX)
  -- the bound for `Cf p`
  have hwin : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      Cf p ≤ ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
          (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
            2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
          ((8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ))) +
        (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := by
    intro p hp
    have hPp := hPpos p hp
    have hPR : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hPp
    have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ) := mul_pos hgR hPR
    have hA' := win_cnt_le (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) (P := ∏ i, p i) hg
      hm'pos hX hPp (lo := exp (-x)) (hi := exp x) (exp_pos _).le hz16 hℓ0
    have hB' := win_cnt_le (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) (P := ∏ i, p i) hg
      hm'pos hX hPp (lo := (1 + δ1 z₀ R mAP) * exp (-x)) (hi := (1 + δ1 z₀ R mAP) * exp x)
      (mul_nonneg (by linarith) (exp_pos _).le) hz16 hℓ0
    rw [hzcd] at hA' hB'
    have hC0 : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
        (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
          2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) := by
      have : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP := by positivity
      linarith
    -- widths
    have hxe : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    have hd0 : (0 : ℝ) ≤ δ1 z₀ R mAP := hδ0.le
    have hwA : max 0 (exp x * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ))) =
        (exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
      rw [max_eq_right]
      · ring
      · rw [← sub_div, ← sub_mul]
        exact div_nonneg (mul_nonneg (sub_nonneg.2 hxe) hX.le) hq.le
    have hwB : max 0 (((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        ((1 + δ1 z₀ R mAP) * exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ))) =
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
      rw [max_eq_right]
      · ring
      · rw [← sub_div, ← sub_mul]
        refine div_nonneg (mul_nonneg ?_ hX.le) hq.le
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ1 z₀ R mAP) (sub_nonneg.2 hxe)
        linarith
    rw [hwA] at hA'
    rw [hwB] at hB'
    have hnum : (exp x - exp (-x)) * X0 z₀ R mAP +
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP ≤ 8 * η1 P * H mAP R := by
      have e1 : (exp x - exp (-x)) * X0 z₀ R mAP +
          (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP =
          (exp x - exp (-x)) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) := by ring
      have h1 : (exp x - exp (-x)) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) ≤
          (3 * x) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) :=
        mul_le_mul_of_nonneg_right hdx (mul_nonneg (by linarith) hX.le)
      have h2 : (3 * x) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) =
          3 * η1 P * (2 + δ1 z₀ R mAP) * H mAP R := by rw [hx, ← hδX]; ring
      have h3 : δ1 z₀ R mAP * (η1 P * H mAP R) ≤ (1 / 2) * (η1 P * H mAP R) :=
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hη1.le hHpos.le)
      have h4 : 0 ≤ η1 P * H mAP R := mul_nonneg hη1.le hHpos.le
      rw [e1]
      linarith only [h1, h2, h3, h4]
    have hsplit : (exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) +
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) ≤
        (8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ)) := by
      have e2 : (8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ)) =
          (8 * η1 P * H mAP R) / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
      rw [e2, ← add_div]
      exact div_le_div_of_nonneg_right hnum hq.le
    rw [hCf p]
    linarith only [hA', hB', mul_le_mul_of_nonneg_left hsplit hC0]
  -- the sum over tuples
  have hsumC : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p ≤
      ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
          (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
            2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
        ((8 * η1 P * H mAP R / g z₀ mAP) *
          ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ))) +
        ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) *
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := by
    calc ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p
        ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
          (((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
            (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
              2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
            ((8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ))) +
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ))) := Finset.sum_le_sum hwin
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
  -- `∑ 1/P ≤ Z_P^{4u₀−1}`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    obtain ⟨hBy, -, hu, -, -, -⟩ := hA.1.1
    have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by
      have : (0 : ℝ) < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
      linarith
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hSinv : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) ≤
      10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀ := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hZr : ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) ≤ ZP y₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hSD fun q _ _ => by positivity
    have hZr0 : 0 ≤ ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
      Finset.sum_nonneg fun q _ => by positivity
    have : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) =
        (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [sum_pi_inv]
    rw [this]
    exact (pow_le_pow_left₀ hZr0 hZr _).trans hZn
  have hSinv0 : 0 ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun p _ => by positivity
  -- the count error term
  have hcard : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) ≤
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSD
    have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
        ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [Fintype.card_piFinset]; simp
    rw [hcardT]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _
  have hy1 : (1 : ℝ) ≤ y₁ := by
    have hy2 := two_g_lt hP hL hA
    have : 1 ≤ y₁ := by omega
    exact_mod_cast this
  have hA2 : 4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ) ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hy1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h1 hzc0, hωzc, hzc0]
  have hce := hcerr y₁ u₀ z₀ R mAP hA _ hA2
  have hN : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) *
      (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have h0 : 0 ≤ 4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (omega (m' z₀ mAP)); linarith
    calc _ ≤ ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) *
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := mul_le_mul_of_nonneg_right hcard h0
      _ = (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := mul_comm _ _
      _ ≤ _ := hce
  -- the main term
  have h1000 := (lnN_le_exp hL).2
  have hu : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
    have hexp1 : exp 1 ≤ log (P.N : ℝ) :=
      le_trans (by linarith [Real.exp_one_lt_d9]) hL.logN
    have := Ups_le_log hexp1
    linarith
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    obtain ⟨hBy, -, hu', -, h4u, -⟩ := hA.1.1
    have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu'
    have : sqrt (u₀ : ℝ) ≤ u₀ := Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hexp29 : 1000 * log (P.N : ℝ) * η1 P ≤ exp (-29 * P.llN ^ 2) := by
    have e : exp (P.llN ^ 2) * η1 P = exp (-29 * P.llN ^ 2) := by
      unfold η1; rw [← exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h1000 hη1.le
    linarith
  have h3E : 3 * log (P.N : ℝ) * (2 * (omega (m' z₀ mAP) : ℝ) /
        ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + 2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) ≤ 1 := by
    have e : exp (P.llN ^ 2) * exp (-35 * P.llN ^ 2) = exp (-34 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h34 : exp (-34 * P.llN ^ 2) ≤ 1 := by
      rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
    have h1 := mul_le_mul_of_nonneg_right h1000 (exp_pos (-35 * P.llN ^ 2)).le
    have h2 := mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ 3 * log (P.N : ℝ))
    linarith only [h1, e, h34, h2, mul_pos hLn (exp_pos (-35 * P.llN ^ 2))]
  have hK := edge_E_bound (φ := (Nat.totient (m' z₀ mAP) : ℝ)) (m := (m' z₀ mAP : ℝ))
    (E1 := 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (η := η1 P) (g := (g z₀ mAP : ℝ))
    (Sinv := ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)))
    (F := ((4 * u₀).factorial : ℝ)) (ν := nu z₀ y₁ u₀) (R := (R : ℝ)) (u := sqrt (u₀ : ℝ))
    (lnN := log (P.N : ℝ)) (D := D u₀ z₀ R mAP) (e29 := exp (-29 * P.llN ^ 2))
    hm'R hgR hSinv hSinv0 hsu (Real.sqrt_nonneg _) hE10 h3E hmφ hφpos.le hη1.le hFpos.le hν0
    hRr hLn.le hDd hexp29
  rw [← hHg] at hK
  -- conclusion
  have hD0' := hD0
  rw [← sub_div, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have hsumabs : |Mψ y₁ u₀ z₀ R mAP ψ - Mψ y₁ u₀ z₀ R mAP
      ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1)| ≤
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p := by
    rw [hMdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hCfp p hp)
  have hνD : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  have h34le : exp (-34 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
  have hνD2 : exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP ≤
      exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have := mul_le_mul_of_nonneg_right h34le (mul_nonneg hν0 hD0.le)
    linarith only [this]
  have hνD3 : 0 ≤ exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  linarith [hsumabs, hsumC, hK, hN, hνD, hνD2, hνD3]

/-- **L3.5(4a) step (principal term, numerics)**: the four errors add up to `¼e^{−27(ln ln N)²}`. -/
theorem lemma_3_5_4a_step_prin_numeric : EvParams fun P =>
    exp (-29 * P.llN ^ 2) + 2 * exp (-34 * P.llN ^ 2) + exp (-28 * P.llN ^ 2) ≤
      (1 / 4) * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_loglog_ge 4] with N h P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ))
  have hy : 16 ≤ x ^ 2 := by nlinarith
  set y := x ^ 2
  have h17 : (17 : ℝ) ≤ exp y := by linarith [add_one_le_exp y]
  have he : exp (-y) ≤ 1 / 17 := by
    rw [exp_neg]
    calc (exp y)⁻¹ ≤ (17 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h17
      _ = 1 / 17 := by norm_num
  have hB : ∀ c : ℝ, 28 ≤ c → exp (-c * y) ≤ exp (-27 * y) * (1 / 17) := fun c hc => by
    have h1 : exp (-c * y) = exp (-27 * y) * exp (-((c - 27) * y)) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (le_trans (exp_le_exp.2 ?_) he) (exp_pos _).le
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ y)]
  have h29 := hB 29 (by norm_num)
  have h34 := hB 34 (by norm_num)
  have h28 := hB 28 (by norm_num)
  have := exp_pos (-27 * y)
  linarith

/-- **L3.5(4a) step (principal term)** (`paper.txt:1714–1756`): Lemma 3.3(1) on each
`J_P`, the `φ(m′)` cancellation, restoring tuples with `pᵢ ∣ m′`, part (3) (`ν̄ ≈ ν`) and
Lemma 3.1(1) for `ψ± − 1` give
`|M±_prin/((2R+1)(4u₀)! φ(m′)) − ν(z₀)| ≤ ¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_prin (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        |Mψ y₁ u₀ z₀ R mAP ψ / D u₀ z₀ R mAP - nu z₀ y₁ u₀| ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_continuity hC.pnt)).and
    (((lemma_3_5_4a_step_prin_brun hC).and (lemma_3_5_4a_step_prin_restore hC)).and
      ((lemma_3_5_4a_step_prin_edge hC).and lemma_3_5_4a_step_prin_numeric))).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ => ?_
  obtain ⟨⟨hpar, hcont⟩, ⟨hbrun, hrest⟩, hedge, hnum⟩ := h
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hH2 : H mAP R = 2 * (mAP * R) := by unfold H; ring
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h1 := abs_le.1 (hedge y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ)
  have h2 := abs_le.1 (hbrun y₁ u₀ z₀ R mAP hA)
  have h3 := abs_le.1 (hrest y₁ u₀ z₀ R mAP hA)
  have h4 := abs_le.1 hc
  have hn := mul_le_mul_of_nonneg_right hnum hν0
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **L3.5(4a) step (one heavy character, one tuple)** (`paper.txt:1757–1775`): for `χ ∈ X₁`
induced by `χ*` mod `r` (`2 ≤ r ≤ y₁^{3/5}`, `r ∣ m′`) and a fixed tuple `p ∈ P_{m′}(y₁)^{4u₀−1}`
with product `P`, the inner sum `∑_{m′₁ ∈ I′, (m′₁,m′)=1} χ*(m′₁) ψ±(g P m′₁/X₀)` is supported on an
interval of length `≤ 2H/(gP)` and nonempty only for `P ≤ 4X₀/y₁`; Riemann–Stieltjes partial
summation (`∫ |f_P′| ≤ ∫ |ψ±′| = 2`, Lemma 3.1(1)) and Lemma 3.3(2) with
`z = ⌈e^{40(ln ln N)²}⌉`, `ℓ₀ = ⌈35(ln ln N)²⌉` bound it by `3 sup|A| ≤ heavyBound`. -/
theorem lemma_3_5_4a_step_heavy_inner (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ χ ∈ X1 P.N y₁ z₀ mAP, ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
          ‖∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
              (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ)‖ ≤
            heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) := by
  refine (lemma_3_5_4a_step_params.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨hpar, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ p hp
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, ⟨hη0, hη⟩⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hy2 := two_g_lt hP hL hA
  have hy1 : (0 : ℝ) < y₁ := by
    have : 0 < y₁ := by omega
    exact_mod_cast this
  have hpr : ∀ i, (p i).Prime := fun i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPn : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpr i).pos
  obtain ⟨Pn, hPnd⟩ : ∃ Pn : ℕ, Pn = ∏ i, p i := ⟨_, rfl⟩
  rw [← hPnd] at hPn ⊢
  have hPnR : (0 : ℝ) < Pn := by exact_mod_cast hPn
  have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * Pn := mul_pos hgR hPnR
  have hcutoff := cutoff_supp hδ hψ hψψ
  have hkpos : ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), 0 < k := by
    intro k hk
    have hk' := ((mem_redIntsCop_iff hg).1 hk).1
    have h0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g z₀ mAP) := by positivity
    have : (0 : ℝ) < k := lt_of_le_of_lt h0 hk'
    exact_mod_cast this
  unfold heavyBound
  split_ifs with hcase
  · -- the main case `P ≤ 4 X₀ / y₁`
    -- the cutoff `ψ`
    have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
      obtain ⟨hc1, hc2, -⟩ := hψ
      rcases hψψ with h | h
      · rw [h]; exact hc1
      · rw [h]; exact hc2
    obtain ⟨hcd, hrange, hvar, -, -, -, -⟩ := hcom
    have hcd1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0) :=
      hcd.of_le (by first | exact le_top | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    -- the support window
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = η1 P * δ1 z₀ R mAP := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]; exact mul_pos (exp_pos _) hδ0
    have hxδ : x ≤ δ1 z₀ R mAP / 8 := by
      rw [hx]
      have := mul_le_mul_of_nonneg_right hη hδ0.le
      linarith
    have hsupp : ∀ u : ℝ, 0 < u → ψ u ≠ 0 →
        exp (-x) ≤ u ∧ u ≤ (1 + δ1 z₀ R mAP) * exp x := by
      have hA1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hB1 : 1 + δ1 z₀ R mAP ≤ (1 + δ1 z₀ R mAP) * exp x :=
        le_mul_of_one_le_right (by linarith) (one_le_exp hx0.le)
      obtain ⟨-, -, -, hmS, hpS, -, -⟩ := hψ
      intro u hu hne
      rcases hψψ with h | h
      · rw [h] at hne
        have := hmS u hu hne
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · rw [h] at hne
        have := hpS u hu hne
        rw [hx]
        exact this
    -- the window width
    have hBA : (1 + δ1 z₀ R mAP) * exp x - exp (-x) ≤ 2 * δ1 z₀ R mAP := by
      have h1 : exp x ≤ 1 + 2 * x := exp_le_one_add_two_mul hx0.le (by linarith)
      have h2 : 1 - x ≤ exp (-x) := by have := add_one_le_exp (-x); linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + δ1 z₀ R mAP)
      have h4 := mul_le_mul_of_nonneg_right hδ hx0.le
      nlinarith
    have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
      unfold δ1; exact div_mul_cancel₀ _ hX.ne'
    have hlohi : exp (-x) ≤ (1 + δ1 z₀ R mAP) * exp x := by
      have hA1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hB1 : 1 + δ1 z₀ R mAP ≤ (1 + δ1 z₀ R mAP) * exp x :=
        le_mul_of_one_le_right (by linarith) (one_le_exp hx0.le)
      linarith
    obtain ⟨ℓw, hℓw⟩ : ∃ ℓw : ℝ, ℓw = exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) :=
      ⟨_, rfl⟩
    obtain ⟨hw, hhw⟩ : ∃ hw : ℝ,
        hw = ((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) := ⟨_, rfl⟩
    have hℓw0 : 0 ≤ ℓw := by
      rw [hℓw]; exact div_nonneg (mul_nonneg (exp_pos _).le hX.le) hq.le
    have hhw0 : 0 ≤ hw := by
      rw [hhw]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) hX.le) hq.le
    have hww : 0 ≤ hw - ℓw := by
      rw [hℓw, hhw]
      exact sub_nonneg.2 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlohi hX.le) hq.le)
    have hwidth : hw - ℓw ≤ 2 * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := by
      have e1 : hw - ℓw = ((1 + δ1 z₀ R mAP) * exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * Pn) := by rw [hℓw, hhw]; ring
      rw [e1]
      calc ((1 + δ1 z₀ R mAP) * exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn)
          ≤ (2 * δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBA hX.le) hq.le
        _ = 2 * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := by rw [← hδX]; ring
    -- reduce the inner sum to the window
    obtain ⟨W, hW⟩ : ∃ W : Finset ℕ, W = Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw hw := ⟨_, rfl⟩
    have hWK : ∀ k ∈ W, k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP) := fun k hk => by
      rw [hW] at hk; exact (Finset.mem_filter.1 hk).1
    have hS1 : ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) =
        ∑ k ∈ W, χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [hW]
      symm
      unfold Kwin
      refine Finset.sum_filter_of_ne fun k hk hne => ?_
      have hψne : ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      have hkp : (0 : ℝ) < ((k * Pn : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (hkpos k hk) hPn
      have hu : 0 < (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP :=
        div_pos (mul_pos hgR hkp) hX
      have hs := hsupp _ hu hψne
      have := (win_iff hX hg hPn (exp (-x)) ((1 + δ1 z₀ R mAP) * exp x)).1 ⟨hs.1, hs.2⟩
      rw [hℓw, hhw]; exact this
    -- the Abel summation set-up
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℂ, ∀ k, c' k =
        if k ∈ W then χ.primitiveCharacter (k : ZMod χ.conductor) else 0 := ⟨_, fun _ => rfl⟩
    have hc0 : c' 0 = 0 := by
      rw [hc']
      have : (0 : ℕ) ∉ W := fun h0 => by
        have := hkpos 0 (hWK 0 h0); omega
      rw [if_neg this]
    have hb : (1 / 2 : ℝ) ≤ hw + 1 := by linarith
    have hWsub : W ⊆ Finset.Ioc 0 ⌊hw + 1⌋₊ := by
      intro k hk
      have hk0 := hkpos k (hWK k hk)
      have hk1 : (k : ℝ) ≤ hw := by
        rw [hW] at hk; exact (Finset.mem_filter.1 hk).2.2
      exact Finset.mem_Ioc.2 ⟨hk0, Nat.le_floor (by linarith)⟩
    have hxh : (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈
        Xheavy P.N y₁ := by
      have hχ' := hχ
      simp only [X1, Xall, Finset.mem_filter, Finset.mem_univ, true_and] at hχ'
      exact hχ'.2
    have hrmem := (mem_Xheavy.1 hxh).1
    have hr2 : 2 ≤ χ.conductor := (Finset.mem_Icc.1 hrmem).1
    have hr3 : χ.conductor ≠ 2 := fun h =>
      prim_ne_two χ.primitiveCharacter χ.primitiveCharacter_isPrimitive h
    have hr3' : 3 ≤ χ.conductor := by omega
    have hr3R : (3 : ℝ) ≤ χ.conductor := by exact_mod_cast hr3'
    have hrdvd : χ.conductor ∣ m' z₀ mAP := DirichletCharacter.conductor_dvd_level χ
    -- the numerical constants
    obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
    have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
      have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
        have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
          Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
        exact_mod_cast Finset.card_le_card this
      exact h2.trans hA.1.2.1
    have hcoef : (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ (3 / 2) * exp (-35 * P.llN ^ 2) := by
      have h1 := z_coef hL hωm
      have h2 : exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ exp (-35 * P.llN ^ 2) :=
        exp_le_exp.2 (by linarith)
      linarith
    have hcoef0 : 0 ≤ (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by
      have : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
      positivity
    have hzc := zc_ge hL
    have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
      have hb5 := (lnN_le_exp hL).1
      have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
        exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
      linarith
    have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
    have hs17 : (17 / 10 : ℝ) ≤ sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) := by
      have h1 : (17 / 10 : ℝ) ≤ sqrt (χ.conductor : ℝ) :=
        Real.le_sqrt_of_sq_le (by
          have h3c : (3 : ℝ) ≤ χ.conductor := by exact_mod_cast hr3'
          linarith only [h3c])
      have h2 : (1 : ℝ) ≤ log (χ.conductor : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        have e : (2.7182818286 : ℝ) ≤ 3 := by norm_num
        linarith
      calc (17 / 10 : ℝ) = 17 / 10 * 1 := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (Real.sqrt_nonneg _)
    -- the bound `M` for the partial sums
    obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) * (hw - ℓw) +
        zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) + zc P +
        (omega (m' z₀ mAP) : ℝ) := ⟨_, rfl⟩
    have hPS : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (hw + 1),
        ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ M := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hfil : (Finset.Icc 0 ⌊t⌋₊).filter (fun k => k ∈ W) =
          Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw (min hw t) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, hW, Kwin, le_min_iff]
        rw [Nat.le_floor_iff ht0]
        constructor
        · rintro ⟨⟨-, hkt⟩, hk, h1, h2⟩
          exact ⟨hk, h1, h2, hkt⟩
        · rintro ⟨hk, h1, h2, hkt⟩
          exact ⟨⟨Nat.zero_le _, hkt⟩, hk, h1, h2⟩
      have hsum : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k =
          ∑ k ∈ Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw (min hw t),
            χ.primitiveCharacter (k : ZMod χ.conductor) := by
        rw [← hfil, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc']
      rw [hsum]
      have hK := Kwin_chi hC.polyaVinogradov (y₁ := y₁) hg hm'pos (h := min hw t) hℓw0 hz16 hℓ0
        χ.primitiveCharacter (by omega) χ.primitiveCharacter_isPrimitive hrdvd
      have hL1 : max 0 (min (min hw t) ((y₁ : ℝ) / g z₀ mAP) -
          max ℓw ((y₁ : ℝ) / (2 * g z₀ mAP))) ≤ hw - ℓw := by
        refine max_le hww ?_
        exact sub_le_sub (le_trans (min_le_left _ _) (min_le_left _ _)) (le_max_left _ _)
      have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
      rw [hzcd] at hK
      rw [hMd]
      have := mul_le_mul_of_nonneg_left hL1 hcoef0
      linarith
    -- Abel summation
    have hcc : 0 < (g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP := div_pos hq hX
    have habel := abel_psi hcd1 hrange hvar hcc c' hc0 hb hPS
    have hsub : ∑ k ∈ W, (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k =
        ∑ k ∈ Finset.Ioc 0 ⌊hw + 1⌋₊,
          (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k :=
      Finset.sum_subset hWsub (fun k _ hk => by simp [hc', hk])
    have heq : ∑ k ∈ Finset.Ioc 0 ⌊hw + 1⌋₊,
          (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k =
        ∑ k ∈ W, χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [← hsub]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcop : Nat.Coprime k (m' z₀ mAP) := (Finset.mem_filter.1 (hWK k hk)).2
      have hχk := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ)
        (a := (k : ℤ)) (Nat.isCoprime_iff_coprime.2 hcop)
      simp only [Int.cast_natCast] at hχk
      have hargs : (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP =
          (g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k := by push_cast; ring
      rw [hc', if_pos hk, hχk, hargs, mul_comm]
    -- the final numerical comparison
    have hfinal : 3 * M ≤ 9 * exp (-35 * P.llN ^ 2) * H mAP R / ((g z₀ mAP : ℝ) * Pn) +
        6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) := by
      have h1 := mul_le_mul hcoef hwidth hww (by positivity)
      have hdiv : 9 * exp (-35 * P.llN ^ 2) * H mAP R / ((g z₀ mAP : ℝ) * Pn) =
          9 * exp (-35 * P.llN ^ 2) * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := mul_div_assoc _ _ _
      rw [hMd, hdiv]
      have h2 : zc P + (omega (m' z₀ mAP) : ℝ) ≤
          zc P * (sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_left hs17 hzc0, hωzc, hzc0]
      linarith only [h1, h2]
    rw [hS1, ← heq]
    exact habel.trans hfinal
  · -- `P > 4 X₀ / y₁`: all terms vanish
    have hbig : 4 * X0 z₀ R mAP < Pn * y₁ := by
      have := not_le.1 hcase
      rw [div_lt_iff₀ hy1] at this
      linarith
    have hzero : ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) = 0 := by
      intro k hk
      have hk' := (mem_redIntsCop_iff hg).1 hk
      have hψ0 : ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) = 0 := by
        by_contra hne
        have hkp : (0 : ℝ) < ((k * Pn : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (hkpos k hk) hPn
        have hu : 0 < (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP :=
          div_pos (mul_pos hgR hkp) hX
        have hle := hcutoff _ hu hne
        rw [div_le_iff₀ hX] at hle
        have hk2 : (y₁ : ℝ) < 2 * g z₀ mAP * k := by
          have := hk'.1
          rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * g z₀ mAP)] at this
          linarith
        push_cast at hle
        nlinarith [mul_lt_mul_of_pos_left hk2 hPnR, hbig]
      rw [hψ0]; simp
    rw [Finset.sum_eq_zero hzero]
    simp

/-- **L3.5(4a) step (one heavy character, sum over tuples)** (`paper.txt:1775–1781`): summing
`heavyBound` over `p ∈ P_{m′}(y₁)^{4u₀−1}` and dividing by `D = (2R+1)(4u₀)! φ(m′)`, with
`H/(g(2R+1)) ≤ m′`, `m′/φ(m′) ≤ 3 ln N`, `∑_p 1/P ≤ Z_P^{4u₀−1} ≤ 10√u₀ (4u₀)! ν(z₀)` (part (3)),
`|P(y₁)|^{4u₀−1} y₁/(X₀ (4u₀)! ν) ≤ L_N(1/3, 0.005)` and
`z^{2ℓ₀} √r ln r · g X₀/(y₁ H) ≤ y₁^{−0.37}` (`r ≤ y₁^{3/5}`, `g ≤ y₁^{3/10}`), gives `≤
e^{−34(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_heavy_sum (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      ∀ χ ∈ X1 P.N y₁ z₀ mAP,
        (∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
            heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i)) / D u₀ z₀ R mAP ≤
          exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_sandwich hC.pnt)).and
    (EvParams.of_eventually
      (Φ := fun P => LargeN P.N ∧ P.llN ^ 4 ≤ (1 / 30000) * Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_ll4_le (δ := 1 / 30000) (by norm_num)]
        with N hL h4 P hPN _
      subst hPN; exact ⟨hL, h4⟩))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hL, hll4⟩ y₁ u₀ z₀ R mAP hA χ hχ
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hω := hA.1.2.1
  have hgy := hA.1.2.2.1
  have hu1 := hA.one_le_u₀
  have hD := D_pos u₀ z₀ R mAP hm
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have : sqrt (u₀ : ℝ) ≤ u₀ := Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith only [h4u, hUpsΛ]
  have hκ := Params.κ0_bounds
  -- the conductor of `χ`
  have hχ' := hχ
  simp only [X1, Xall, Finset.mem_filter, Finset.mem_univ, true_and] at hχ'
  obtain ⟨hχ1, hχh⟩ := hχ'
  have hrmem := (mem_Xheavy.1 hχh).1
  have hr2 : 2 ≤ χ.conductor := (Finset.mem_Icc.1 hrmem).1
  have hr3 : χ.conductor ≤ ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := (Finset.mem_Icc.1 hrmem).2
  have hrR : (χ.conductor : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) :=
    (Nat.cast_le.2 hr3).trans (Nat.floor_le (Real.rpow_nonneg hy0.le _))
  have hr2R : (2 : ℝ) ≤ χ.conductor := by exact_mod_cast hr2
  have hlogr : log (χ.conductor : ℝ) ≤ 2 * sqrt (χ.conductor : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg _ : (0 : ℝ) ≤ χ.conductor)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have e : sqrt (χ.conductor : ℝ) / (1 / 2) = 2 * sqrt (χ.conductor : ℝ) := by ring
    linarith
  have hsr : sqrt (χ.conductor : ℝ) * sqrt (χ.conductor : ℝ) = χ.conductor :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hzc0 : 0 ≤ zc P := by unfold zc; positivity
  have hlog0 : 0 ≤ log (χ.conductor : ℝ) := Real.log_nonneg (by linarith)
  have hA2le : 6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) ≤
      12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) ≤ 2 * χ.conductor := by
      linarith only [mul_le_mul_of_nonneg_left hlogr (Real.sqrt_nonneg (χ.conductor : ℝ)), hsr]
    calc 6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)
        = 6 * zc P * (sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)) := by ring
      _ ≤ 6 * zc P * (2 * (y₁ : ℝ) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hzc0)
      _ = _ := by ring
  -- the pointwise bound for `heavyBound`
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 9 * exp (-35 * P.llN ^ 2) * H mAP R / g z₀ mAP := ⟨_, rfl⟩
  obtain ⟨A2, hA2d⟩ : ∃ A2 : ℝ, A2 = 6 * zc P * sqrt (χ.conductor : ℝ) *
      log (χ.conductor : ℝ) := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by
    rw [hA1]
    exact div_nonneg (mul_nonneg (by positivity) hHpos.le) hgR.le
  have hA20 : 0 ≤ A2 := by
    rw [hA2d]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hzc0) (Real.sqrt_nonneg _)) hlog0
  have hpt : ∀ p : Fin (4 * u₀ - 1) → ℕ,
      heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) ≤
        A1 * (1 / ((∏ i, p i : ℕ) : ℝ)) + A2 := by
    intro p
    unfold heavyBound
    split_ifs with h
    · apply le_of_eq
      rw [hA1, hA2d, div_mul_div_comm, mul_one]
    · exact add_nonneg (mul_nonneg hA10 (by positivity)) hA20
  have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
  have hZr : ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) ≤ ZP y₁ :=
    Finset.sum_le_sum_of_subset_of_nonneg hSD fun q _ _ => by positivity
  have hZr0 : 0 ≤ ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSD
  have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
      ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
    unfold redTuples; rw [Fintype.card_piFinset]; simp
  have hsum : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
        heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) ≤
      A1 * ZP y₁ ^ (4 * u₀ - 1) + A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    calc _ ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (A1 * (1 / ((∏ i, p i : ℕ) : ℝ)) + A2) :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = A1 * (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) +
          A2 * ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcardT]
          unfold redTuples
          rw [sum_pi_inv]
          ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZr0 hZr _) hA10)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _) hA20)
  -- `D`, `H`, `g`, `m'`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hA1v : A1 = 18 * exp (-35 * P.llN ^ 2) * (m' z₀ mAP : ℝ) * R := by
    have hgne : (g z₀ mAP : ℝ) ≠ 0 := hgR.ne'
    rw [hA1, hHg, div_eq_iff hgne]; ring
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- `m' ≤ 3 ln N · φ(m')`
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith) hφpos.le
    linarith
  -- `Z^n ≤ 10 √u₀ (4u₀)! ν`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  have hE : exp (-34 * P.llN ^ 2) = exp (-35 * P.llN ^ 2) * exp (P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  -- first part: `A1 Z^n ≤ ½ e ν D`
  have hpart1 : A1 * ZP y₁ ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have hnum : 540 * log (P.N : ℝ) * sqrt (u₀ : ℝ) ≤ exp (P.llN ^ 2) := by
      have hsL : sqrt (u₀ : ℝ) * log (P.N : ℝ) ≤ log (P.N : ℝ) * log (P.N : ℝ) :=
        mul_le_mul_of_nonneg_right hsu hL0.le
      have hLL : log (P.N : ℝ) * log (P.N : ℝ) = exp (2 * log (log (P.N : ℝ))) := by
        rw [two_mul, exp_add, exp_log hL0]
      have h540 : (540 : ℝ) ≤ exp 540 := by linarith [add_one_le_exp (540 : ℝ)]
      have hll2' : 540 + 2 * log (log (P.N : ℝ)) ≤ P.llN ^ 2 := by
        unfold Params.llN; linarith only [mul_nonneg hll0 (sub_nonneg.2 hll105), hll105]
      calc 540 * log (P.N : ℝ) * sqrt (u₀ : ℝ) = 540 * (sqrt (u₀ : ℝ) * log (P.N : ℝ)) := by ring
        _ ≤ exp 540 * exp (2 * log (log (P.N : ℝ))) := by
            rw [← hLL]
            exact mul_le_mul h540 hsL (mul_nonneg (Real.sqrt_nonneg _) hL0.le) (exp_pos _).le
        _ = exp (540 + 2 * log (log (P.N : ℝ))) := by rw [← exp_add]
        _ ≤ exp (P.llN ^ 2) := exp_le_exp.2 hll2'
    have hFD : (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) ≥
        exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
          (Nat.totient (m' z₀ mAP) : ℝ)) := by
      rw [hDd]
      have hnn : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := mul_nonneg he0.le hν0
      have : 0 ≤ ((4 * u₀).factorial : ℝ) * (Nat.totient (m' z₀ mAP) : ℝ) :=
        mul_nonneg hFpos.le hφpos.le
      linarith only [mul_nonneg hnn this]
    refine le_trans ?_ hFD
    -- `A1 Z^n ≤ 540 e35 ln N √u₀ φ R (4u₀)! ν`
    have h1 : A1 * ZP y₁ ^ (4 * u₀ - 1) ≤ 18 * exp (-35 * P.llN ^ 2) * (3 * log (P.N : ℝ) *
        Nat.totient (m' z₀ mAP)) * R * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
          nu z₀ y₁ u₀) := by
      rw [hA1v]
      have hc : 0 ≤ 18 * exp (-35 * P.llN ^ 2) * R := by positivity
      calc 18 * exp (-35 * P.llN ^ 2) * (m' z₀ mAP : ℝ) * R * ZP y₁ ^ (4 * u₀ - 1)
          = (18 * exp (-35 * P.llN ^ 2) * R) * ((m' z₀ mAP : ℝ) * ZP y₁ ^ (4 * u₀ - 1)) := by ring
        _ ≤ (18 * exp (-35 * P.llN ^ 2) * R) * ((3 * log (P.N : ℝ) *
              Nat.totient (m' z₀ mAP)) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
                nu z₀ y₁ u₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmφ hZn (pow_nonneg hZ0 _)
              (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hφpos.le)) hc
        _ = _ := by ring
    refine h1.trans ?_
    have hee : exp (-34 * P.llN ^ 2) = exp (-35 * P.llN ^ 2) * exp (P.llN ^ 2) := hE
    have hB0 : 0 ≤ exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
        (Nat.totient (m' z₀ mAP) : ℝ)) :=
      mul_nonneg (mul_nonneg he35.le hν0) (mul_nonneg (mul_nonneg hRr hFpos.le) hφpos.le)
    calc 18 * exp (-35 * P.llN ^ 2) * (3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP)) * R *
          (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀)
        = (540 * log (P.N : ℝ) * sqrt (u₀ : ℝ)) *
          (exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ))) := by ring
      _ ≤ exp (P.llN ^ 2) * (exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ))) := mul_le_mul_of_nonneg_right hnum hB0
      _ = exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ)) := by rw [hee]; ring
  -- second part: `A2 |P|^n ≤ ½ e ν D`
  have hpart2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    -- cardinality of `P(y₁)`
    have hPc : ((dyadicPrimes y₁).card : ℝ) ≤ y₁ * ZP y₁ := by
      have hq : ∀ q ∈ dyadicPrimes y₁, (1 : ℝ) ≤ y₁ * (1 / (q : ℝ)) := by
        intro q hq
        obtain ⟨hqp, -, hqy⟩ := Weight.mem_primes.1 hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
        have : (q : ℝ) ≤ y₁ := by exact_mod_cast hqy
        rw [mul_one_div, le_div_iff₀ hq0]; linarith
      calc ((dyadicPrimes y₁).card : ℝ) = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) := by simp
        _ ≤ ∑ q ∈ dyadicPrimes y₁, (y₁ : ℝ) * (1 / (q : ℝ)) := Finset.sum_le_sum hq
        _ = y₁ * ZP y₁ := by rw [← Finset.mul_sum]; rfl
    have hPcn : ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
          nu z₀ y₁ u₀) := by
      calc _ ≤ ((y₁ : ℝ) * ZP y₁) ^ (4 * u₀ - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _
        _ = (y₁ : ℝ) ^ (4 * u₀ - 1) * ZP y₁ ^ (4 * u₀ - 1) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hZn (pow_nonneg hy0.le _)
    have hy35 : (y₁ : ℝ) ^ ((3 : ℝ) / 5) = exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) :=
      Real.rpow_def_of_pos hy0 _
    have hcastn : ((4 * u₀ - 1 : ℕ) : ℝ) = 4 * (u₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * u₀)]; norm_num
    have hyn : (y₁ : ℝ) ^ (4 * u₀ - 1) = exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
      rw [← hcastn, exp_nat_mul, exp_log hy0]
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 -
        Lambda13 (P.N : ℝ) / 5 := ⟨_, rfl⟩
    have hHW : (1 / 2) * exp W ≤ H mAP R := by
      have e1 : exp W = exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2) *
          exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add, hW]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_right hz1 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h2 := mul_le_mul_of_nonneg_right hX2 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h3 : X0 z₀ R mAP * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R := hlo
      rw [e1]
      linarith only [h1, h2, h3]
    have hgb : (g z₀ mAP : ℝ) ≤ exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) := by
      have h := hgy
      rw [Real.rpow_def_of_pos hy0] at h
      exact h
    have hDlow : H mAP R * ((4 * u₀).factorial : ℝ) ≤
        3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * D u₀ z₀ R mAP := by
      rw [hDd, hHg]
      have hk : 0 ≤ (g z₀ mAP : ℝ) * (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) :=
        mul_nonneg (mul_nonneg hgR.le (by positivity)) hFpos.le
      linarith only [mul_le_mul_of_nonneg_left hmφ hk,
        mul_nonneg (mul_nonneg hgR.le hFpos.le) hm'R.le]
    have hzc : zc P ≤ exp (Lambda13 (P.N : ℝ) / 10) :=
      (zc_le hL hll4).trans (exp_le_exp.2 (by linarith))
    have hnum2 := heavy_num2 (Lm := Lambda13 (P.N : ℝ)) (ly := log (y₁ : ℝ)) (zc := zc P)
      (s := sqrt (u₀ : ℝ)) (L := log (P.N : ℝ)) (ll2 := P.llN ^ 2) (uk := 4 * (u₀ : ℝ) * κ0)
      hl hly hzc hzc0 hs0.le hsu hlogNle (by linarith)
      (by linarith only [mul_le_mul_of_nonneg_left hκ.2.le (by linarith only [hu10] : (0 : ℝ) ≤ u₀), hu0Λ])
    have hMnn : 0 ≤ 720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hzc0) hs0.le)
        (mul_nonneg (exp_pos _).le (exp_pos _).le)
    have hA : 720 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
        exp (-34 * P.llN ^ 2) * H mAP R := by
      have e2 : exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
          Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W) =
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
            exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, hW]; congr 1; ring
      have hid : 2 * (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) *
          (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))))) =
          (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) := by
        calc _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
                exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) := by ring
          _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
                Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W)) := by rw [e2]
          _ = _ := by ring
      have hbound2 : (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) ≤
          1 * (exp (-34 * P.llN ^ 2) * exp W) :=
        mul_le_mul_of_nonneg_right hnum2 (by positivity)
      have hgY : (g z₀ mAP : ℝ) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
          (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) ≤
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_right hgb hMnn
      have hWH := mul_le_mul_of_nonneg_left hHW he0.le
      linarith only [hid, hbound2, hgY, hWH]
    have hA2' : A2 ≤ 12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) := by
      rw [hA2d, ← hy35]; exact hA2le
    have h2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5))) *
          (exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) *
            (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀)) := by
      refine mul_le_mul hA2' ?_ (pow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (mul_nonneg (by norm_num) hzc0) (exp_pos _).le)
      rw [← hyn]; exact hPcn
    have hc0 : 0 < 3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) := mul_pos (mul_pos (by norm_num) hgR) hL0
    refine le_of_mul_le_mul_left ?_ hc0
    have hnf : 0 ≤ nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := mul_nonneg hν0 hFpos.le
    have h3 := mul_le_mul_of_nonneg_right
      (show 360 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
          (1 / 2) * (exp (-34 * P.llN ^ 2) * H mAP R) by linarith [hA]) hnf
    have h4 := mul_le_mul_of_nonneg_left hDlow
      (show 0 ≤ (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀) from
        mul_nonneg (by norm_num) (mul_nonneg he0.le hν0))
    have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
    linarith [h3, h4, h5]
  rw [div_le_iff₀ hD]
  linarith [hsum, hpart1, hpart2]

/-- **L3.5(4a) step (one heavy character)** (`paper.txt:1757–1781`): for `χ ∈ X₁`, partial
summation in `m′₁` against Lemma 3.3(2) (Pólya–Vinogradov, conductor `r ≤ y₁^{3/5}`) gives
`|S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ e^{−34(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_heavy_each (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ χ ∈ X1 P.N y₁ z₀ mAP,
          ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ / D u₀ z₀ R mAP ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_4a_step_heavy_inner hC)).and
    (lemma_3_5_4a_step_heavy_sum hC)).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ => ?_
  obtain ⟨⟨hpar, hin⟩, hsum⟩ := h
  obtain ⟨hm, hX, ⟨-, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hS := Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz χ ψ (cutoff_supp hδ hψ hψψ)
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hnorm : ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hfac : ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) =
        χ ((∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
            (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_mul, map_mul]
      ring
    rw [hfac, norm_mul]
    calc _ ≤ 1 * ‖∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
            (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact hin y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ p hp
  have hs := hsum y₁ u₀ z₀ R mAP hA χ hχ
  rw [div_le_iff₀ hD0] at hs ⊢
  exact hnorm.trans hs

/-- **L3.5(4a) step (number of heavy characters)** (`paper.txt:1706–1708`): `|X₁| ≤ (ln N)^83`
by part (2) (a character mod `m′` is determined by its primitive character). -/
theorem lemma_3_5_4a_step_heavy_count (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      ((X1 P.N y₁ z₀ mAP).card : ℝ) ≤ (log P.N) ^ 83 := by
  refine (lemma_3_5_2 hC.largeSieve hC.pnt).mono fun P _ h y₁ u₀ z₀ R mAP hA => ?_
  classical
  refine le_trans ?_ (h y₁ u₀ hA.1.1).1
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ (m' z₀ mAP) =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r))
      (X1 P.N y₁ z₀ mAP : Set (DirichletCharacter ℂ (m' z₀ mAP))) := by
    intro χ _ χ' _ he
    rw [← χ.changeLevel_primitiveCharacter, ← χ'.changeLevel_primitiveCharacter]
    exact changeLevel_eq_of_sigma_eq _ _ _ _ he
  have := Finset.card_le_card_of_injOn _ (fun χ hχ => (Finset.mem_filter.1 hχ).2) hinj
  exact_mod_cast this


/-- **L3.5(4a) step (remaining characters, Mellin inversion)** (`paper.txt:1783–1802`): Lemma 3.1(2)
(Mellin inversion, `S±(χ) = (1/2π)∫ ψ̂±(it) (X₀/g)^{it} A(χ,it) Q(χ,it)^{4u₀−1} dt`, the
Dirichlet series being a finite sum), the bound `|ψ̂±(it)(X₀/g)^{it}| = |ψ̂±(it)|`, and the
trivial bounds `|A| ≤ y₁/g`, `|Q| ≤ |P(y₁)|` on the tail `|t| > T_Mel`, give: if `K` bounds
`∑_{χ ∈ X₂} |A||Q|^{4u₀−1}` on `|t| ≤ T_Mel`, then
`|∑_{χ ∈ X₂} χ̄(z₀′) S±(χ)| ≤ (2π)^{−1} ‖ψ̂‖₁ K + (2π)^{−1} |X₂| (y₁/g) |P(y₁)|^{4u₀−1} ∫_{|t|>T_Mel} |ψ̂|`. -/
theorem lemma_3_5_4a_step_rest_mellin : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ K : ℝ, (∀ t : ℝ, |t| ≤ TMel P.N →
            ∑ χ ∈ X2 P.N y₁ z₀ mAP,
              ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤ K) →
          ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ ≤
            (1 / (2 * π)) * mnorm ψ * K +
              (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
                ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ := by
  refine lemma_3_5_4a_step_params.mono ?_
  intro P hP hpar y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ K hK
  obtain ⟨hm, hX, ⟨-, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hψsupp := cutoff_supp hδ hψ hψψ
  have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
    obtain ⟨hc1, hc2, -⟩ := hψ
    rcases hψψ with h | h
    · rw [h]; exact hc1
    · rw [h]; exact hc2
  obtain ⟨-, -, -, -, hinv, -, -⟩ := hcom
  have hinv' : ∀ u : ℝ, 0 < u → (ψ u : ℂ) =
      (1 / (2 * (π : ℂ))) * ∫ t : ℝ, mel ψ t * (u : ℂ) ^ (-(Complex.I * t)) := hinv
  have hmn : mnorm ψ = ∫ t : ℝ, ‖mel ψ t‖ := rfl
  have hmt : mtail (TMel P.N) ψ = ∫ t in {t : ℝ | TMel P.N < |t|}, ‖mel ψ t‖ := rfl
  have h2π : (0 : ℝ) < 1 / (2 * π) := by positivity
  have hnorm2π : ‖(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * (π : ℂ))) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; try ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2π]
  have hΦ0 : 0 ≤ mnorm ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have htail0 : 0 ≤ mtail (TMel P.N) ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have hK0 : 0 ≤ K := by
    refine le_trans (Finset.sum_nonneg fun χ _ => ?_) (hK 0 ?_)
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    · rw [abs_zero]; exact TMel_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((X2 P.N y₁ z₀ mAP).card : ℝ) *
      (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  by_cases hz : ∀ u : ℝ, 0 < u → ψ u = 0
  · -- every `S^ψ(χ)` vanishes
    have hS0 : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), Sχ y₁ u₀ z₀ R mAP χ ψ = 0 := by
      intro χ
      unfold Sχ
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1
      have hpos : (0 : ℝ) < g z₀ mAP * n / X0 z₀ R mAP := div_pos (mul_pos hgR hn1) hX
      rw [hz _ hpos]; simp
    have hcs0 : charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ = 0 := by
      unfold charSum
      exact Finset.sum_eq_zero fun χ _ => by rw [hS0 χ, mul_zero]
    rw [hcs0, norm_zero]
    have hrest : 0 ≤ (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
        ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ :=
      mul_nonneg (by positivity) htail0
    have h1 : 0 ≤ (1 / (2 * π)) * mnorm ψ * K := mul_nonneg (mul_nonneg h2π.le hΦ0) hK0
    linarith
  · push Not at hz
    obtain ⟨u₁, hu₁, hψu₁⟩ := hz
    have hJ : MeasureTheory.Integrable
        (fun t : ℝ => mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) := by
      by_contra hnot
      have h := hinv' u₁ hu₁
      rw [MeasureTheory.integral_undef hnot, mul_zero] at h
      exact hψu₁ (Complex.ofReal_eq_zero.1 h)
    have hΦint : MeasureTheory.Integrable (fun t : ℝ => ‖mel ψ t‖) :=
      hJ.norm.congr (Filter.Eventually.of_forall fun t => by
        simp only [norm_mul, norm_ofReal_cpow_imag u₁ hu₁ t, mul_one])
    have hint : ∀ u : ℝ, 0 < u → MeasureTheory.Integrable
        (fun t : ℝ => mel ψ t * (u : ℂ) ^ (-(Complex.I * t))) := by
      intro u hu
      have hw : Continuous fun t : ℝ => (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := by
        refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
        exact_mod_cast (div_pos hu hu₁).ne'
      have hu₁c : (u₁ : ℂ) ≠ 0 := by exact_mod_cast hu₁.ne'
      have hmul : ∀ t : ℝ, mel ψ t * (u : ℂ) ^ (-(Complex.I * t)) =
          (mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) *
            (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := by
        intro t
        have h1 : (u : ℂ) = (u₁ : ℂ) * ((u / u₁ : ℝ) : ℂ) := by
          push_cast; field_simp
        rw [mul_assoc, ← Complex.mul_cpow_ofReal_nonneg hu₁.le (div_pos hu hu₁).le, ← h1]
      have hfun : (fun t : ℝ => mel ψ t * (u : ℂ) ^ (-(Complex.I * t))) =
          fun t : ℝ => (mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) *
            (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := funext hmul
      rw [hfun]
      refine hJ.norm.mono' (hJ.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => le_of_eq ?_)
      rw [norm_mul, norm_ofReal_cpow_imag _ (div_pos hu hu₁) t, mul_one]
    obtain ⟨fk, hfk⟩ : ∃ fk : DirichletCharacter ℂ (m' z₀ mAP) →
        (Fin (4 * u₀ - 1) → ℕ) → ℕ → ℝ → ℂ,
        ∀ χ p k t, fk χ p k t = χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
            (-(Complex.I * t)))) := ⟨_, fun _ _ _ _ => rfl⟩
    have hpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        0 < (g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP := by
      intro p hp k hk
      have := tuple_pos hp hk
      exact div_pos (mul_pos hgR (by exact_mod_cast this)) hX
    have hfk_int : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
        ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), MeasureTheory.Integrable (fk χ p k) := by
      intro χ p hp k hk
      have h := (hint _ (hpos p hp k hk)).const_mul
        (χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)))
      have e : fk χ p k = fun t => χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
            (-(Complex.I * t)))) := funext (hfk χ p k)
      rw [e]; exact h
    have hSχ : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), Sχ y₁ u₀ z₀ R mAP χ ψ =
        (1 / (2 * (π : ℂ))) * ∫ t : ℝ,
          ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
            fk χ p k t := by
      intro χ
      rw [Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz χ ψ hψsupp,
        ← sum_sum_integral _ _ (fk χ) (hfk_int χ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hfk]
      rw [hinv' _ (hpos p hp k hk), MeasureTheory.integral_const_mul]
      ring
    have hcs : charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ =
        (1 / (2 * (π : ℂ))) * ∫ t : ℝ, mel ψ t *
          ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
          ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
            (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1)) := by
      have hgint : ∀ χ ∈ X2 P.N y₁ z₀ mAP, MeasureTheory.Integrable (fun t : ℝ =>
          χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
            ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t) := fun χ _ =>
        (MeasureTheory.integrable_finsetSum _ fun p hp =>
          MeasureTheory.integrable_finsetSum _ fun k hk => hfk_int χ p hp k hk).const_mul _
      unfold charSum
      calc ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
              Sχ y₁ u₀ z₀ R mAP χ ψ
          = ∑ χ ∈ X2 P.N y₁ z₀ mAP, (1 / (2 * (π : ℂ))) * ∫ t : ℝ,
              χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
                ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [hSχ χ, MeasureTheory.integral_const_mul]; ring
        _ = (1 / (2 * (π : ℂ))) * ∫ t : ℝ, ∑ χ ∈ X2 P.N y₁ z₀ mAP,
              χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
                ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t := by
            rw [← Finset.mul_sum, MeasureTheory.integral_finsetSum _ hgint]
        _ = _ := by
            congr 1
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            try dsimp only
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => ?_
            have h := term_integrand y₁ u₀ z₀ R mAP hg hX χ ψ t
            simp only [hfk]
            rw [h]
            ring
    -- the bounds
    have hbG : ∀ t : ℝ, ‖∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
        (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ ≤
        ∑ χ ∈ X2 P.N y₁ z₀ mAP, ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) := by
      intro t
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
      rw [norm_mul, norm_mul, norm_pow]
      calc _ ≤ 1 * (‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1)) :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _)
              (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
        _ = _ := one_mul _
    have hbC : ∀ t : ℝ, ∑ χ ∈ X2 P.N y₁ z₀ mAP,
        ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤ C := by
      intro t
      calc _ ≤ ∑ χ ∈ X2 P.N y₁ z₀ mAP,
            (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) :=
          Finset.sum_le_sum fun χ _ => mul_le_mul (norm_Apoly_le y₁ z₀ mAP hg χ t)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_Qpoly_le y₁ z₀ mAP χ t) _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = C := by rw [Finset.sum_const, nsmul_eq_mul, hC]
    have hSm : MeasurableSet {t : ℝ | TMel P.N < |t|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ t, b t = K * ‖mel ψ t‖ +
        C * ({t : ℝ | TMel P.N < |t|}.indicator (fun t => ‖mel ψ t‖) t) := ⟨_, fun _ => rfl⟩
    have hbfun : b = fun t => K * ‖mel ψ t‖ +
        C * ({t : ℝ | TMel P.N < |t|}.indicator (fun t => ‖mel ψ t‖) t) := funext hb
    have hbint : MeasureTheory.Integrable b := by
      rw [hbfun]
      exact (hΦint.const_mul K).add ((hΦint.indicator hSm).const_mul C)
    have hpt : ∀ t : ℝ, ‖mel ψ t *
          ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
          ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
            (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ ≤ b t := by
      intro t
      rw [hb, norm_mul, norm_mul, norm_ofReal_cpow_imag _ (div_pos hgR hX) t, mul_one]
      by_cases ht : TMel P.N < |t|
      · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | TMel P.N < |t|} from ht)]
        have hG := (hbG t).trans (hbC t)
        nlinarith [mul_le_mul_of_nonneg_left hG (norm_nonneg (mel ψ t)),
          mul_nonneg hK0 (norm_nonneg (mel ψ t))]
      · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | TMel P.N < |t|} from fun h => ht h),
          mul_zero, add_zero]
        have hG := (hbG t).trans (hK t (not_lt.1 ht))
        nlinarith [mul_le_mul_of_nonneg_left hG (norm_nonneg (mel ψ t))]
    have hfinal : ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ ≤
        (1 / (2 * π)) * (K * mnorm ψ + C * mtail (TMel P.N) ψ) := by
      rw [hcs, norm_mul, hnorm2π]
      refine mul_le_mul_of_nonneg_left ?_ h2π.le
      calc _ ≤ ∫ t : ℝ, ‖mel ψ t *
            ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
            ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
              (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, b t :=
            MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun t => norm_nonneg _) hbint
              (Filter.Eventually.of_forall hpt)
        _ = K * mnorm ψ + C * mtail (TMel P.N) ψ := by
            simp only [hb]
            rw [MeasureTheory.integral_add (hΦint.const_mul K)
              ((hΦint.indicator hSm).const_mul C), MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hSm, hmn, hmt]
    calc _ ≤ _ := hfinal
      _ = _ := by rw [hC]; ring

/-- **L3.5(4a) step (remaining characters, pointwise bound)** (`paper.txt:1840–1853`): for `χ ∈ X₂`
induced by `χ*` mod `r` (`r ∣ m′ ∣ m_AP`, so `r ≤ Q_AP`) and `|t| ≤ T_Mel`: if `r ≤ y₁^{3/5}` then
`χ* ∉ X_heavy(y₁)` gives `|P_{y₁}(χ*,it)| ≤ (ln N)^{−20}|P(y₁)|`; if `r > y₁^{3/5}` then
`r ∉ F_bad` gives `|P_{y₁}(χ*,it)|^{u₀} ≤ θ_ls |P(y₁)|^{u₀}`; removing the `≤ 2 ln N` primes `p ∣ m′`
gives `|Q(χ,it)|^{u₀} ≤ (11/10)θ_ls |P(y₁)|^{u₀}` (we state the constant `2`). -/
theorem lemma_3_5_4a_step_rest_pointwise (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      ∀ χ ∈ X2 P.N y₁ z₀ mAP, ∀ t : ℝ, |t| ≤ TMel P.N →
        ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤ 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
  obtain ⟨x₀, hx4, hx₀⟩ := dyadicPrimes_card_ge hC.pnt
  refine ((lemma_3_5_4a_step_params.and (admissible_y_ge x₀)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hyge⟩, hL⟩ y₁ u₀ z₀ R mAP hA χ hχ t ht
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  haveI : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hy : x₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hu1 : 1 ≤ u₀ := hA.one_le_u₀
  have hu0 : u₀ ≠ 0 := by omega
  have hu0R : (u₀ : ℝ) ≠ 0 := by exact_mod_cast hu0
  obtain ⟨⟨hadm, hω, -, -⟩, hQ, hFb, -, -⟩ := hA
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have huU : Ups P.N / 30 ≤ u₀ := le_trans (le_max_right _ _) hu
  have hu0pos : (0 : ℝ) < u₀ := by linarith
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by have := hL.loglog; linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  -- the primes `P(y₁)`
  have hPlow : exp (log (y₁ : ℝ) / 2) / 6 ≤ ((dyadicPrimes y₁).card : ℝ) := by
    have h1 := hx₀ y₁ hy
    have hly0 : 0 < log (y₁ : ℝ) := by linarith
    have hE : exp (log (y₁ : ℝ) / 2) * exp (log (y₁ : ℝ) / 2) = y₁ := by
      rw [← exp_add, show log (y₁ : ℝ) / 2 + log (y₁ : ℝ) / 2 = log y₁ by ring, exp_log hy0]
    have hE1 : log (y₁ : ℝ) ≤ 2 * exp (log (y₁ : ℝ) / 2) := by
      linarith [add_one_le_exp (log (y₁ : ℝ) / 2)]
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (exp_pos (log (y₁ : ℝ) / 2)).le (sub_nonneg.2 hE1)]
  have hPlow' : exp (17 / 2 * Lambda13 (P.N : ℝ)) / 6 ≤ ((dyadicPrimes y₁).card : ℝ) := by
    have h := exp_le_exp.2 (show 17 / 2 * Lambda13 (P.N : ℝ) ≤ log (y₁ : ℝ) / 2 by linarith)
    linarith
  have hPpos : 0 < ((dyadicPrimes y₁).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hPlow'
  -- the threshold `s`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = exp (-(3 / 5 * Lambda13 (P.N : ℝ)) / u₀) *
      ((dyadicPrimes y₁).card : ℝ) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; positivity
  have hθ : θls P.N = exp (-(3 / 5 * Lambda13 (P.N : ℝ))) := by
    unfold θls L13; congr 1; ring
  have hspow : s ^ u₀ = θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
    rw [hs, mul_pow, ← exp_nat_mul, hθ]
    congr 2
    field_simp
  have hsge : exp (211 / 25 * Lambda13 (P.N : ℝ)) / 6 ≤ s := by
    have hc : -(3 / 50 * Lambda13 (P.N : ℝ)) ≤ -(3 / 5 * Lambda13 (P.N : ℝ)) / u₀ := by
      rw [le_div_iff₀ hu0pos]
      nlinarith [mul_nonneg (sub_nonneg.2 hu10) (by linarith : (0 : ℝ) ≤ Lambda13 (P.N : ℝ))]
    calc exp (211 / 25 * Lambda13 (P.N : ℝ)) / 6
        = exp (-(3 / 50 * Lambda13 (P.N : ℝ))) *
            (exp (17 / 2 * Lambda13 (P.N : ℝ)) / 6) := by
          rw [← mul_div_assoc, ← exp_add]; congr 2; ring
      _ ≤ exp (-(3 / 5 * Lambda13 (P.N : ℝ)) / u₀) * ((dyadicPrimes y₁).card : ℝ) :=
          mul_le_mul (exp_le_exp.2 hc) hPlow' (by positivity) (exp_pos _).le
      _ = s := hs.symm
  -- `u₀ · ω(m_AP) ≤ s / 2`
  have hb0 : (0 : ℝ) ≤ (omega mAP : ℝ) := Nat.cast_nonneg _
  have hub : (u₀ : ℝ) * (omega mAP : ℝ) ≤ s / 2 := by
    have h1 : (u₀ : ℝ) * (omega mAP : ℝ) ≤ log (P.N : ℝ) * (2 * log (P.N : ℝ)) :=
      mul_le_mul hulog hω hb0 (by linarith)
    have h2 : (log (P.N : ℝ)) ^ 2 ≤ exp (Lambda13 (P.N : ℝ)) := by
      calc (log (P.N : ℝ)) ^ 2 ≤ (exp (Lambda13 (P.N : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlogNle 2
        _ = exp (Lambda13 (P.N : ℝ)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h3 : 24 * exp (Lambda13 (P.N : ℝ)) ≤ exp (211 / 25 * Lambda13 (P.N : ℝ)) := by
      have e : exp (211 / 25 * Lambda13 (P.N : ℝ)) =
          exp (Lambda13 (P.N : ℝ)) * exp (186 / 25 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; congr 1; ring
      rw [e]
      have := add_one_le_exp (186 / 25 * Lambda13 (P.N : ℝ))
      nlinarith [mul_le_mul_of_nonneg_left this (exp_pos (Lambda13 (P.N : ℝ))).le,
        mul_le_mul_of_nonneg_left hl (exp_pos (Lambda13 (P.N : ℝ))).le]
    nlinarith [h1, h2, h3, hsge]
  -- the primitive character
  have hX2 : χ ≠ 1 ∧ (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉
      Xheavy P.N y₁ := by
    have hχ' := hχ
    simp only [X2, Finset.mem_filter] at hχ'
    obtain ⟨hall, hn1⟩ := hχ'
    have hne : χ ≠ 1 := by
      have h := hall
      simp only [Xall, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine ⟨hne, fun h => hn1 ?_⟩
    simp only [X1, Finset.mem_filter]
    exact ⟨hall, h⟩
  have hr1 : χ.conductor ≠ 1 := fun h =>
    hX2.1 (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
  have hr0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have h2le : 2 ≤ χ.conductor := by omega
  have hrd : χ.conductor ∣ m' z₀ mAP := DirichletCharacter.conductor_dvd_level χ
  have hrmAP : χ.conductor ∣ mAP := hrd.trans (m'_dvd z₀ mAP)
  have hrle : χ.conductor ≤ QAP y₁ u₀ := (Nat.le_of_dvd hm hrmAP).trans hQ
  have hprim : χ.primitiveCharacter ∈ primChars χ.conductor :=
    mem_primChars.2 χ.primitiveCharacter_isPrimitive
  have htI : t ∈ Set.Icc (-TMel P.N) (TMel P.N) := Set.mem_Icc.2 (abs_le.1 ht)
  have ha : ‖Pchi y₁ χ.primitiveCharacter t‖ ≤ s := by
    by_cases hcase : χ.conductor ≤ ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊
    · -- not heavy
      have hnot := hX2.2
      rw [mem_Xheavy] at hnot
      have h0 : ¬ ∃ t ∈ Set.Icc (-TMel P.N) (TMel P.N),
          (log (P.N : ℝ)) ^ (-(20 : ℝ)) * ((dyadicPrimes y₁).card : ℝ) <
            ‖Pchi y₁ χ.primitiveCharacter t‖ :=
        fun h => hnot ⟨Finset.mem_Icc.2 ⟨h2le, hcase⟩, hprim, h⟩
      push Not at h0
      refine (h0 t htI).trans ?_
      rw [hs]
      refine mul_le_mul_of_nonneg_right ?_ hPpos.le
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < log (P.N : ℝ) by linarith)]
      refine exp_le_exp.2 ?_
      rw [le_div_iff₀ hu0pos]
      linarith only [mul_le_mul_of_nonneg_left huU hll0, hΛ, hL.lam]
    · -- not in `F_bad`
      have hmem : χ.conductor ∈ Finset.Ioc ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (QAP y₁ u₀) :=
        Finset.mem_Ioc.2 ⟨by omega, hrle⟩
      have hnot : χ.conductor ∉ Fbad P.N y₁ u₀ := fun h => hFb _ h hrmAP
      rw [mem_Fbad] at hnot
      have h0 : ¬ ∃ χ' ∈ primChars χ.conductor, ∃ t ∈ Set.Icc (-TMel P.N) (TMel P.N),
          θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ < ‖Pchi y₁ χ' t‖ ^ u₀ :=
        fun h => hnot ⟨hmem, h⟩
      push Not at h0
      have h1 := h0 _ hprim t htI
      rw [← hspow] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hspos.le hu0).1 h1
  have hQle : ‖Qpoly y₁ z₀ mAP χ t‖ ≤ s + (omega mAP : ℝ) :=
    (norm_Qpoly_le_Pchi y₁ z₀ mAP hm χ t).trans (by linarith)
  calc ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤ (s + (omega mAP : ℝ)) ^ u₀ :=
        pow_le_pow_left₀ (norm_nonneg _) hQle u₀
    _ ≤ 2 * s ^ u₀ := pow_add_le u₀ hspos hb0 hub
    _ = 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by rw [hspow]; ring

/-! ### Proof of the `L²` count (`rest_L2`) -/

namespace AP4a

/-- Ordered `k`-tuples of primes with product `n`: at most `k!`. -/
theorem card_tuple_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k n : ℕ) :
    (((Fintype.piFinset fun _ : Fin k => S).filter fun f => ∏ i, f i = n).card) ≤
      k.factorial := by
  classical
  rcases Finset.eq_empty_or_nonempty
      ((Fintype.piFinset fun _ : Fin k => S).filter fun f => ∏ i, f i = n) with h | ⟨f0, hf0⟩
  · rw [h]; simp
  · have hprime : ∀ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
        ∀ p ∈ List.ofFn f, p.Prime := by
      intro f hf p hp
      rw [List.mem_ofFn'] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hS _ (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf).1 i)
    have hperm : ∀ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
        (List.ofFn f).Perm n.primeFactorsList := fun f hf =>
      Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact (Finset.mem_filter.1 hf).2)
        (hprime f hf)
    have hlen : n.primeFactorsList.length = k := by
      have := (hperm f0 hf0).length_eq
      simpa using this.symm
    calc _ ≤ (n.primeFactorsList.permutations.toFinset).card :=
          Finset.card_le_card_of_injOn (fun f => List.ofFn f)
            (fun f hf => by
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations] at hf ⊢
              exact hperm f hf)
            (fun f _ g _ h => List.ofFn_injective h)
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]

/-- Integers in `[1, X]` in a residue class mod `m`: at most `X/m + 1`. -/
theorem card_class_le (m X a : ℕ) (hm : 0 < m) :
    (((Finset.Icc 1 X).filter fun n => n ≡ a [MOD m]).card) ≤ X / m + 1 := by
  classical
  calc _ ≤ (Finset.range (X / m + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / m) (fun n hn => ?_)
          (fun n hn n' hn' h => ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn hn'
          have h' : n / m = n' / m := h
          have e1 : n % m = a % m := hn.2
          have e2 : n' % m = a % m := hn'.2
          calc n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
            _ = m * (n' / m) + n' % m := by rw [h', e1, e2]
            _ = n' := Nat.div_add_mod n' m
    _ = X / m + 1 := Finset.card_range _

/-- The number of pairs of `k`-tuples from `S` with congruent products. -/
theorem card_pairs_le (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (Y : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Y) (k : ℕ) :
    ((((Fintype.piFinset fun _ : Fin k => S) ×ˢ (Fintype.piFinset fun _ : Fin k => S)).filter
        fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card) ≤
      S.card ^ k * (k.factorial * (Y ^ k / m + 1)) := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  have hsplit : ((T ×ˢ T).filter fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card =
      ∑ f ∈ T, (T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m]).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun f _ => (Finset.card_filter _ _).symm
  have hper : ∀ f ∈ T, (T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m]).card ≤
      k.factorial * (Y ^ k / m + 1) := by
    intro f _
    set s := T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m] with hs
    set C := (Finset.Icc 1 (Y ^ k)).filter fun n => n ≡ (∏ i, f i) [MOD m] with hC
    have hmaps : ∀ g ∈ s, (∏ i, g i) ∈ C := by
      intro g hg
      rw [hs, Finset.mem_filter] at hg
      rw [hC, Finset.mem_filter, Finset.mem_Icc]
      have hgi : ∀ i, g i ∈ S := Fintype.mem_piFinset.1 hg.1
      refine ⟨⟨Finset.prod_pos fun i _ => (hS _ (hgi i)).1.pos, ?_⟩, hg.2.symm⟩
      calc ∏ i, g i ≤ ∏ _i : Fin k, Y :=
            Finset.prod_le_prod' fun i _ => (hS _ (hgi i)).2
        _ = Y ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfib : ∀ b ∈ C, (s.filter fun g => ∏ i, g i = b).card ≤ k.factorial := by
      intro b _
      refine le_trans (Finset.card_le_card ?_) (card_tuple_prod_le S (fun p hp => (hS p hp).1) k b)
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      rw [hs, Finset.mem_filter] at hg
      exact ⟨hg.1.1, hg.2⟩
    calc s.card ≤ k.factorial * C.card :=
          Finset.card_le_mul_card_image_of_maps_to hmaps k.factorial hfib
      _ ≤ k.factorial * (Y ^ k / m + 1) :=
          Nat.mul_le_mul_left _ (card_class_le m (Y ^ k) _ hm)
  rw [hsplit]
  calc _ ≤ ∑ _f ∈ T, k.factorial * (Y ^ k / m + 1) := Finset.sum_le_sum hper
    _ = S.card ^ k * (k.factorial * (Y ^ k / m + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, hT, Fintype.card_piFinset_const]

theorem conj_chi {m : ℕ} (χ : DirichletCharacter ℂ m) {B : ZMod m} (hB : IsUnit B) :
    (starRingEnd ℂ) (χ B) = χ B⁻¹ := by
  have h1 : ‖χ B‖ = 1 := by
    have := χ.unit_norm_eq_one hB.unit
    rwa [IsUnit.unit_spec] at this
  have h2 : χ B⁻¹ * χ B = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit B hB, map_one]
  have h3 : χ B ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h5 : χ B * (starRingEnd ℂ) (χ B) = 1 := by
    rw [Complex.mul_conj', h1]; simp
  have h6 : χ B * χ B⁻¹ = 1 := by rw [mul_comm]; exact h2
  exact mul_left_cancel₀ h3 (h5.trans h6.symm)

theorem orth_conj (m : ℕ) [NeZero m] {A B : ZMod m} (hB : IsUnit B) :
    ∑ χ : DirichletCharacter ℂ m, χ A * (starRingEnd ℂ) (χ B) =
      if B = A then (m.totient : ℂ) else 0 := by
  have h : ∀ χ : DirichletCharacter ℂ m, χ A * (starRingEnd ℂ) (χ B) = χ B⁻¹ * χ A :=
    fun χ => by rw [conj_chi χ hB, mul_comm]
  rw [Finset.sum_congr rfl fun χ _ => h χ]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hB A

/-- Mean square of `Q^k` over characters (orthogonality): `∑_χ |Q(χ,it)|^{2k} ≤ φ(m) ·` the number
of pairs of `k`-tuples with congruent products. -/
theorem sum_norm_pow_le (m : ℕ) [NeZero m] (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p ∧ Nat.Coprime p m)
    (k : ℕ) (t : ℝ) (X : Finset (DirichletCharacter ℂ m)) :
    ∑ χ ∈ X, ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) ≤
      (Nat.totient m : ℝ) *
        ((((Fintype.piFinset fun _ : Fin k => S) ×ˢ (Fintype.piFinset fun _ : Fin k => S)).filter
          fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card : ℝ) := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  obtain ⟨w, hw⟩ : ∃ w : (Fin k → ℕ) → ℂ,
      ∀ f, w f = ∏ i, ((f i : ℕ) : ℂ) ^ (-(Complex.I * t)) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ f ∈ T, ‖w f‖ = 1 := by
    intro f hf
    rw [hw, norm_prod]
    exact Finset.prod_eq_one fun i _ =>
      norm_natCast_cpow_imag (f i) (hS _ (Fintype.mem_piFinset.1 hf i)).1 t
  have hQ : ∀ χ : DirichletCharacter ℂ m,
      (∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))) ^ k =
        ∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m) := by
    intro χ
    calc (∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))) ^ k
        = ∏ _i : Fin k, ∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ f ∈ T, ∏ i, χ ((f i : ℕ) : ZMod m) * ((f i : ℕ) : ℂ) ^ (-(Complex.I * t)) :=
          Finset.prod_univ_sum (fun _ => S)
            (fun _ p => χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t)))
      _ = _ := Finset.sum_congr rfl fun f _ => by
          rw [Finset.prod_mul_distrib, hw, Nat.cast_prod, map_prod]
          ring
  have hnorm : ∀ χ : DirichletCharacter ℂ m,
      ((‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) : ℝ) : ℂ) =
        (∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m)) *
          (starRingEnd ℂ) (∑ g ∈ T, w g * χ ((∏ i, g i : ℕ) : ZMod m)) := by
    intro χ
    rw [← hQ χ, Complex.mul_conj', norm_pow]
    push_cast
    ring
  have hunit : ∀ g ∈ T, IsUnit (((∏ i, g i : ℕ) : ℕ) : ZMod m) := by
    intro g hg
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.prod_left fun i _ => (hS _ (Fintype.mem_piFinset.1 hg i)).2
  have hnn : ∀ χ : DirichletCharacter ℂ m,
      0 ≤ ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) :=
    fun χ => by positivity
  set Z : ℂ := ∑ χ : DirichletCharacter ℂ m, (∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m)) *
    (starRingEnd ℂ) (∑ g ∈ T, w g * χ ((∏ i, g i : ℕ) : ZMod m)) with hZdef
  have hZ1 : ∑ χ : DirichletCharacter ℂ m,
      ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) = ‖Z‖ := by
    have : ((∑ χ : DirichletCharacter ℂ m,
        ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) : ℝ) : ℂ) = Z := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun χ _ => hnorm χ
    rw [← this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun χ _ => hnn χ)]
  have hZ2 : Z = ∑ f ∈ T, ∑ g ∈ T, (w f * (starRingEnd ℂ) (w g)) *
      (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0) := by
    calc Z = ∑ χ : DirichletCharacter ℂ m, ∑ f ∈ T, ∑ g ∈ T,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul]
          ring
      _ = ∑ f ∈ T, ∑ χ : DirichletCharacter ℂ m, ∑ g ∈ T,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) :=
          Finset.sum_comm
      _ = ∑ f ∈ T, ∑ g ∈ T, ∑ χ : DirichletCharacter ℂ m,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g hg => ?_
          rw [← Finset.mul_sum, orth_conj m (hunit g hg)]
  have hterm : ∀ f ∈ T, ∀ g ∈ T, ‖(w f * (starRingEnd ℂ) (w g)) *
      (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ =
      if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℝ) else 0 := by
    intro f hf g hg
    split_ifs with hc
    · rw [norm_mul, norm_mul, RCLike.norm_conj, hw1 f hf, hw1 g hg]
      simp
    · simp
  have hiff : ∀ f g : Fin k → ℕ, (((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m)) ↔
      (∏ i, f i) ≡ (∏ i, g i) [MOD m] := fun f g => by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  calc ∑ χ ∈ X, ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k)
      ≤ ∑ χ : DirichletCharacter ℂ m,
          ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) :=
        Finset.sum_le_univ_sum_of_nonneg hnn
    _ = ‖Z‖ := hZ1
    _ ≤ ∑ f ∈ T, ‖∑ g ∈ T, (w f * (starRingEnd ℂ) (w g)) *
          (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ := by
        rw [hZ2]; exact norm_sum_le _ _
    _ ≤ ∑ f ∈ T, ∑ g ∈ T, ‖(w f * (starRingEnd ℂ) (w g)) *
          (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ :=
        Finset.sum_le_sum fun f _ => norm_sum_le _ _
    _ = ∑ f ∈ T, ∑ g ∈ T,
          (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℝ) else 0) :=
        Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => hterm f hf g hg
    _ = _ := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        by_cases hc : (∏ i, f i) ≡ (∏ i, g i) [MOD m]
        · rw [if_pos ((hiff f g).2 hc)]
          simp [hc]
        · rw [if_neg (mt (hiff f g).1 hc)]
          simp [hc]

end AP4a

/-- **L3.5(4a) step (remaining characters, `L²` count)** (`paper.txt:1855–1880`): orthogonality
`φ(m′)^{-1}∑_χ |Q(χ,it)|^{2u₀} ≤ ∑_{n₁} c₁(n₁) ∑_{n₂ ≡ n₁ (m′)} c₁(n₂)`, and for fixed `n₁` and
`(p_{k+1},…,p_{u₀})` the prefix `p₁⋯p_k ≤ y₁^k` lies in one residue class mod `m′`
(`k = ⌈ln m′/ln(y₁/2)⌉ ≤ u₀`, `m′ < y₁^{u₀/2}`), at most `2y₁^k/m′` integers with `≤ k!`
representations each: `∑_{χ ∈ X} |Q(χ,it)|^{2u₀} ≤ φ(m′) · 2(3u₀ ln y₁)^{u₀}|P(y₁)|^{2u₀}/m′`
for any set `X` of characters mod `m′`. -/
theorem lemma_3_5_4a_step_rest_L2 (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      ∀ (X : Finset (DirichletCharacter ℂ (m' z₀ mAP))) (t : ℝ),
        ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) ≤
          Nat.totient (m' z₀ mAP) *
            (2 * (3 * u₀ * log y₁) ^ u₀ * ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) / m' z₀ mAP) := by
  obtain ⟨x₀, hx4, hx₀⟩ := dyadicPrimes_card_ge hC.pnt
  refine (lemma_3_5_4a_step_params.and (admissible_y_ge x₀)).mono
    fun P _ h y₁ u₀ z₀ R mAP hA X t => ?_
  obtain ⟨hpar, hyge⟩ := h
  obtain ⟨hm, -, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hy : x₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  haveI : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hy4 : (4 : ℝ) ≤ y₁ := le_trans hx4 hy
  have hy1 : 1 ≤ y₁ := by
    have : (1 : ℝ) ≤ y₁ := by linarith
    exact_mod_cast this
  have hL : 0 < log (y₁ : ℝ) := log_pos (by linarith)
  have hSP : ∀ p ∈ redPrimes y₁ (m' z₀ mAP), p.Prime ∧ p ≤ y₁ := fun p hp => by
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
    have := Weight.mem_primes.1 h1
    exact ⟨this.1, this.2.2⟩
  have hScop : ∀ p ∈ redPrimes y₁ (m' z₀ mAP), 0 < p ∧ Nat.Coprime p (m' z₀ mAP) :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have hpp := (Weight.mem_primes.1 h1).1
      exact ⟨hpp.pos, (Nat.Prime.coprime_iff_not_dvd hpp).2 h2⟩
  have step1 := sum_norm_pow_le (m' z₀ mAP) (redPrimes y₁ (m' z₀ mAP)) hScop u₀ t X
  have step2 := card_pairs_le (m' z₀ mAP) hm' (redPrimes y₁ (m' z₀ mAP)) y₁ hSP u₀
  have hmY : m' z₀ mAP ≤ y₁ ^ u₀ :=
    (Nat.div_le_self _ _).trans (hA.2.1.trans (QAP_le_pow u₀ hy1))
  have hmm0 : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'
  have hcard : ((((Fintype.piFinset fun _ : Fin u₀ => redPrimes y₁ (m' z₀ mAP)) ×ˢ
        (Fintype.piFinset fun _ : Fin u₀ => redPrimes y₁ (m' z₀ mAP))).filter
        fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m' z₀ mAP]).card : ℝ) ≤
      ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ u₀ *
        ((u₀.factorial : ℝ) * (((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) + 1)) := by
    exact_mod_cast step2
  have hdiv : ((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) + 1 ≤ 2 * ((y₁ : ℝ) ^ u₀ / m' z₀ mAP) := by
    have a1 : ((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) ≤ ((y₁ ^ u₀ : ℕ) : ℝ) / (m' z₀ mAP : ℝ) :=
      Nat.cast_div_le
    have a2 : 1 ≤ ((y₁ ^ u₀ : ℕ) : ℝ) / (m' z₀ mAP : ℝ) :=
      (one_le_div hmm0).2 (by exact_mod_cast hmY)
    push_cast at a1 a2
    linarith
  have hyle : (y₁ : ℝ) ≤ 3 * log y₁ * ((dyadicPrimes y₁).card : ℝ) := by
    have h1 := hx₀ y₁ hy
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * log y₁)).1 h1
    linarith
  have hY : (y₁ : ℝ) ^ u₀ ≤ (3 * log y₁ * ((dyadicPrimes y₁).card : ℝ)) ^ u₀ :=
    pow_le_pow_left₀ (by positivity) hyle u₀
  have hfac : (u₀.factorial : ℝ) ≤ (u₀ : ℝ) ^ u₀ := by
    exact_mod_cast Nat.factorial_le_pow u₀
  have hs : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hφ : (0 : ℝ) ≤ Nat.totient (m' z₀ mAP) := by positivity
  calc ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀)
      ≤ (Nat.totient (m' z₀ mAP) : ℝ) * ((((Fintype.piFinset fun _ : Fin u₀ =>
          redPrimes y₁ (m' z₀ mAP)) ×ˢ (Fintype.piFinset fun _ : Fin u₀ =>
          redPrimes y₁ (m' z₀ mAP))).filter
          fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m' z₀ mAP]).card : ℝ) := step1
    _ ≤ (Nat.totient (m' z₀ mAP) : ℝ) * (((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ u₀ *
          ((u₀.factorial : ℝ) * (2 * ((y₁ : ℝ) ^ u₀ / m' z₀ mAP)))) := by
        refine mul_le_mul_of_nonneg_left (hcard.trans ?_) hφ
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ (Nat.totient (m' z₀ mAP) : ℝ) * (((dyadicPrimes y₁).card : ℝ) ^ u₀ *
          ((u₀ : ℝ) ^ u₀ * (2 * ((3 * log y₁ * ((dyadicPrimes y₁).card : ℝ)) ^ u₀ /
            m' z₀ mAP)))) := by
        gcongr
    _ = _ := by ring

/-! ### Helpers for `rest_numeric` -/

namespace AP4a

theorem exp_ten_ge : (12800 : ℝ) ≤ exp 10 := by
  have h : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (12800 : ℝ) ≤ 2.7 ^ 10 := by norm_num
    _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) exp_one_ge 10

theorem exp_18_ge : (26700000 : ℝ) ≤ exp 18 := by
  have h : exp 18 = exp 1 ^ 18 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (26700000 : ℝ) ≤ 2.7 ^ 18 := by norm_num
    _ ≤ exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) exp_one_ge 18

/-- `(1 + s) e^{−s/10} ≤ e^{−s/20}` for `s ≥ 1000`. -/
theorem tail_exp_bound {s : ℝ} (hs : 1000 ≤ s) : (1 + s) * exp (-s / 10) ≤ exp (-s / 20) := by
  have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ s / 20 by linarith)
  have h1 : 1 + s ≤ exp (s / 20) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (by linarith : (0 : ℝ) ≤ s - 760)]
  calc (1 + s) * exp (-s / 10) ≤ exp (s / 20) * exp (-s / 10) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-s / 20) := by rw [← exp_add]; congr 1; ring

/-- `|P(y₁)|^n ≤ y₁^n · C` whenever `Z_P(y₁)^n ≤ C` (as `|P(y₁)| ≤ y₁ Z_P(y₁)`). -/
theorem card_pow_le {y₁ u₀ : ℕ} (hy0 : 0 < (y₁ : ℝ)) {C : ℝ}
    (hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ C) :
    ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤ (y₁ : ℝ) ^ (4 * u₀ - 1) * C := by
  have hPc : ((dyadicPrimes y₁).card : ℝ) ≤ y₁ * ZP y₁ := by
    have hq : ∀ q ∈ dyadicPrimes y₁, (1 : ℝ) ≤ y₁ * (1 / (q : ℝ)) := by
      intro q hq
      obtain ⟨hqp, -, hqy⟩ := Weight.mem_primes.1 hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have : (q : ℝ) ≤ y₁ := by exact_mod_cast hqy
      rw [mul_one_div, le_div_iff₀ hq0]; linarith
    calc ((dyadicPrimes y₁).card : ℝ) = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ dyadicPrimes y₁, (y₁ : ℝ) * (1 / (q : ℝ)) := Finset.sum_le_sum hq
      _ = y₁ * ZP y₁ := by rw [← Finset.mul_sum]; rfl
  calc _ ≤ ((y₁ : ℝ) * ZP y₁) ^ (4 * u₀ - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _
    _ = (y₁ : ℝ) ^ (4 * u₀ - 1) * ZP y₁ ^ (4 * u₀ - 1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hZn (pow_nonneg hy0.le _)

/-- `|X₂| ≤ φ(m′)`. -/
theorem card_X2_le (N : ℝ) (y₁ z₀ mAP : ℕ) (hm : 0 < mAP) :
    ((X2 N y₁ z₀ mAP).card : ℝ) ≤ Nat.totient (m' z₀ mAP) := by
  classical
  haveI : NeZero (m' z₀ mAP) := ⟨(m'_pos hm).ne'⟩
  have h1 : (X2 N y₁ z₀ mAP).card ≤ Fintype.card (DirichletCharacter ℂ (m' z₀ mAP)) :=
    Finset.card_le_univ _
  have h2 : Fintype.card (DirichletCharacter ℂ (m' z₀ mAP)) = Nat.totient (m' z₀ mAP) := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (m' z₀ mAP)
  exact_mod_cast h1.trans h2.le

/-- First numerical core of `rest_numeric` (the `‖ψ̂‖₁ K` term), in log-space form. -/
theorem rest_num1 {Λ a u ly κ Cq sq : ℝ} (hΛ : 10 ^ 4 ≤ Λ) (ha : a ≤ Λ / 10 ^ 5) (ha1 : 1 ≤ a)
    (hu : u ≤ Λ / 400) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hCq : Cq ≤ exp (Λ / 4)) (hCq0 : 0 ≤ Cq) (hsq : sq ≤ u) (hsq0 : 0 ≤ sq) :
    (1 / (2 * π)) * (120 + 120 * a) * 40 * exp (-(3 / 5 * Λ)) * Cq * sq * exp (4 * u * ly) ≤
      (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) := by
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 1 / (2 * π) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA0 : 0 ≤ 120 + 120 * a := by linarith
  have hc : (1 / (2 * π)) * (120 + 120 * a) * 40 ≤ 800 * exp a := by
    have h2 : (1 + a) ≤ exp a := by linarith [add_one_le_exp a]
    calc (1 / (2 * π)) * (120 + 120 * a) * 40 ≤ (1 / 6) * (120 + 120 * a) * 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA0) (by norm_num)
      _ = 800 * (1 + a) := by ring
      _ ≤ 800 * exp a := by linarith
  have hsq' : sq ≤ exp (Λ / 400) :=
    hsq.trans (hu.trans (by linarith [add_one_le_exp (Λ / 400)]))
  have s1 := mul_le_mul_of_nonneg_right hc (exp_pos (-(3 / 5 * Λ))).le
  have s2 := mul_le_mul s1 hCq hCq0 (by positivity)
  have s3 := mul_le_mul s2 hsq' hsq0 (by positivity)
  have s4 := mul_le_mul_of_nonneg_right s3 (exp_pos (4 * u * ly)).le
  have hX : 800 * exp a * exp (-(3 / 5 * Λ)) * exp (Λ / 4) * exp (Λ / 400) * exp (4 * u * ly) =
      800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) := by
    simp only [exp_add]; ring
  have hu0 : 0 ≤ u := le_trans hsq0 hsq
  have huκ : u * κ ≤ Λ / 800 := by
    calc u * κ ≤ (Λ / 400) * (1 / 2) := mul_le_mul hu hκ hκ0 (by linarith)
      _ = Λ / 800 := by ring
  have hZ : (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) =
      (1 / 16) * exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := by
    simp only [exp_add]; ring
  have hkey : 12800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) ≤
      exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := by
    calc 12800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly)
        ≤ exp 10 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) :=
          mul_le_mul_of_nonneg_right exp_ten_ge (exp_pos _).le
      _ = exp (10 + (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly)) := (exp_add _ _).symm
      _ ≤ exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := exp_le_exp.2 (by nlinarith [huκ])
  calc (1 / (2 * π)) * (120 + 120 * a) * 40 * exp (-(3 / 5 * Λ)) * Cq * sq * exp (4 * u * ly)
      ≤ 800 * exp a * exp (-(3 / 5 * Λ)) * exp (Λ / 4) * exp (Λ / 400) * exp (4 * u * ly) := s4
    _ = 800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) := hX
    _ ≤ (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) := by
        rw [hZ]; linarith [hkey]

/-- Second numerical core of `rest_numeric` (the tail `|t| > T_Mel` term). -/
theorem rest_num2 {Λ a u ly lnN s sq : ℝ} (hΛ : 10 ^ 4 ≤ Λ) (ha : a ≤ Λ / 10 ^ 5)
    (hu : u ≤ Λ / 400) (hsq : sq ≤ u) (hsq0 : 0 ≤ sq)
    (hq : 4 * u * ly ≤ lnN / 2) (hlnN : lnN ≤ exp (Λ / 10 ^ 6))
    (hs : exp (7 / 20 * Λ) ≤ s) :
    (1 / (2 * π)) * 10 * sq * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * ((1 + s) * exp (-s / 10))) ≤ (1 / 8) * exp (-27 * a) := by
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 1 / (2 * π) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hE2 : 1 + 7 / 20 * Λ ≤ exp (7 / 20 * Λ) := by linarith [add_one_le_exp (7 / 20 * Λ)]
  have hs1000 : 1000 ≤ s := by linarith
  have htl := tail_exp_bound hs1000
  have hE12 : 3000 * exp (Λ / 10 ^ 6) ≤ exp (7 / 20 * Λ) := by
    have e : exp (7 / 20 * Λ) = exp ((7 / 20 - 1 / 10 ^ 6) * Λ) * exp (Λ / 10 ^ 6) := by
      rw [← exp_add]; congr 1; ring
    have h2 : 1 + (7 / 20 - 1 / 10 ^ 6) * Λ ≤ exp ((7 / 20 - 1 / 10 ^ 6) * Λ) := by
      linarith [add_one_le_exp ((7 / 20 - 1 / 10 ^ 6) * Λ)]
    have h3 : (3000 : ℝ) ≤ exp ((7 / 20 - 1 / 10 ^ 6) * Λ) := by linarith
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
  have hq2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 20 * Λ by linarith)
  have hΛ2 : 10 ^ 4 * Λ ≤ Λ ^ 2 := by nlinarith
  have hkey : 18 + Λ / 400 + 4 * u * ly + 57 * a - s / 20 ≤ 0 := by
    nlinarith [hq, hlnN, hE12, hs, hq2, hΛ2, ha, hΛ]
  have hsq' : sq ≤ exp (Λ / 400) :=
    hsq.trans (hu.trans (by linarith [add_one_le_exp (Λ / 400)]))
  have hB : 0 ≤ 10 ^ 6 * (2 * exp (30 * a)) := by positivity
  have step1 : (1 / (2 * π)) * 10 * sq * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * ((1 + s) * exp (-s / 10))) ≤
      (1 / 6) * 10 * exp (Λ / 400) * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * exp (-s / 20)) := by
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left htl hB)
      (mul_nonneg hB (mul_nonneg (by linarith) (exp_pos _).le)) (by positivity)
    refine mul_le_mul ?_ le_rfl (exp_pos _).le (by positivity)
    refine mul_le_mul ?_ hsq' hsq0 (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have step2 : (1 / 6) * 10 * exp (Λ / 400) * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * exp (-s / 20)) =
      (10 ^ 7 / 3) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) := by
    simp only [exp_add]; ring
  have step3 : (8 * (10 ^ 7 / 3 : ℝ)) *
      exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) ≤ 1 := by
    calc (8 * (10 ^ 7 / 3 : ℝ)) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a)
        ≤ exp 18 * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) :=
          mul_le_mul_of_nonneg_right (by norm_num; linarith [exp_18_ge]) (exp_pos _).le
      _ = exp (18 + (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a)) := (exp_add _ _).symm
      _ ≤ 1 := by rw [exp_le_one_iff]; linarith [hkey]
  have hW : exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) =
      exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) * exp (-27 * a) := by
    rw [← exp_add]; congr 1; ring
  have h5 := mul_le_mul_of_nonneg_right step3 (exp_pos (-27 * a)).le
  calc _ ≤ _ := step1
    _ = (10 ^ 7 / 3) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) := step2
    _ ≤ (1 / 8) * exp (-27 * a) := by rw [hW]; nlinarith [h5]

end AP4a

/-- **L3.5(4a) step (remaining characters, numerics)** (`paper.txt:1810–1836`, `1893–1899`):
with `‖ψ̂±‖₁ ≤ 120 + 4 ln(1/η₁) ≤ 130(ln ln N)²` and the tail bound of Lemma 3.1(2)
(`T_Mel ≥ 2000/σ`, `σ = η₁δ₁/2 ≥ L_N(1/3,−0.21)`, `exp(−√(σT_Mel)/10) ≪ N^{−100}`), the bound
`y₁|P(y₁)|^{4u₀−1}/(X₀(4u₀)! ν(z₀)) ≤ L_N(1/3, 0.005)` from part (3), `δ₁ ≥ L_N(1/3,−1/5)`,
`θ_ls = L_N(1/3,−3/5)`, `(3u₀ ln y₁)^{u₀} ≤ L_N(1/3, 0.25)`, `φ(m′) ≤ m′`,
`(2R+1) ≥ H/(g m′)`: the two terms of `step_rest_mellin` with `K = restK` are at most
`¼e^{−27(ln ln N)²} ν(z₀) D` (the first is `≤ L_N(1/3,−0.14) ν D`, the tail `≤ N^{−50} ν D`). -/
theorem lemma_3_5_4a_step_rest_numeric (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP +
            (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
              ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
  refine ((lemma_3_5_4a_step_params.and (lemma_3_5_3_sandwich hC.pnt)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hu1 := hA.one_le_u₀
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hBy, hyQ, hu, -, h4u, h8⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hu0pos : (0 : ℝ) < u₀ := by linarith
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) ≤ log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hone := one_le_llN_sq hL
  have hlnN : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 10 ^ 6) :=
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log hL0).symm
      _ ≤ _ := exp_le_exp.2 hllΛ
  have h4u' : 4 * (u₀ : ℝ) ≤ 24 / 25 * Ups (P.N : ℝ) := by
    have e : (0.96 : ℝ) = 24 / 25 := by norm_num
    rw [e] at h4u; exact h4u
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith
  have hκ := Params.κ0_bounds
  have hκ0 : 0 ≤ κ0 := by
    have e : (0.3465 : ℝ) = 693 / 2000 := by norm_num
    have := hκ.1; rw [e] at this; linarith
  have hκhalf : κ0 ≤ 1 / 2 := by
    have e : (0.3466 : ℝ) = 1733 / 5000 := by norm_num
    have := hκ.2; rw [e] at this; linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 hu0pos
  have hsqrt : sqrt (u₀ : ℝ) ≤ u₀ := Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
  -- `4 u₀ ln y₁ ≤ ln N / 2`
  obtain ⟨hr1, -, -, -, hlQ0, -, hup⟩ := Params.logQ0_bounds hP (by linarith [hL.U]) hL.pow
  have hyQ' : (y₁ : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  have hlyQ : log (y₁ : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log hy0 hyQ'
  have hq : 4 * (u₀ : ℝ) * log (y₁ : ℝ) ≤ log (P.N : ℝ) / 2 := by
    have h1 : 4 * (u₀ : ℝ) * log (y₁ : ℝ) ≤ 24 / 25 * Ups (P.N : ℝ) * log (P.Q0 : ℝ) :=
      mul_le_mul h4u' hlyQ hly0 (by linarith)
    have h2 : (3 * Ups (P.N : ℝ) - 3) * log (P.Q0 : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
      mul_le_mul_of_nonneg_right hr1 hlQ0
    have h3 := mul_nonneg (show (0 : ℝ) ≤ 27 / 50 * Ups (P.N : ℝ) - 3 / 2 by linarith) hlQ0
    linarith only [h1, h2, h3, hup]
  -- `θ_ls` and `(3 u₀ ln y₁)^{u₀}`
  have hθ : θls P.N = exp (-(3 / 5 * Lambda13 (P.N : ℝ))) := by
    unfold θls L13; congr 1; ring
  have hCq : (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ ≤ exp (Lambda13 (P.N : ℝ) / 4) := by
    have h8' : (8 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ ≤ exp (Lambda13 (P.N : ℝ) / 4) := by
      refine h8.trans (le_of_eq ?_)
      unfold L13; congr 1; ring
    refine le_trans (pow_le_pow_left₀ ?_ ?_ u₀) h8'
    · exact mul_nonneg (mul_nonneg (by norm_num) hu0pos.le) hly0
    · linarith only [mul_nonneg hu0pos.le hly0]
  have hCq0 : 0 ≤ (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0pos.le) hly0) _
  -- the tuple count
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hB0 : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀ :=
    mul_nonneg (mul_nonneg hφpos.le hFpos.le) hν0
  have hcardPn := card_pow_le (u₀ := u₀) hy0 hZn
  have hy4 : (y₁ : ℝ) ^ (4 * u₀) = y₁ * (y₁ : ℝ) ^ (4 * u₀ - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hyexp : (y₁ : ℝ) ^ (4 * u₀) = exp (4 * (u₀ : ℝ) * log (y₁ : ℝ)) := by
    have h := exp_nat_mul (log (y₁ : ℝ)) (4 * u₀)
    rw [exp_log hy0] at h
    rw [← h]; congr 1; push_cast <;> ring
  -- `H` and `D`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hHgm : H mAP R ≤ (g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1) := by
    rw [hHg]; linarith only [mul_nonneg hgR.le hm'R.le]
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hHW : (1 / 2) * exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 - Lambda13 (P.N : ℝ) / 5) ≤
      H mAP R := by
    have e1 : exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 - Lambda13 (P.N : ℝ) / 5) =
        exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2) *
          exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right hz1 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    have h2 := mul_le_mul_of_nonneg_right hX2 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    have h3 : X0 z₀ R mAP * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R := hlo
    rw [e1]
    linarith only [h1, h2, h3]
  -- the Gevrey cutoff `ψ`
  have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
    obtain ⟨hc1, hc2, -⟩ := hψ
    rcases hψψ with h | h
    · rw [h]; exact hc1
    · rw [h]; exact hc2
  obtain ⟨-, -, -, -, -, hnorm, htail⟩ := hcom
  have hlogη : log (1 / η1 P) = 30 * P.llN ^ 2 := by
    unfold η1
    rw [one_div, ← exp_neg, log_exp]; ring
  have hmn : mnorm ψ ≤ 120 + 4 * (30 * P.llN ^ 2) := by
    have h : mnorm ψ ≤ 120 + 4 * log (1 / η1 P) := hnorm
    rw [hlogη] at h; exact h
  have hδlow : exp (-(Lambda13 (P.N : ℝ)) / 5) ≤ δ1 z₀ R mAP := by
    unfold δ1
    rw [le_div_iff₀ hX]
    have e : L13 P.N (-1 / 5) = exp (-(Lambda13 (P.N : ℝ)) / 5) := by
      unfold L13; congr 1; ring
    rw [← e]; linarith
  have hσpos : 0 < η1 P * δ1 z₀ R mAP / 2 := by
    have : 0 < η1 P := exp_pos _
    exact div_pos (mul_pos this hδ0) (by norm_num)
  have hσ2 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) ≤ 2 * (η1 P * δ1 z₀ R mAP / 2) := by
    have h1 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) =
        exp (-30 * P.llN ^ 2) * exp (-(Lambda13 (P.N : ℝ)) / 5) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]
    have : exp (-30 * P.llN ^ 2) * exp (-(Lambda13 (P.N : ℝ)) / 5) ≤ η1 P * δ1 z₀ R mAP :=
      mul_le_mul_of_nonneg_left hδlow (exp_pos _).le
    linarith
  have hT : TMel P.N = exp (Lambda13 (P.N : ℝ)) := by
    unfold TMel L13; congr 1; ring
  have hστ : exp (7 / 10 * Lambda13 (P.N : ℝ)) ≤ η1 P * δ1 z₀ R mAP / 2 * TMel P.N := by
    have hx : 2 * exp (7 / 10 * Lambda13 (P.N : ℝ)) ≤
        exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) := by
      have e1 : exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) =
          exp (7 / 10 * Lambda13 (P.N : ℝ)) * exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have e2 : 2 ≤ exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2) := by
        have := add_one_le_exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2)
        linarith
      rw [e1]
      linarith only [mul_le_mul_of_nonneg_left e2 (exp_pos (7 / 10 * Lambda13 (P.N : ℝ))).le]
    have hm1 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) * exp (Lambda13 (P.N : ℝ)) =
        exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) := by
      rw [← exp_add]; congr 1; ring
    have hm2 := mul_le_mul_of_nonneg_right hσ2 (exp_pos (Lambda13 (P.N : ℝ))).le
    rw [hT]
    linarith only [hx, hm1, hm2, exp_pos (7 / 10 * Lambda13 (P.N : ℝ))]
  have hT2000 : 2000 / (η1 P * δ1 z₀ R mAP / 2) ≤ TMel P.N := by
    rw [div_le_iff₀ hσpos]
    have := add_one_le_exp (7 / 10 * Lambda13 (P.N : ℝ))
    linarith [hστ]
  have htl := htail (TMel P.N) hT2000
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sqrt (η1 P * δ1 z₀ R mAP / 2 * TMel P.N) := ⟨_, rfl⟩
  rw [← hs] at htl
  have hs_ge : exp (7 / 20 * Lambda13 (P.N : ℝ)) ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le ?_
    have : (exp (7 / 20 * Lambda13 (P.N : ℝ))) ^ 2 = exp (7 / 10 * Lambda13 (P.N : ℝ)) := by
      rw [sq, ← exp_add]; congr 1; ring
    rw [this]; exact hστ
  have h1η : η1 P * exp (30 * P.llN ^ 2) = 1 := by
    unfold η1; rw [← exp_add, show -30 * P.llN ^ 2 + 30 * P.llN ^ 2 = 0 by ring, exp_zero]
  have hdσ : (10 : ℝ) ^ 6 * δ1 z₀ R mAP / (η1 P * δ1 z₀ R mAP / 2) =
      10 ^ 6 * (2 * exp (30 * P.llN ^ 2)) := by
    rw [div_eq_iff hσpos.ne']
    calc (10 : ℝ) ^ 6 * δ1 z₀ R mAP
        = 10 ^ 6 * δ1 z₀ R mAP * (η1 P * exp (30 * P.llN ^ 2)) := by rw [h1η, mul_one]
      _ = _ := by ring
  have hmt : mtail (TMel P.N) ψ ≤
      10 ^ 6 * (2 * exp (30 * P.llN ^ 2)) * ((1 + s) * exp (-s / 10)) := by
    have h : mtail (TMel P.N) ψ ≤ 10 ^ 6 * δ1 z₀ R mAP / (η1 P * δ1 z₀ R mAP / 2) * (1 + s) *
        exp (-s / 10) := htl
    rw [hdσ] at h
    linarith
  have htail0 : 0 ≤ mtail (TMel P.N) ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have h2π : (0 : ℝ) < 1 / (2 * π) := by positivity
  have hecap : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  -- `T₁`
  have hT1 : (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP ≤
      (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have hpowP : ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * ((dyadicPrimes y₁).card : ℝ) ^ u₀ *
        ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) = ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hrestK : restK P y₁ u₀ z₀ mAP = ((y₁ : ℝ) / g z₀ mAP) *
        (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
        ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold restK
      rw [← hpowP, hθ]
      ring
    have hrest0 : 0 ≤ restK P y₁ u₀ z₀ mAP := by
      rw [hrestK]; positivity
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * 40 *
        exp (-(3 / 5 * Lambda13 (P.N : ℝ))) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) := ⟨_, rfl⟩
    have hQle : Q ≤ (1 / 8) * exp (-27 * P.llN ^ 2) *
        ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1)) := by
      have h := rest_num1 (Λ := Lambda13 (P.N : ℝ)) (a := P.llN ^ 2) (u := (u₀ : ℝ))
        (ly := log (y₁ : ℝ)) (κ := κ0) (Cq := (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀)
        (sq := sqrt (u₀ : ℝ)) hl hll2 hone hu0Λ hκ0 hκhalf hCq hCq0 hsqrt hs0.le
      rw [← hyexp] at h
      rw [hQ]
      have h4 := mul_le_mul_of_nonneg_left hHW hecap
      have h5 := mul_le_mul_of_nonneg_left hHgm hecap
      linarith only [h, h4, h5]
    calc (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP
        ≤ (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * restK P y₁ u₀ z₀ mAP := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h2π.le) hrest0
          linarith
      _ = (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * (((y₁ : ℝ) / g z₀ mAP) *
          (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
          ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) := by rw [hrestK]
      _ ≤ (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * (((y₁ : ℝ) / g z₀ mAP) *
          (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
          ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
            nu z₀ y₁ u₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hcardPn (by positivity)
      _ = Q * (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
            ((g z₀ mAP : ℝ)⁻¹ * (m' z₀ mAP : ℝ)⁻¹)) := by
          rw [hQ, hy4]; ring
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2) *
            ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1))) *
          (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
            ((g z₀ mAP : ℝ)⁻¹ * (m' z₀ mAP : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right hQle
            (mul_nonneg hB0 (mul_nonneg (inv_nonneg.2 hgR.le) (inv_nonneg.2 hm'R.le)))
      _ = (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
          rw [hDd]
          have hg0 : (g z₀ mAP : ℝ) ≠ 0 := hgR.ne'
          have hm0 : (m' z₀ mAP : ℝ) ≠ 0 := hm'R.ne'
          field_simp
  -- `T₂`
  have hT2 : (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ ≤
        (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have hX2c := card_X2_le P.N y₁ z₀ mAP hm
    have hQ2 := rest_num2 (Λ := Lambda13 (P.N : ℝ)) (a := P.llN ^ 2) (u := (u₀ : ℝ))
      (ly := log (y₁ : ℝ)) (lnN := log (P.N : ℝ)) (s := s) (sq := sqrt (u₀ : ℝ))
      hl hll2 hu0Λ hsqrt hs0.le hq hlnN hs_ge
    rw [← hyexp] at hQ2
    -- `Q₂ := (1/2π)·10·√u₀·y₁^{4u₀}·mtail ≤ ⅛ e^{−27a}`
    have hQ2' : (1 / (2 * π)) * 10 * sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) *
        mtail (TMel P.N) ψ ≤ (1 / 8) * exp (-27 * P.llN ^ 2) := by
      refine le_trans ?_ hQ2
      exact mul_le_mul_of_nonneg_left hmt (by positivity)
    have hGinv : (g z₀ mAP : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    have hGinv0 : 0 ≤ (g z₀ mAP : ℝ)⁻¹ := inv_nonneg.2 hgR.le
    have hR1 : (1 : ℝ) ≤ 2 * R + 1 := by linarith
    calc (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ
        ≤ (1 / (2 * π)) * (Nat.totient (m' z₀ mAP) : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
          ((y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
            nu z₀ y₁ u₀)) * mtail (TMel P.N) ψ := by
          refine mul_le_mul_of_nonneg_right ?_ htail0
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX2c h2π.le) (by positivity)) hcardPn
            (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = ((1 / (2 * π)) * 10 * sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) * mtail (TMel P.N) ψ) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
              (g z₀ mAP : ℝ)⁻¹) := by
          rw [hy4]; ring
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2)) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) * 1) :=
          mul_le_mul hQ2' (mul_le_mul_of_nonneg_left hGinv hB0) (mul_nonneg hB0 hGinv0)
            (by positivity)
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2)) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
              (2 * R + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 hB0) (by positivity)
      _ = (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
          rw [hDd]; ring
  linarith [hT1, hT2]

/-- **L3.5(4a) step (remaining characters)** (`paper.txt:1783–1844`): Mellin inversion
(Lemma 3.1(2)), the tail `|t| > T_Mel`, the pointwise bound `|C₁,m′(χ, it)| ≤ θ_ls|P(y₁)|^{u₀}`
(off `X_heavy` and `F_bad`), the `L²` count of `k`-fold prime products in a residue class, and
part (3) give `|∑_{χ ∈ X₂} χ̄(z₀′)S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ L_N(1/3,−0.14) ν(z₀) ≤
¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_rest (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ / D u₀ z₀ R mAP ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((lemma_3_5_4a_step_params.and lemma_3_5_4a_step_rest_mellin).and
    ((lemma_3_5_4a_step_rest_pointwise hC).and ((lemma_3_5_4a_step_rest_L2 hC).and
      (lemma_3_5_4a_step_rest_numeric hC)))).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ => ?_
  obtain ⟨⟨hpar, hmel⟩, hpt, hL2, hnum⟩ := h
  obtain ⟨hm, -, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hu := hA.one_le_u₀
  have hB : 0 ≤ 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
    unfold θls L13; positivity
  have hK := hmel y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ (restK P y₁ u₀ z₀ mAP) (fun t ht => by
    unfold restK
    exact sum_tbound hu hg (X2 P.N y₁ z₀ mAP) t _ hB
      (fun χ hχ => hpt y₁ u₀ z₀ R mAP hA χ hχ t ht) _
      (hL2 y₁ u₀ z₀ R mAP hA _ t))
  rw [div_le_iff₀ (D_pos u₀ z₀ R mAP hm)]
  exact hK.trans (hnum y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ)

/-- **L3.5(4a) step (numerics)** (`paper.txt:1781`): `(ln N)^83 e^{−34(ln ln N)²} ≤
¼e^{−27(ln ln N)²}`. -/
theorem lemma_3_5_4a_step_numeric : EvParams fun P =>
    (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) ≤ (1 / 4) * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_loglog_ge 20, eventually_log_ge 1] with N h h1 P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ))
  have hl : log (P.N : ℝ) = exp x := (exp_log (by linarith)).symm
  rw [hl, ← exp_nat_mul, ← exp_add]
  have h4 : exp (-27 * x ^ 2) * exp (-4) ≤ (1 / 4) * exp (-27 * x ^ 2) := by
    rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have := add_one_le_exp (4 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num; linarith
  refine le_trans ?_ h4
  rw [← exp_add, exp_le_exp]; push_cast; nlinarith

/-! ### Assembly -/

namespace AP4a

theorem w'_nonneg (y₁ u₀ z₀ mAP n : ℕ) : 0 ≤ w' y₁ u₀ z₀ mAP n := Nat.cast_nonneg _

/-- The sandwich `Σ₋ ≤ Σ ≤ Σ₊` (`paper.txt:1700`): `Σ_ψ` is monotone in `ψ` on `(0, ∞)`. -/
theorem Sig_mono (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP) {ψ₁ ψ₂ : ℝ → ℝ}
    (h : ∀ u, 0 < u → ψ₁ u ≤ ψ₂ u) : Sig y₁ u₀ z₀ R mAP ψ₁ ≤ Sig y₁ u₀ z₀ R mAP ψ₂ := by
  unfold Sig
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h _ ?_) (w'_nonneg _ _ _ _ _)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have : (0 : ℝ) < g z₀ mAP * n := by
    have : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  exact div_pos this hX

theorem norm_charSum_le (y₁ u₀ z₀ R mAP : ℕ) (X : Finset (DirichletCharacter ℂ (m' z₀ mAP)))
    (ψ : ℝ → ℝ) (b : ℝ) (hb : ∀ χ ∈ X, ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ b) :
    ‖charSum y₁ u₀ z₀ R mAP X ψ‖ ≤ X.card * b := by
  unfold charSum
  calc _ ≤ ∑ χ ∈ X, ‖χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _χ ∈ X, b := Finset.sum_le_sum fun χ hχ => by
        rw [norm_mul]
        calc _ ≤ 1 * ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
          _ ≤ b := by rw [one_mul]; exact hb χ hχ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem charSum_split (N : ℝ) (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) :
    charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      charSum y₁ u₀ z₀ R mAP (X1 N y₁ z₀ mAP) ψ + charSum y₁ u₀ z₀ R mAP (X2 N y₁ z₀ mAP) ψ := by
  classical
  have hX2 : X2 N y₁ z₀ mAP = (Xall z₀ mAP).filter fun χ =>
      ¬ (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ Xheavy N y₁ := by
    ext χ; simp only [X2, X1, Finset.mem_filter]; tauto
  unfold charSum
  rw [hX2, X1, Finset.sum_filter_add_sum_filter_not]


end AP4a

/-- **L3.5(4a) step (orthogonality)** (`paper.txt:1700–1709`): "By Dirichlet character
orthogonality modulo `m′`, `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ∈ X₁} χ̄(z₀′)S±(χ) +
∑_{χ ∈ X₂} χ̄(z₀′)S±(χ))`" (here for any weight `ψ`, all nonprincipal `χ` at once). -/
theorem lemma_3_5_4a_step_orth (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (ψ : ℝ → ℝ) :
    ((Sig y₁ u₀ z₀ R mAP ψ : ℝ) : ℂ) = (1 / (Nat.totient (m' z₀ mAP) : ℂ)) *
      ((Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ) := by
  classical
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hm' : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) hg
  have : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hcop : Nat.Coprime (z' z₀ mAP) (m' z₀ mAP) := Nat.coprime_div_gcd_div_gcd hg
  set u := ZMod.unitOfCoprime _ hcop with hu
  have hau : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = u := rfl
  have ha : IsUnit ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) := by rw [hau]; exact u.isUnit
  have hφ : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hm').ne'
  -- the principal term is `S^ψ(χ₀)`
  have hM : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) = Sχ y₁ u₀ z₀ R mAP 1 ψ := by
    unfold Mψ Sχ; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w' y₁ u₀ z₀ mAP n = 0
    · simp [hw]
    · have hun : IsUnit (n : ZMod (m' z₀ mAP)) :=
        (ZMod.unitOfCoprime _ (w'_coprime hw)).isUnit
      rw [MulChar.one_apply hun, mul_one]
  have hall : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
        χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hM, charSum, Xall]
    congr 1
    · rw [hau, ZMod.inv_coe_unit, MulChar.one_apply (u⁻¹).isUnit, one_mul]
    · exact Finset.sum_congr (by ext χ; simp) fun _ _ => rfl
  rw [hall, one_div, eq_inv_mul_iff_mul_eq₀ hφ]
  unfold Sχ Sig
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
      χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ((w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
        (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ)) =
      (w' y₁ u₀ z₀ mAP n : ℂ) * (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ) *
        (if ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = n then (Nat.totient (m' z₀ mAP) : ℂ) else 0) := by
    intro n
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = n ↔ n ≡ z' z₀ mAP [MOD m' z₀ mAP] := by
    rw [ZMod.natCast_eq_natCast_iff]; exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  by_cases hn : n ≡ z' z₀ mAP [MOD m' z₀ mAP]
  · rw [if_pos (hiff.2 hn), if_pos hn]; push_cast; ring
  · rw [if_neg (mt hiff.1 hn), if_neg hn]; simp

/-- **L3.5(4)(a)** Siegel-free short-interval AP asymptotic (statement as in
`Sec3/APAsymptotic.lean` before the move). -/
theorem lemma_3_5_4a (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4Hyp P y₁ u₀ z₀ mAP →
      mAP ≤ QAP y₁ u₀ → (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) →
      let H : ℝ := 2 * mAP * R
      let X₀ : ℝ := (z₀ : ℝ) - mAP * R
      X₀ * L13 P.N (-1 / 5) ≤ H → H ≤ X₀ * exp (-29 * P.llN ^ 2) →
      |avgW y₁ u₀ z₀ mAP R - nu z₀ y₁ u₀| ≤ exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  have HH := ((lemma_3_5_4a_step_params.and lemma_3_5_4a_step_reduce).and
    ((lemma_3_5_4a_step_prin hC).and (lemma_3_5_4a_step_heavy_each hC))).and
    (((lemma_3_5_4a_step_heavy_count hC).and (lemma_3_5_4a_step_rest hC)).and
      lemma_3_5_4a_step_numeric)
  refine HH.mono fun P _ hP => ?_
  obtain ⟨⟨⟨hpar, hred⟩, ⟨hprin, heach⟩⟩, ⟨hcount, hrest⟩, hnum⟩ := hP
  intro y₁ u₀ z₀ R mAP h4 hQ hF H X₀ hlo hhi
  have hA : AP4aHyp P y₁ u₀ z₀ R mAP := ⟨h4, hQ, hF, hlo, hhi⟩
  obtain ⟨hm, hX, hδ, hη⟩ := hpar y₁ u₀ z₀ R mAP hA
  obtain ⟨ψm, ψp, hψ⟩ := cutoffPair_exists _ _ hδ hη
  set ν := nu z₀ y₁ u₀ with hν
  set e := exp (-27 * P.llN ^ 2) with he
  have hν0 : 0 ≤ ν := nu_nonneg _ _ _
  have he0 : 0 ≤ e := (exp_pos _).le
  have hF0 : 0 < F u₀ R := by unfold F; positivity
  have hφ : 0 < (Nat.totient (m' z₀ mAP) : ℝ) := by
    have : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) (Nat.gcd_pos_of_pos_right _ hm)
    exact_mod_cast Nat.totient_pos.2 this
  have hD : D u₀ z₀ R mAP = F u₀ R * Nat.totient (m' z₀ mAP) := rfl
  have hD0 : 0 < D u₀ z₀ R mAP := by rw [hD]; positivity
  -- the heavy characters, summed
  have hX1 : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      ‖charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ‖ ≤ (1 / 4) * e * ν * D u₀ z₀ R mAP := by
    intro ψ hψψ
    have hb : ∀ χ ∈ X1 P.N y₁ z₀ mAP,
        ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ exp (-34 * P.llN ^ 2) * ν * D u₀ z₀ R mAP := fun χ hχ => by
      have := heach y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ
      rwa [div_le_iff₀ hD0] at this
    have h1 := norm_charSum_le y₁ u₀ z₀ R mAP _ ψ _ hb
    have hc := hcount y₁ u₀ z₀ R mAP hA
    have hνD : 0 ≤ ν * D u₀ z₀ R mAP := mul_nonneg hν0 hD0.le
    calc _ ≤ _ := h1
      _ = ((X1 P.N y₁ z₀ mAP).card : ℝ) * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) := by ring
      _ ≤ (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hνD
      _ ≤ (1 / 4) * e * (ν * D u₀ z₀ R mAP) := mul_le_mul_of_nonneg_right hnum hνD
      _ = _ := by ring
  -- key estimate for `ψ±`: `|Σ±/F − ν| ≤ ¾ e ν`
  have key : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      |Sig y₁ u₀ z₀ R mAP ψ / F u₀ R - ν| ≤ (3 / 4) * e * ν := by
    intro ψ hψψ
    have hp := hprin y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    have hr := hrest y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    rw [div_le_iff₀ hD0] at hr
    have h1 := hX1 ψ hψψ
    set S := Sig y₁ u₀ z₀ R mAP ψ
    set M := Mψ y₁ u₀ z₀ R mAP ψ
    set E1 := charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ
    set E2 := charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ
    have ho := lemma_3_5_4a_step_orth y₁ u₀ z₀ R mAP hm ψ
    rw [charSum_split P.N] at ho
    -- `S φ − M = Re(E1 + E2)`
    have hre : S * Nat.totient (m' z₀ mAP) - M = (E1 + E2).re := by
      have hφc : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
      have : ((S * Nat.totient (m' z₀ mAP) - M : ℝ) : ℂ) = E1 + E2 := by
        push_cast; rw [ho]; field_simp; ring
      rw [← this, Complex.ofReal_re]
    have hE : |S * Nat.totient (m' z₀ mAP) - M| ≤ (1 / 2) * e * ν * D u₀ z₀ R mAP := by
      rw [hre]
      calc _ ≤ ‖E1 + E2‖ := Complex.abs_re_le_norm _
        _ ≤ ‖E1‖ + ‖E2‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    -- divide by `D`
    have hSD : S / F u₀ R - M / D u₀ z₀ R mAP =
        (S * Nat.totient (m' z₀ mAP) - M) / D u₀ z₀ R mAP := by
      rw [hD]; field_simp
    have hE' : |S / F u₀ R - M / D u₀ z₀ R mAP| ≤ (1 / 2) * e * ν := by
      rw [hSD, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; exact hE
    calc _ = |(S / F u₀ R - M / D u₀ z₀ R mAP) + (M / D u₀ z₀ R mAP - ν)| := by ring_nf
      _ ≤ |S / F u₀ R - M / D u₀ z₀ R mAP| + |M / D u₀ z₀ R mAP - ν| := abs_add_le _ _
      _ ≤ (1 / 2) * e * ν + (1 / 4) * e * ν := add_le_add hE' hp
      _ = _ := by ring
  -- sandwich
  have hsand := hψ.2.2.1
  have hlow := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₁ := ψm)
    (ψ₂ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).1
  have hupp := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₂ := ψp)
    (ψ₁ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).2
  rw [← hred y₁ u₀ z₀ R mAP hA] at hlow hupp
  have kl := abs_le.1 (key ψm (Or.inl rfl))
  have ku := abs_le.1 (key ψp (Or.inr rfl))
  have hAl : Sig y₁ u₀ z₀ R mAP ψm / F u₀ R ≤ avgW y₁ u₀ z₀ mAP R := by
    rw [div_le_iff₀ hF0]; linarith
  have hAu : avgW y₁ u₀ z₀ mAP R ≤ Sig y₁ u₀ z₀ R mAP ψp / F u₀ R := by
    rw [le_div_iff₀ hF0]; linarith
  have : 0 ≤ e * ν := mul_nonneg he0 hν0
  rw [abs_le]; constructor <;> linarith

end IntegerFactorization
