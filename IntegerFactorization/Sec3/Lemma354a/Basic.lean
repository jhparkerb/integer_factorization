module

public import IntegerFactorization.Sec3.APAsymptotic
public import IntegerFactorization.Sec3.Gevrey
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

@[expose] public section

/-!
# Lemma 3.5(4)(a), part 1: objects of the proof, tuple form, helper bounds.
-/

namespace IntegerFactorization

open Real

namespace APAsymp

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

/-- The conclusion of Lemma 3.1 for `(δ₁, η₁)`: a pair of Gevrey cutoffs
`ψ₋ ≤ 1_{[1,1+δ₁]} ≤ ψ₊`. -/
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

/-- `z^{2ℓ₀}` with `z = ⌈e^{40(ln ln N)²}⌉`, `ℓ₀ = ⌈35(ln ln N)²⌉` (PDF p. 22). -/
noncomputable def zc (P : Params) : ℝ :=
  ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊)

/-- The per-tuple bound of the heavy-character step (PDF p. 22), for a tuple with
product `Pn` and a character of conductor `r`:
`1_{Pn ≤ 4X₀/y₁} (9e^{−35(ln ln N)²} H/(g Pn) + 6 z^{2ℓ₀} √r ln r)`. -/
noncomputable def heavyBound (P : Params) (y₁ z₀ R mAP r Pn : ℕ) : ℝ :=
  if (Pn : ℝ) ≤ 4 * X0 z₀ R mAP / y₁ then
    9 * exp (-35 * P.llN ^ 2) * H mAP R / (g z₀ mAP * Pn) + 6 * zc P * sqrt r * log r
  else 0

/-- `ν̄` summed only over the tuples `P_{m}(y₁)^{4u₀−1}` (the first display of the principal
term, PDF p. 22). -/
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
(PDF p. 23): `|A| ≤ y₁/g`, `|Q|^{u₀−1} ≤ |P|^{u₀−1}`, `|Q|^{u₀} ≤ 2θ_ls |P|^{u₀}`,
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

/-- Pointwise-in-`t` combination (PDF p. 23): `|A| ≤ y₁/g`, `|Q| ≤ |P|`,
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

/-- **`S^ψ(χ)` as a sum over prime tuples** (PDF p. 21): unfolding `w′` as the number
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

end APAsymp

open APAsymp

/-- All hypotheses of Lemma 3.5(4)(a). -/
def APAsympHyp (P : Params) (y₁ u₀ z₀ R mAP : ℕ) : Prop :=
  APHyp P y₁ u₀ z₀ mAP ∧ mAP ≤ QAP y₁ u₀ ∧ (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) ∧
    X0 z₀ R mAP * L13 P.N (-1 / 5) ≤ H mAP R ∧ H mAP R ≤ X0 z₀ R mAP * exp (-29 * P.llN ^ 2)

theorem APAsympHyp.one_le_u₀ {P : Params} {y₁ u₀ z₀ R mAP : ℕ} (h : APAsympHyp P y₁ u₀ z₀ R mAP) :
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
    rw [Weight.mem_ints] at hm
    -- `g ∣ m₁`
    have hcop : Nat.Coprime gg (∏ i, x.2 i) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpi := (hp i)
      rw [dyadicPrimes, Finset.mem_filter, Weight.mem_ints] at hpi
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
    · rw [Weight.mem_ints]; constructor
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
      rw [dyadicPrimes, Finset.mem_filter, Weight.mem_ints] at hpi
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

namespace APAsymp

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

end APAsymp

/-! ### Helpers for the pointwise bound on `Q` -/

theorem mem_primChars {r : ℕ} {χ : DirichletCharacter ℂ r} : χ ∈ primChars r ↔ χ.IsPrimitive := by
  unfold primChars
  exact Set.Finite.mem_toFinset _

namespace APAsymp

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
  have hsc : ∑ p ∈ redPrimes y₁ (m' z₀ mAP), χ (p : ZMod (m' z₀ mAP)) * (p : ℂ) ^
      (-(Complex.I * t)) =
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

end APAsymp

/-! ### Helpers for the Mellin-inversion step -/

namespace APAsymp

open MeasureTheory

/-- `ψ̂(it) = ∫₀^∞ ψ(u) u^{it−1} du`. -/
noncomputable def mel (ψ : ℝ → ℝ) (t : ℝ) : ℂ := mellin (fun u => (ψ u : ℂ)) (Complex.I * t)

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

end APAsymp

/-! ### Helpers for the restored tuples (`nubar_sub_nubarRed_le`) -/

namespace APAsymp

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
    have : sqrt (u₀ : ℝ) ≤ u₀ :=
        Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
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

end APAsymp

/-! ### Helpers for the heavy characters -/

namespace APAsymp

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

end APAsymp


/-- `z₀ ≥ exp(4u₀(ln y₁ − κ₀) − 2)` and `z₀ > 0`. -/
theorem APAsympHyp.z_lower {P : Params} {y₁ u₀ z₀ R mAP : ℕ} (hA : APAsympHyp P y₁ u₀ z₀ R mAP)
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
theorem APAsympHyp.X0_ge_half {P : Params} (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : APAsympHyp P y₁ u₀ z₀ R mAP) (hX : 0 < X0 z₀ R mAP) :
    (z₀ : ℝ) / 2 ≤ X0 z₀ R mAP := by
  have hhi := hA.2.2.2.2
  have he29 := APAsymp.exp_neg29_le_half hL
  have hHdef : H mAP R = 2 * ((mAP : ℝ) * R) := by unfold H; ring
  have h1 := hhi.trans (mul_le_mul_of_nonneg_left he29 hX.le)
  have h2 : X0 z₀ R mAP = z₀ - mAP * R := rfl
  linarith

/-- `2R + 1 ≥ 4 e^{34 (ln ln N)²}` (the paper's `R ≥ y₁^{20}`, PDF p. 22). -/
theorem APAsymp.R_large {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : APAsympHyp P y₁ u₀ z₀ R mAP) (_hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP) :
    4 * exp (34 * P.llN ^ 2) ≤ 2 * (R : ℝ) + 1 := by
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  obtain ⟨⟨hadm, -, -, hz⟩, hQ, -, hlo, hhi⟩ := hA
  obtain ⟨hBy, -, hu, -, -, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hly := APAsymp.logy_ge hP hL hBy
  have hy1' := APAsymp.one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hy1 : 1 ≤ y₁ := by exact_mod_cast hy1'.le
  have hκ := Params.κ0_bounds
  have hll2 := APAsymp.llN_sq_le hL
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

