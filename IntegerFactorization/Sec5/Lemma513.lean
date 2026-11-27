import IntegerFactorization.Sec5.Certification
import IntegerFactorization.Sec5.LiFacts
import IntegerFactorization.Sec5.ChebAnalytic
import IntegerFactorization.Sec5.QuadSubfield

/-!
# Lemma 5.1(3), certification probability (PDF pp. 42–43), item L5.1(3)

Depth 1: `lemma_5_1_3_cert` is proved from sorried skeleton steps `lemma_5_1_3_step_*`.

Notation (PDF pp. 42–43), for one field `F = K_ι` with `H′ = V′_A/(K^×)²`:
* `kerSet I q = {(ℓ, s) ∈ I : χ̄_{ℓ,s}(q) = 1}` (for every representative of `q`);
* `NearZero x`: some quadratic extension `L = K(√x)` has `ζ_L(β) = 0` for a real
  `β ∈ [1 − 20/ln x_ch, 1)`;
* `E* = {q ≠ 1 : some representative is NearZero}`, `E_exc = E* ∪ {1}`.

Steps:
* `step_Ich_upper`: `|I_ch| ≤ (½ + e^{−19}) Li(x_ch)` (Stark + Chebotarev on `K/K`; `d` odd).
* `step_inert`: for `q ∉ E_exc`, `#{χ̄_{ℓ,s}(q) = −1} ≥ (¼ − e^{−19}) Li(x_ch)` (`χ̄ = −1` iff `𝔏`
  inert in `K(√x)/K`; Chebotarev on `L/K` without exceptional term).
* `step_stark`: each `q ∈ E*` yields a real primitive character `χ_q` of conductor
  `|D_q| ≤ Z_Q = exp((ln N)²)` with a real zero `≥ 1 − 20/ln x_ch`, injectively in `q`
  (Stark → quadratic subfield `F_q`, `L_q = K F_q`, C9).
* `step_LP_numeric`: `20/ln x_ch ≤ c/ln Z_Q` for each fixed `c > 0`.
* `step_numeric` (proved): `2 · 2^{(ln N)²} (2/3)^{L_ch} ≤ 1/100`.

Proved here: `|E*| ≤ 1` from Landau–Page (`card_Eexc_le`), the per-class bound
`3|kerSet q| ≤ 2|I|` (`kerSet_card`), the union bound in counting form (`card_bad_le`), the
inclusion `E_ι ⊆ E_ι^exc` off the failure event, and the assembly.
-/

namespace IntegerFactorization

open Real NumberField

namespace Cert

variable (F : FormField) (hF : F.Hyp)

open Classical in
/-- `kerSet I q = {(ℓ, s) ∈ I : χ̄_{ℓ,s}(x) = 1 for every representative `x` of `q`}`. -/
noncomputable def kerSet (I : Finset (ℕ × ℕ)) (q : modSquares (F.VA' hF)) : Finset (ℕ × ℕ) :=
  I.filter fun ls => ∀ x : F.VA' hF, (QuotientGroup.mk x : modSquares (F.VA' hF)) = q →
    F.charVal ls.1 ls.2 ((x : F.Kˣ) : F.K) = 1

open Classical in
theorem mem_kerSet {I : Finset (ℕ × ℕ)} {q : modSquares (F.VA' hF)} {ls : ℕ × ℕ} :
    ls ∈ kerSet F hF I q ↔ ls ∈ I ∧ ∀ x : F.VA' hF,
      (QuotientGroup.mk x : modSquares (F.VA' hF)) = q → F.charVal ls.1 ls.2 ((x : F.Kˣ) : F.K) =
          1 := by
  unfold kerSet; exact Finset.mem_filter

theorem kerSet_subset (I : Finset (ℕ × ℕ)) (q : modSquares (F.VA' hF)) : kerSet F hF I q ⊆ I :=
  fun _ h => ((mem_kerSet F hF).1 h).1

/-- Some quadratic extension `L = K(√x)` has a real zero of `ζ_L` in `[1 − 20/ln x_ch, 1)`. -/
def NearZero (xch : ℕ) (x : F.K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F.K L),
    Module.finrank F.K L = 2 ∧ (∃ y : L, y ^ 2 = algebraMap F.K L x) ∧
    ∃ β : ℝ, 1 - 20 / log xch ≤ β ∧ β < 1 ∧ dzeta L β = 0

/-- `E* = {q ∈ H′ ∖ {1} : some representative of `q` is `NearZero`}`. -/
def Estar (xch : ℕ) : Set (modSquares (F.VA' hF)) :=
  {q | q ≠ 1 ∧ ∃ x : F.VA' hF, (QuotientGroup.mk x : modSquares (F.VA' hF)) = q ∧
    NearZero F xch ((x : F.Kˣ) : F.K)}

/-- `E_exc = E* ∪ {1}`. -/
def Eexc (xch : ℕ) : Set (modSquares (F.VA' hF)) := insert 1 (Estar F hF xch)

/-- The final count (PDF p. 43): off the two failure events `B₁ × A₂`, `A₁ × B₂`,
whose masses are bounded by the union bound, at least `99/100` of `A₁ × A₂` is good. -/
theorem count_final {α β : Type*} [DecidableEq α] [DecidableEq β] (A₁ B₁ : Finset α)
    (A₂ B₂ : Finset β) (G : Finset (α × β)) (hG : (A₁ ×ˢ A₂) \ (B₁ ×ˢ A₂ ∪ A₁ ×ˢ B₂) ⊆ G)
    (n : ℕ) {a₁ a₂ s₁ s₂ : ℕ} {X : ℝ} (hA₁ : A₁.card = a₁ ^ n) (hA₂ : A₂.card = a₂ ^ n)
    (hB₁ : B₁.card * 3 ^ n ≤ s₁ * 2 ^ n * a₁ ^ n) (hB₂ : B₂.card * 3 ^ n ≤ s₂ * 2 ^ n * a₂ ^ n)
    (hs₁ : (s₁ : ℝ) ≤ X) (hs₂ : (s₂ : ℝ) ≤ X) (hnum : 2 * X * (2 / 3 : ℝ) ^ n ≤ 1 / 100) :
    (99 / 100 : ℝ) * ((a₁ : ℝ) ^ n * (a₂ : ℝ) ^ n) ≤ G.card := by
  set U := B₁ ×ˢ A₂ ∪ A₁ ×ˢ B₂
  have h1 := Finset.card_le_card hG
  have h2 := Finset.card_sdiff_add_card_inter (A₁ ×ˢ A₂) U
  have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₁ ×ˢ A₂) (s₂ := U))
  have h3 : U.card ≤ B₁.card * A₂.card + A₁.card * B₂.card := by
    have := Finset.card_union_le (B₁ ×ˢ A₂) (A₁ ×ˢ B₂)
    rwa [Finset.card_product, Finset.card_product] at this
  rw [Finset.card_product] at h2
  have hN : A₁.card * A₂.card ≤ G.card + (B₁.card * A₂.card + A₁.card * B₂.card) := by omega
  rw [hA₁, hA₂] at hN
  have hR : (a₁ : ℝ) ^ n * (a₂ : ℝ) ^ n ≤
      G.card + ((B₁.card : ℝ) * (a₂ : ℝ) ^ n + (a₁ : ℝ) ^ n * B₂.card) := by exact_mod_cast hN
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hX : 0 ≤ X := le_trans (Nat.cast_nonneg _) hs₁
  have hq : (2 / 3 : ℝ) ^ n = 2 ^ n / 3 ^ n := div_pow _ _ _
  have e₁ : (B₁.card : ℝ) ≤ X * (2 / 3 : ℝ) ^ n * (a₁ : ℝ) ^ n := by
    have : (B₁.card : ℝ) * 3 ^ n ≤ s₁ * 2 ^ n * (a₁ : ℝ) ^ n := by exact_mod_cast hB₁
    calc (B₁.card : ℝ) ≤ s₁ * 2 ^ n * (a₁ : ℝ) ^ n / 3 ^ n := by rwa [le_div_iff₀ h3n]
      _ = s₁ * (2 ^ n / 3 ^ n * (a₁ : ℝ) ^ n) := by ring
      _ ≤ X * (2 ^ n / 3 ^ n * (a₁ : ℝ) ^ n) := mul_le_mul_of_nonneg_right hs₁ (by positivity)
      _ = _ := by rw [hq]; ring
  have e₂ : (B₂.card : ℝ) ≤ X * (2 / 3 : ℝ) ^ n * (a₂ : ℝ) ^ n := by
    have : (B₂.card : ℝ) * 3 ^ n ≤ s₂ * 2 ^ n * (a₂ : ℝ) ^ n := by exact_mod_cast hB₂
    calc (B₂.card : ℝ) ≤ s₂ * 2 ^ n * (a₂ : ℝ) ^ n / 3 ^ n := by rwa [le_div_iff₀ h3n]
      _ = s₂ * (2 ^ n / 3 ^ n * (a₂ : ℝ) ^ n) := by ring
      _ ≤ X * (2 ^ n / 3 ^ n * (a₂ : ℝ) ^ n) := mul_le_mul_of_nonneg_right hs₂ (by positivity)
      _ = _ := by rw [hq]; ring
  set T := (a₁ : ℝ) ^ n * (a₂ : ℝ) ^ n
  have hT : 0 ≤ T := by positivity
  have f₁ : (B₁.card : ℝ) * (a₂ : ℝ) ^ n ≤ X * (2 / 3 : ℝ) ^ n * T := by
    calc _ ≤ X * (2 / 3 : ℝ) ^ n * (a₁ : ℝ) ^ n * (a₂ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right e₁ (by positivity)
      _ = _ := by ring
  have f₂ : (a₁ : ℝ) ^ n * B₂.card ≤ X * (2 / 3 : ℝ) ^ n * T := by
    calc _ ≤ (a₁ : ℝ) ^ n * (X * (2 / 3 : ℝ) ^ n * (a₂ : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left e₂ (by positivity)
      _ = _ := by ring
  have hf := mul_le_mul_of_nonneg_right hnum hT
  nlinarith

end Cert

/-- The hypotheses of Lemma 5.1(3) on one field. -/
def CertHyp (P : Params) (F : FormField) : Prop :=
  F.d = P.d ∧ (∀ i ≤ P.d, |F.c i| ≤ 2 * (P.M : ℤ)) ∧ Int.gcd F.cd P.N = 1

open Cert

/-! ### Counting infrastructure for the four steps -/

namespace QuadData

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (Q : QuadData K ℓ)

theorem isPrime_𝔏 : Q.𝔏.IsPrime := by
  rw [← Q.ker]; exact RingHom.ker_isPrime Q.π

theorem ne_bot_𝔏 : Q.𝔏 ≠ ⊥ := by
  intro h
  have := Q.ℓ_mem
  rw [h, Ideal.mem_bot] at this
  exact hℓ.out.ne_zero (by exact_mod_cast this)

/-- `N𝔏 = ℓ` for a degree-one prime. -/
theorem absNorm_𝔏 : Ideal.absNorm Q.𝔏 = ℓ := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Nat.card (𝓞 K ⧸ Q.𝔏) = Nat.card (ZMod ℓ) := by
    rw [← Q.ker]; exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective Q.surj).toEquiv
  rw [this, Nat.card_zmod]

end QuadData

/-- Dedekind–Kummer data for `(ℓ, s) ∈ I_ch` (`ℓ ∤ Δ̃`, `ℓ ∣ f̃(s)`). -/
theorem Ich_quad (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) {N xch ℓ s : ℕ} (h : (ℓ, s) ∈ F.Ich N xch) :
    ∃ Q : QuadData F.K ℓ, Q.𝔏 = F.charIdeal ℓ s ∧ Q.π F.θ = (s : ZMod ℓ) ∧ ℓ.Prime ∧
      xch / 2 < ℓ ∧ ℓ ≤ xch ∧ s < ℓ ∧ (ℓ : 𝓞 F.K) ∉ Q.𝔏 ^ 2 := by
  simp only [FormField.Ich, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, hlt, hp, hnd, hs⟩ := h
  have hnd' : ¬ (ℓ : ℤ) ∣ discTilde F.θ := fun h => hnd (Dvd.dvd.mul_left h _)
  have hs' : (ℓ : ℤ) ∣ (minpoly ℤ F.θ).eval (s : ℤ) := by rw [hF.2.2.2.2.2]; exact hs
  obtain ⟨Q, hQ, hQπ, hQ2⟩ := dedekindKummer hC F.θ hF.1 ℓ s hp hnd' hs'
  exact ⟨Q, hQ, hQπ, hp, h1, h2, hlt, hQ2⟩

/-- `K_ch ≥ K (ln N + 1)` for large `N` (`K_ch ≈ exp(8Λ̂_{1/3}/15)` dominates polylogs). -/
theorem Kch_ge_polylog (K : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, ∀ P : Params, P.N = N → P.Spec →
    K * (log (N : ℝ) + 1) ≤ P.Kch := by
  set K' : ℝ := max |K| 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hKK : K ≤ K' := (le_abs_self K).trans (le_max_left _ _)
  filter_upwards [polylog_le_L13 (4 * exp (8 / 15) * K') 1 (δ := 8 / 15) (by norm_num)]
    with N hK P hPN hP
  subst hPN
  have hΛ := abs_le.1 hP.Λ13h_near
  obtain ⟨hKch, -⟩ := Params.expWin_bounds hP.Kch_win
  have hlog : 0 ≤ log (P.N : ℝ) := Real.log_natCast_nonneg _
  have hA : exp (-(8 / 15)) * exp (8 / 15 * Lambda13 P.N) ≤ exp (8 / 15 * (P.Λ13h : ℝ)) := by
    rw [← exp_add, exp_le_exp]; linarith
  have h8 : exp (-(8 / 15)) * exp (8 / 15) = 1 := by rw [← exp_add]; simp
  have e1 : 4 * K' * (log (P.N : ℝ) + 1) ≤ exp (-(8 / 15)) * exp (8 / 15 * Lambda13 P.N) := by
    calc 4 * K' * (log (P.N : ℝ) + 1)
        = (exp (-(8 / 15)) * exp (8 / 15)) * (4 * K' * (log (P.N : ℝ) + 1)) := by
          rw [h8, one_mul]
      _ = exp (-(8 / 15)) * (4 * exp (8 / 15) * K' * (log (P.N : ℝ) + 1) ^ 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (exp_pos _).le
  have h1 : 1 ≤ K' * (log (P.N : ℝ) + 1) := by nlinarith
  have h2 : K * (log (P.N : ℝ) + 1) ≤ K' * (log (P.N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hKK (by linarith)
  linarith

theorem Lambda23_le_log {N : ℕ} (hN : 1 ≤ log (N : ℝ)) : Lambda23 (N : ℝ) ≤ log (N : ℝ) := by
  set L := log (N : ℝ) with hL
  have hL0 : 0 ≤ L := by linarith
  have h1 : (log L) ^ ((1 : ℝ) / 3) ≤ L ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.log_nonneg hN) (Real.log_le_self hL0) (by norm_num)
  calc Lambda23 (N : ℝ) = L ^ ((2 : ℝ) / 3) * (log L) ^ ((1 : ℝ) / 3) := rfl
    _ ≤ L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0 _)
    _ = L := by rw [← Real.rpow_add' hL0 (by norm_num)]; norm_num

/-- `#{𝔭 : N𝔭 ≤ y}`, the prime ideal counting function of `K`. -/
noncomputable def cntK (K : Type) [Field K] [NumberField K] (y : ℝ) : ℝ :=
  (primeIdealCount K y (fun _ => True) : ℝ)

/-- `#{𝔭 : N𝔭 ≤ y, 𝔭 inert in L}` for a quadratic extension `L/K`. -/
noncomputable def cntInert (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (y : ℝ) : ℝ :=
  (primeIdealCount K y (fun 𝔭 => (𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime) : ℝ)

/-- The number of primes `𝔭` of `K` of norm in `(x/2, x]` that are not of the form `(ℓ, θ − s)`
with `(ℓ, s) ∈ I_ch`: those of residue degree `≥ 2` (`≤ d √x`) and those over `ℓ ∣ 2NΔ̃`
(`≤ d ω(2NΔ̃)`). -/
noncomputable def badCount (F : FormField) (N xch : ℕ) : ℝ :=
  F.d * √(xch : ℝ) + F.d * ((2 * (N : ℤ) * discTilde F.θ).natAbs.primeFactors.card : ℝ)

/-- **Counting, upper half** (PDF p. 42, "(ℓ, s) ↔ degree-one primes `(ℓ, θ − s)`"):
`ℓ ∤ Δ̃` and Dedekind–Kummer give an injection `I_ch → {𝔭 : x/2 < N𝔭 ≤ x}`,
`(ℓ, s) ↦ (ℓ, θ − s)`, `N𝔏 = ℓ`. -/
theorem Ich_card_le_diff (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N xch : ℕ) :
    ((F.Ich N xch).card : ℝ) ≤ cntK F.K xch - cntK F.K ((xch : ℝ) / 2) := by
  classical
  set x : ℝ := (xch : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  set A : Set (Ideal (𝓞 F.K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x} with hA
  set B : Set (Ideal (𝓞 F.K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x / 2} with hB
  have hcnt : ∀ y : ℝ, cntK F.K y =
      ({𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ y}).ncard := by
    intro y
    unfold cntK primeIdealCount
    rw [← Nat.card_coe_set_eq]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun 𝔭 => by simp))
  have hfin : ∀ y : ℝ, ({𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      (Ideal.absNorm 𝔭 : ℝ) ≤ y}).Finite := by
    intro y
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F.K) ⌊y⌋₊).subset ?_
    intro 𝔭 h𝔭
    exact Nat.le_floor h𝔭.2.2
  have hAfin : A.Finite := hfin x
  have hBA : B ⊆ A := fun 𝔭 h => ⟨h.1, h.2.1, h.2.2.trans (by linarith)⟩
  rw [hcnt, hcnt]
  have hdiff : (A \ B).ncard = A.ncard - B.ncard := Set.ncard_diff hBA (hAfin.subset hBA)
  have hle := Set.ncard_le_ncard hBA hAfin
  have hcast : ((A \ B).ncard : ℝ) = A.ncard - B.ncard := by
    rw [hdiff, Nat.cast_sub hle]
  have hinj : (F.Ich N xch : Set (ℕ × ℕ)).ncard ≤ (A \ B).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun ls => F.charIdeal ls.1 ls.2) ?_ ?_ (hAfin.subset
      Set.sdiff_subset)
    · intro ls hls
      obtain ⟨Q, hQ, -, hp, h1, h2, -⟩ := Ich_quad hC F hF (N := N) (xch := xch) (ℓ := ls.1)
        (s := ls.2) hls
      have : Fact ls.1.Prime := ⟨hp⟩
      have hn := Q.absNorm_𝔏
      show F.charIdeal ls.1 ls.2 ∈ A \ B
      rw [← hQ]
      refine ⟨⟨Q.isPrime_𝔏, Q.ne_bot_𝔏, ?_⟩, ?_⟩
      · rw [hn, hx]; exact_mod_cast h2
      · rintro ⟨-, -, hle⟩
        rw [hn] at hle
        have : 2 * ls.1 ≤ xch := by
          have : (2 * ls.1 : ℝ) ≤ xch := by linarith
          exact_mod_cast this
        omega
    · intro ls₁ h1 ls₂ h2 heq
      obtain ⟨l1, s1⟩ := ls₁
      obtain ⟨l2, s2⟩ := ls₂
      have h1' : (l1, s1) ∈ F.Ich N xch := h1
      have h2' : (l2, s2) ∈ F.Ich N xch := h2
      obtain ⟨Q₁, hQ₁, hπ₁, hp₁, -, -, hs₁, -⟩ := Ich_quad hC F hF h1'
      obtain ⟨Q₂, hQ₂, -, hp₂, -, -, hs₂, -⟩ := Ich_quad hC F hF h2'
      have : Fact l1.Prime := ⟨hp₁⟩
      have : Fact l2.Prime := ⟨hp₂⟩
      have heq' : F.charIdeal l1 s1 = F.charIdeal l2 s2 := heq
      have hl : l1 = l2 := by
        have e1 := Q₁.absNorm_𝔏
        have e2 := Q₂.absNorm_𝔏
        rw [hQ₁, heq', ← hQ₂] at e1
        omega
      subst hl
      have hmem : F.θ - (s2 : 𝓞 F.K) ∈ Q₁.𝔏 := by
        rw [hQ₁, heq']
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      rw [Q₁.mem_iff, map_sub, hπ₁, map_natCast, sub_eq_zero] at hmem
      have : s1 % l1 = s2 % l1 := (ZMod.natCast_eq_natCast_iff' s1 s2 l1).1 hmem
      rw [Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at this
      rw [this]
  have := Set.ncard_coe_finset (F.Ich N xch)
  rw [this] at hinj
  have : ((F.Ich N xch).card : ℝ) ≤ ((A \ B).ncard : ℝ) := by exact_mod_cast hinj
  linarith

theorem prime_pow_norm {K : Type} [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K))
    (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ (p : 𝓞 K) ∈ 𝔭 ∧ Ideal.absNorm 𝔭 = p ^ n := by
  classical
  have hn0 : Ideal.absNorm 𝔭 ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hmem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 K) ∈ 𝔭 := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hn0, Nat.cast_list_prod] at hmem
  obtain ⟨x, hx, hxv⟩ := (hp.multiset_prod_mem_iff_exists_mem
    (↑(List.map (Nat.cast : ℕ → 𝓞 K) (Ideal.absNorm 𝔭).primeFactorsList))).mp
    (by rwa [Multiset.prod_coe])
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hpm
  have : 𝔭.IsMaximal := hp.isMaximal hne
  let : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have : Finite (𝓞 K ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn0)
  let : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite _
  have hc : CharP (𝓞 K ⧸ 𝔭) p := by
    rw [CharP.charP_iff_prime_eq_zero hpp]
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact hxv
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 K ⧸ 𝔭) p
  refine ⟨p, n, hpp, n.pos, hxv, ?_⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hn, Nat.card_eq_fintype_card]


theorem ncard_primes_over_finset {K : Type} [Field K] [NumberField K] (ps : Finset ℕ)
    (hps : ∀ p ∈ ps, p.Prime) :
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ∃ p ∈ ps, (p : 𝓞 K) ∈ 𝔭}.Finite ∧
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ∃ p ∈ ps, (p : 𝓞 K) ∈ 𝔭}.ncard ≤
      ps.card * Module.finrank ℚ K := by
  set T : ℕ → Set (Ideal (𝓞 K)) := fun p => {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔭} with hT
  have hTe : ∀ p, p.Prime → T p = (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) ''
      {v | (p : 𝓞 K) ∈ v.asIdeal} := by
    intro p _
    ext 𝔭
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨𝔭, h1, h2⟩, h3, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.isPrime, v.ne_bot, hv⟩
  have hTf : ∀ p ∈ ps, (T p).Finite ∧ (T p).ncard ≤ Module.finrank ℚ K := by
    intro p hp
    obtain ⟨h1, h2⟩ := ClassBound.ncard_primes_over_le (K := K) p (hps p hp)
    rw [hTe p (hps p hp)]
    refine ⟨h1.image _, ?_⟩
    rw [Set.ncard_image_of_injective _ (fun a b h => IsDedekindDomain.HeightOneSpectrum.ext h)]
    exact h2
  have hU : {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ∃ p ∈ ps, (p : 𝓞 K) ∈ 𝔭} =
      ⋃ p ∈ ps, T p := by
    ext 𝔭; simp only [hT, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, p, hp, h3⟩; exact ⟨p, hp, h1, h2, h3⟩
    · rintro ⟨p, hp, h1, h2, h3⟩; exact ⟨h1, h2, p, hp, h3⟩
  rw [hU]
  refine ⟨ps.finite_toSet.biUnion fun p hp => (hTf p hp).1, ?_⟩
  calc _ ≤ ∑ p ∈ ps, (T p).ncard := Finset.set_ncard_biUnion_le ps T
    _ ≤ ∑ _p ∈ ps, Module.finrank ℚ K := Finset.sum_le_sum fun p hp => (hTf p hp).2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]


/-- A degree-one prime `𝔭` over `p ∤ Δ̃` is `(p, θ − s)` with `p ∣ f̃(s)`. -/
theorem prime_eq_charIdeal (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) (𝔭 : Ideal (𝓞 F.K)) (hp : 𝔭.IsPrime)
    (hne : 𝔭 ≠ ⊥) (p : ℕ) (hpp : p.Prime) (hmem : (p : 𝓞 F.K) ∈ 𝔭)
    (hn : Ideal.absNorm 𝔭 = p) (hnd : ¬ (p : ℤ) ∣ discTilde F.θ) :
    ∃ s : ℕ, s < p ∧ (p : ℤ) ∣ F.ftil.eval (s : ℤ) ∧ F.charIdeal p s = 𝔭 := by
  classical
  have : Fact p.Prime := ⟨hpp⟩
  have hn0 : Ideal.absNorm 𝔭 ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hmax : 𝔭.IsMaximal := hp.isMaximal hne
  let : Field (𝓞 F.K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have : Finite (𝓞 F.K ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn0)
  have hc : CharP (𝓞 F.K ⧸ 𝔭) p := by
    rw [CharP.charP_iff_prime_eq_zero hpp]
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  have hcard : Nat.card (𝓞 F.K ⧸ 𝔭) = p := by
    rw [← hn, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let φ : ZMod p →+* (𝓞 F.K ⧸ 𝔭) := ZMod.castHom (dvd_refl p) _
  have hinj : Function.Injective φ := ZMod.castHom_injective _
  have hbij : Function.Bijective φ :=
    hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨s', hs'⟩ := hbij.2 (Ideal.Quotient.mk 𝔭 F.θ)
  set s := s'.val with hs
  have hslt : s < p := ZMod.val_lt s'
  have hφs : φ (s : ZMod p) = (s : 𝓞 F.K ⧸ 𝔭) := map_natCast φ s
  have hss : (s : ZMod p) = s' := ZMod.natCast_zmod_val s'
  have hθs : Ideal.Quotient.mk 𝔭 F.θ = ((s : 𝓞 F.K) : 𝓞 F.K ⧸ 𝔭) := by
    rw [← hs', ← hss, hφs]; simp
  have hθmem : F.θ - (s : 𝓞 F.K) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hθs]; simp
  -- `p ∣ f̃(s)`
  have hdvd : (p : ℤ) ∣ (minpoly ℤ F.θ).eval (s : ℤ) := by
    have h1 : Polynomial.aeval (Ideal.Quotient.mkₐ ℤ 𝔭 F.θ) (minpoly ℤ F.θ) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have h2 : Ideal.Quotient.mkₐ ℤ 𝔭 F.θ = algebraMap ℤ (𝓞 F.K ⧸ 𝔭) (s : ℤ) := by
      rw [Ideal.Quotient.mkₐ_eq_mk, hθs]; simp
    rw [h2, Polynomial.aeval_algebraMap_apply] at h1
    have h3 : algebraMap ℤ (𝓞 F.K ⧸ 𝔭) ((minpoly ℤ F.θ).eval (s : ℤ)) = 0 := by
      rw [← h1]; congr 1
    have h4 : φ (((minpoly ℤ F.θ).eval (s : ℤ) : ℤ) : ZMod p) = 0 := by
      rw [map_intCast]; simpa using h3
    rw [hinj.eq_iff' (map_zero φ), ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    exact h4
  have hdvd' : (p : ℤ) ∣ F.ftil.eval (s : ℤ) := by rw [← hF.2.2.2.2.2]; exact hdvd
  obtain ⟨Q, hQ, -⟩ := dedekindKummer hC F.θ hF.1 p s hpp hnd hdvd
  refine ⟨s, hslt, hdvd', ?_⟩
  have hle : F.charIdeal p s ≤ 𝔭 := by
    unfold FormField.charIdeal
    rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hmem
    · exact hθmem
  have hQmax : (F.charIdeal p s).IsMaximal := by
    have hQ' : F.charIdeal p s = Q.𝔏 := hQ.symm
    rw [hQ']
    exact (Q.isPrime_𝔏).isMaximal Q.ne_bot_𝔏
  exact hQmax.eq_of_le hp.ne_top hle


theorem discTilde_ne_zero (F : FormField) (hF : F.Hyp) : discTilde F.θ ≠ 0 := by
  intro h
  have := ClassBound.abs_discr_le F.θ hF.1
  unfold discTilde at h
  rw [h, abs_zero, abs_nonpos_iff] at this
  exact NumberField.discr_ne_zero _ this

open Classical in
/-- **Counting, lower half**, with a predicate `P` on the primes (PDF p. 42): a prime `𝔭`
with `x/2 < N𝔭 ≤ x` is either
`(ℓ, θ − s)` with `(ℓ, s) ∈ I_ch`, or has `N𝔭 = ℓ ∣ 2NΔ̃` (`≤ d` primes over each such `ℓ`), or
`N𝔭 = p^f` with `f ≥ 2`, `p ≤ √x` (`≤ d` primes over each `p`). -/
theorem cnt_diff_le (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N xch : ℕ) (hN : N ≠ 0)
    (P : Ideal (𝓞 F.K) → Prop) :
    (primeIdealCount F.K xch P : ℝ) - (primeIdealCount F.K ((xch : ℝ) / 2) P : ℝ) ≤
      ((F.Ich N xch).filter fun ls : ℕ × ℕ => P (F.charIdeal ls.1 ls.2)).card +
        badCount F N xch := by
  classical
  set x : ℝ := (xch : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  set A : Set (Ideal (𝓞 F.K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x ∧ P 𝔭} with hA
  set B : Set (Ideal (𝓞 F.K)) :=
    {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x / 2 ∧ P 𝔭} with hB
  have hcnt : ∀ y : ℝ, (primeIdealCount F.K y P) =
      ({𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ y ∧ P 𝔭}).ncard := by
    intro y
    unfold primeIdealCount
    rw [← Nat.card_coe_set_eq]
    congr 1
  have hfin : ∀ y : ℝ, ({𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
      (Ideal.absNorm 𝔭 : ℝ) ≤ y ∧ P 𝔭}).Finite := by
    intro y
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F.K) ⌊y⌋₊).subset ?_
    intro 𝔭 h𝔭
    exact Nat.le_floor h𝔭.2.2.1
  have hAfin : A.Finite := hfin x
  have hBA : B ⊆ A := fun 𝔭 h => ⟨h.1, h.2.1, h.2.2.1.trans (by linarith), h.2.2.2⟩
  rw [hcnt, hcnt]
  have hdiff : (A \ B).ncard = A.ncard - B.ncard := Set.ncard_diff hBA (hAfin.subset hBA)
  have hle := Set.ncard_le_ncard hBA hAfin
  have hcast : ((A \ B).ncard : ℝ) = A.ncard - B.ncard := by
    rw [hdiff, Nat.cast_sub hle]
  rw [← hcast]
  -- the covering
  set m : ℕ := (2 * (N : ℤ) * discTilde F.θ).natAbs with hm
  have hm0 : m ≠ 0 := by
    rw [hm]
    have := discTilde_ne_zero F hF
    simp [hN, this]
  set n₁ : ℕ := ⌊√x⌋₊ with hn₁
  set ps₁ : Finset ℕ := (Finset.Icc 2 n₁).filter Nat.Prime with hps₁
  set ps₂ : Finset ℕ := m.primeFactors with hps₂
  set U₁ := {𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ∃ p ∈ ps₁, (p : 𝓞 F.K) ∈ 𝔭} with hU₁
  set U₂ := {𝔭 : Ideal (𝓞 F.K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ∃ p ∈ ps₂, (p : 𝓞 F.K) ∈ 𝔭} with hU₂
  set T := (fun ls : ℕ × ℕ => F.charIdeal ls.1 ls.2) ''
    (((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    with hT
  have hcover : A \ B ⊆ T ∪ U₁ ∪ U₂ := by
    rintro 𝔭 ⟨⟨hp, hne, hle, hP⟩, hnB⟩
    have hgt : x / 2 < (Ideal.absNorm 𝔭 : ℝ) := by
      by_contra h; exact hnB ⟨hp, hne, not_lt.1 h, hP⟩
    obtain ⟨p, k, hpp, hk, hpm, hnk⟩ := prime_pow_norm 𝔭 hp hne
    rcases Nat.lt_or_ge 1 k with hk2 | hk1
    · left; right
      refine ⟨hp, hne, p, ?_, hpm⟩
      rw [hps₁, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hpp.two_le, ?_⟩, hpp⟩
      rw [hn₁]
      apply Nat.le_floor
      apply Real.le_sqrt_of_sq_le
      have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
        pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) hk2
      have h2 : (Ideal.absNorm 𝔭 : ℝ) = (p : ℝ) ^ k := by rw [hnk]; push_cast; ring
      linarith
    · have hk' : k = 1 := le_antisymm hk1 hk
      subst hk'
      rw [pow_one] at hnk
      by_cases hd : (p : ℤ) ∣ 2 * (N : ℤ) * discTilde F.θ
      · right
        refine ⟨hp, hne, p, ?_, hpm⟩
        rw [hps₂, hm, Nat.mem_primeFactors]
        exact ⟨hpp, Int.natCast_dvd.1 hd, hm0⟩
      · left; left
        have hnd : ¬ (p : ℤ) ∣ discTilde F.θ := fun h => hd (Dvd.dvd.mul_left h _)
        obtain ⟨s, hs, hdv, hq⟩ := prime_eq_charIdeal hC F hF 𝔭 hp hne p hpp hpm hnk hnd
        refine ⟨(p, s), ?_, hq⟩
        have hpx : x / 2 < p := by rw [hnk] at hgt; exact_mod_cast hgt
        have hpx' : (p : ℝ) ≤ x := by rw [hnk] at hle; exact_mod_cast hle
        have hpl : p ≤ xch := Nat.cast_le.1 hpx'
        have hpg : xch / 2 < p := by
          have : ((xch / 2 : ℕ) : ℝ) ≤ (xch : ℝ) / 2 := by
            rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self xch 2
          have : ((xch / 2 : ℕ) : ℝ) < p := lt_of_le_of_lt this hpx
          exact_mod_cast this
        have hmemI : (p, s) ∈ F.Ich N xch := by
          simp only [FormField.Ich, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
            Finset.mem_range]
          exact ⟨⟨⟨hpg, hpl⟩, by omega⟩, hs, hpp, hd, hdv⟩
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        exact ⟨hmemI, by rw [hq]; exact hP⟩
  obtain ⟨hU₁f, hU₁c⟩ := ncard_primes_over_finset (K := F.K) ps₁
    (fun p hp => (Finset.mem_filter.1 hp).2)
  obtain ⟨hU₂f, hU₂c⟩ := ncard_primes_over_finset (K := F.K) ps₂
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hTf : T.Finite :=
    (((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2) : Finset (ℕ × ℕ)) :
    Set (ℕ × ℕ)).toFinite.image _
  have hfd : Module.finrank ℚ F.K = F.d := hF.2.1
  rw [hfd] at hU₁c hU₂c
  have hc1 : (A \ B).ncard ≤ (T ∪ U₁ ∪ U₂).ncard :=
    Set.ncard_le_ncard hcover ((hTf.union hU₁f).union hU₂f)
  have hc2 := (Set.ncard_union_le (T ∪ U₁) U₂).trans
    (Nat.add_le_add_right (Set.ncard_union_le T U₁) _)
  have hc3 : T.ncard ≤ ((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2)).card := by
    have := Set.ncard_image_le (f := fun ls : ℕ × ℕ => F.charIdeal ls.1 ls.2)
      (((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)).toFinite
    rwa [Set.ncard_coe_finset] at this
  have hps₁c : ps₁.card ≤ n₁ := by
    have : ps₁.card ≤ (Finset.Icc 2 n₁).card := Finset.card_filter_le _ _
    simp only [Nat.card_Icc] at this
    omega
  have hn₁x : (n₁ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg _)
  have hps₁r : (ps₁.card : ℝ) ≤ √x := (Nat.cast_le.2 hps₁c).trans hn₁x
  have hd0 : (0 : ℝ) ≤ F.d := Nat.cast_nonneg _
  have e1 : ((U₁.ncard : ℕ) : ℝ) ≤ F.d * √x := by
    have : (U₁.ncard : ℝ) ≤ (ps₁.card : ℝ) * F.d := by exact_mod_cast hU₁c
    nlinarith
  have e2 : ((U₂.ncard : ℕ) : ℝ) ≤ F.d * (m.primeFactors.card : ℝ) := by
    have : (U₂.ncard : ℝ) ≤ (ps₂.card : ℝ) * F.d := by exact_mod_cast hU₂c
    rw [hps₂] at this
    linarith
  have hsum : ((A \ B).ncard : ℝ) ≤
      ((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2)).card + U₁.ncard + U₂.ncard := by
    have : (A \ B).ncard ≤
      ((F.Ich N xch).filter fun ls => P (F.charIdeal ls.1 ls.2)).card + U₁.ncard + U₂.ncard := by
      omega
    exact_mod_cast this
  unfold badCount
  rw [← hm]
  linarith

theorem primeFactors_card_mul_log_two_le {m : ℕ} (hm : m ≠ 0) :
    (m.primeFactors.card : ℝ) * log 2 ≤ log m := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    (Nat.prod_primeFactors_dvd m)
  have h3 : (2 : ℝ) ^ m.primeFactors.card ≤ m := by exact_mod_cast h1.trans h2
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this

theorem exp_twelve_ge {t : ℝ} (ht : 10 ≤ t) : 64 * exp 22 * t ≤ exp (12 * t) := by
  have h1 : t + 1 ≤ exp t := add_one_le_exp t
  have h2 : 11 * t - 21 ≤ exp (11 * t - 22) := by linarith [add_one_le_exp (11 * t - 22)]
  have e : exp (12 * t) = exp 22 * (exp t * exp (11 * t - 22)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e]
  have hp : 64 * t ≤ exp t * exp (11 * t - 22) := by nlinarith
  nlinarith [exp_pos 22]

open Classical in
/-- **Counting, lower half** (PDF p. 42): a prime `𝔭` with `x/2 < N𝔭 ≤ x` is either
`(ℓ, θ − s)` with `(ℓ, s) ∈ I_ch`, or has `N𝔭 = ℓ ∣ 2NΔ̃` (`≤ d` primes over each such `ℓ`), or
`N𝔭 = p^f` with `f ≥ 2`, `p ≤ √x` (`≤ d` primes over each `p`). -/
theorem diff_le_Ich_card (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) (N xch : ℕ) (hN : N ≠ 0) :
    cntK F.K xch - cntK F.K ((xch : ℝ) / 2) ≤ (F.Ich N xch).card + badCount F N xch := by
  have h := cnt_diff_le hC F hF N xch hN (fun _ => True)
  unfold cntK
  refine h.trans ?_
  gcongr
  intro ls hls
  simpa using hls

/-- **Numerics** (PDF p. 42): `d √x_ch + d ω(2NΔ̃) = o(Li x_ch)`: `d ≤ ln N`,
`ω(2NΔ̃) ≤ log₂(2N|Δ̃|) ≤ 6 (ln N)²` (Hadamard, `size_numeric`), while `ln x_ch ≥ 50 (ln N + 1)`.
Generalised (2026-11-27, hypothesis `F.Hyp` added) — the statement without it is false (`Δ̃` is
unconstrained for an arbitrary `θ`); both uses have `F.Hyp` in scope. -/
theorem badCount_small (hC : ClassicalInputs) : EvParams fun P =>
    ∀ F : FormField, F.Hyp → CertHyp P F → badCount F P.N P.xch ≤ exp (-22) * Li P.xch := by
  have hev : EvParams fun P => LargeN P.N ∧ 100 * (log (P.N : ℝ) + 1) ≤ P.Kch := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN, Kch_ge_polylog 100] with N hL hK P hPN hP
    subst hPN
    exact ⟨hL, hK P rfl hP⟩
  refine (size_numeric.and hev).mono fun P hP hQ F hF hH => ?_
  obtain ⟨⟨hM1, hsz⟩, hL, hK⟩ := hQ
  set t := log (P.N : ℝ) with ht
  have ht4 : 10 ^ 4 ≤ t := hL.logN
  have hd : F.d = P.d := hH.1
  have hdn := Params.d_near hP hL
  have hU := hL.U
  have hUl : Ups (P.N : ℝ) ≤ t := Ups_le_log (by linarith [exp_one_lt_d9])
  have hdt : (P.d : ℝ) ≤ t := by linarith
  have hd1 : (1 : ℝ) ≤ P.d := by
    have : (1:ℕ) ≤ P.d := by
      rw [← hd]; exact (by have := hF.2.2.2.1; omega)
    exact_mod_cast this
  -- the discriminant
  have hΔ := discTilde_abs_le hC F hF P.M hM1 (fun i hi => hH.2.1 i (hd ▸ hi))
  rw [hd] at hΔ
  set X : ℝ := (P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2) with hX
  have hlb : 0 ≤ logb 2 (2 * (P.M : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (1:ℝ) ≤ P.M := by exact_mod_cast hM1
                                       linarith)
  have hlog4 : logb 2 (X + 4) ≤ t ^ 2 := by
    have : 2 * (P.d : ℝ) * logb 2 (X + 4) ≤ t ^ 2 := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ P.d) hlb
      linarith
    nlinarith [Real.logb_nonneg (b := 2) (by norm_num) (by
      have : (0:ℝ) ≤ X := by positivity
      linarith : (1:ℝ) ≤ X + 4)]
  have hl2 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl2' : 1 / 2 < log 2 := half_lt_log2
  have hXlog : log (X + 4) ≤ t ^ 2 := by
    have : log (X + 4) = logb 2 (X + 4) * log 2 := by
      rw [Real.logb]; field_simp
    rw [this]
    have h0 := Real.logb_nonneg (b := 2) (by norm_num) (by
      have : (0:ℝ) ≤ X := by positivity
      linarith : (1:ℝ) ≤ X + 4)
    nlinarith
  -- omega bound
  have hω : (((2 * (P.N : ℤ) * discTilde F.θ).natAbs.primeFactors.card : ℕ) : ℝ) ≤ 6 * t ^ 2 := by
    set m := (2 * (P.N : ℤ) * discTilde F.θ).natAbs with hm
    by_cases hm0 : m = 0
    · rw [hm0]; simp; positivity
    have h1 := primeFactors_card_mul_log_two_le hm0
    have hNpos : (0:ℝ) < P.N := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) hP.N_gt)
    have hmR : (m : ℝ) ≤ 2 * P.N * (X + 4) := by
      have : (m : ℝ) = 2 * P.N * |(discTilde F.θ : ℝ)| := by
        rw [hm, Nat.cast_natAbs, Int.cast_abs]; push_cast
        rw [abs_mul, abs_mul]; simp
      rw [this]
      have := abs_nonneg (discTilde F.θ : ℝ)
      nlinarith
    have hmpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have h2 : log m ≤ log 2 + t + log (X + 4) := by
      rw [← Real.log_mul (by norm_num) hNpos.ne', ← Real.log_mul (by positivity) (by
        have : (0:ℝ) ≤ X := by positivity
        linarith)]
      exact Real.log_le_log hmpos hmR
    have ht1 : (1:ℝ) ≤ t := by linarith
    nlinarith
  -- the size of `x`
  have hxpos : (0 : ℝ) < P.xch := by unfold Params.xch; positivity
  set x : ℝ := (P.xch : ℝ) with hxdef
  have hT : 50 * (t + 1) ≤ log x := by
    have hKch : 100 * (t + 1) ≤ (P.Kch : ℝ) := hK
    have : (P.Kch : ℝ) / 2 ≤ log x := by
      rw [hxdef]; unfold Params.xch
      push_cast
      rw [Real.log_pow]
      have := half_lt_log2
      nlinarith [(Nat.cast_nonneg P.Kch : (0 : ℝ) ≤ P.Kch)]
    linarith
  set T := log x with hTdef
  set s := exp (T / 4) with hs_def
  have hxs : x = s ^ 4 := by
    have : s ^ 4 = exp T := by
      rw [hs_def, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [this, hTdef, exp_log hxpos]
  have hsqrt : √x = s ^ 2 := by
    rw [hxs, show s ^ 4 = (s ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hs12 : exp (12 * t) ≤ s := exp_le_exp.2 (by linarith)
  have hs : 64 * exp 22 * t ≤ s := (exp_twelve_ge (by linarith)).trans hs12
  have he22 : 1 ≤ exp 22 := one_le_exp (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have hts : t ≤ s := by nlinarith
  have hs2 : 2 ≤ s := by nlinarith
  have hTs : T ≤ 4 * s := by
    have : log s = T / 4 := by rw [hs_def, log_exp]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    linarith
  have hTpos : 0 < T := by linarith
  have hx4 : 4 ≤ x := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs2 4
    rw [hxs]; norm_num at this; linarith
  have hLi : s ^ 3 / 8 ≤ Li x := by
    have h1 := Li_seg_ge (le_refl (2 : ℝ)) (show (2 : ℝ) ≤ x by linarith)
    rw [Li_two] at h1
    have h2 : s ^ 3 / 8 ≤ (x - 2) / T := by
      rw [le_div_iff₀ hTpos]
      have : s ^ 3 / 8 * T ≤ s ^ 3 / 8 * (4 * s) :=
        mul_le_mul_of_nonneg_left hTs (by positivity)
      have h4 : s ^ 3 / 8 * (4 * s) = x / 2 := by rw [hxs]; ring
      linarith
    linarith
  unfold badCount
  rw [hd, hsqrt]
  have hbd : (P.d : ℝ) * s ^ 2 + P.d * (((2 * (P.N : ℤ) * discTilde F.θ).natAbs.primeFactors.card
      : ℕ) : ℝ) ≤ 7 * t * s ^ 2 := by
    have h1 : (P.d : ℝ) * s ^ 2 ≤ t * s ^ 2 := mul_le_mul_of_nonneg_right hdt (by positivity)
    have h2 : (P.d : ℝ) * (((2 * (P.N : ℤ) * discTilde F.θ).natAbs.primeFactors.card : ℕ) : ℝ)
        ≤ t * (6 * t ^ 2) := mul_le_mul hdt hω (Nat.cast_nonneg _) ht0
    have h3 : t * (6 * t ^ 2) ≤ 6 * (t * s ^ 2) := by
      have h5 : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0 hts 2
      have h6 : t * t ^ 2 ≤ t * s ^ 2 := mul_le_mul_of_nonneg_left h5 ht0
      have e : t * (6 * t ^ 2) = 6 * (t * t ^ 2) := by ring
      linarith
    linarith
  have he : exp (-22 : ℝ) * exp 22 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hfin : exp 22 * (7 * t * s ^ 2) ≤ s ^ 3 / 8 := by
    have h7 : exp 22 * t ≤ s / 64 := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : (0:ℝ) ≤ s ^ 2)
    have e : exp 22 * (7 * t * s ^ 2) = 7 * (exp 22 * t * s ^ 2) := by ring
    have e2 : s / 64 * s ^ 2 = s ^ 3 / 64 := by ring
    have : 0 ≤ s ^ 3 := by positivity
    linarith
  have hpos := exp_pos (-22 : ℝ)
  calc _ ≤ 7 * t * s ^ 2 := hbd
    _ = exp (-22) * (exp 22 * (7 * t * s ^ 2)) := by rw [← mul_assoc, he, one_mul]
    _ ≤ exp (-22) * (s ^ 3 / 8) := mul_le_mul_of_nonneg_left hfin hpos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hLi hpos.le

/-- `x_ch → ∞`. (`K_ch ≥ ½ exp(8Λ̂/15) − 1`, `x_ch = 2^{K_ch}`.) -/
theorem xch_large (X : ℝ) : EvParams fun P => X ≤ (P.xch : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [Kch_ge_polylog (max X 1)] with N hK P hPN hP
  have h := hK P hPN hP
  have hlog : 0 ≤ log (N : ℝ) := Real.log_natCast_nonneg _
  have h1 : X ≤ (P.Kch : ℝ) := by
    have : max X 1 ≤ max X 1 * (log (N : ℝ) + 1) := by
      have := le_max_right X 1
      nlinarith [le_max_left X 1]
    linarith [le_max_left X 1]
  have h2 : (P.Kch : ℝ) ≤ (P.xch : ℝ) := by
    unfold Params.xch
    exact_mod_cast (Nat.lt_two_pow_self).le
  linarith

/-- `ℓ > x_ch/2 ≫ max(Q₀, 2M)`: `c_d ≤ 2M < x_ch/2` and `x_ch ≥ 6`. -/
theorem ell_range : EvParams fun P =>
    (6 : ℝ) ≤ P.xch ∧ 2 * (P.M : ℝ) < P.xch / 2 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, Kch_ge_polylog 100] with N hL hK P hPN hP
  have h := hK P hPN hP
  have hlog : 0 ≤ log (N : ℝ) := Real.log_natCast_nonneg _
  have hKch : 100 * (log (N : ℝ) + 1) ≤ (P.Kch : ℝ) := h
  have hx : (P.Kch : ℝ) / 2 ≤ log (P.xch : ℝ) := by
    unfold Params.xch
    push_cast
    rw [Real.log_pow]
    have := half_lt_log2
    nlinarith [(Nat.cast_nonneg P.Kch : (0 : ℝ) ≤ P.Kch)]
  have hxpos : (0 : ℝ) < P.xch := by unfold Params.xch; positivity
  have hx6 : (6 : ℝ) ≤ P.xch := by
    have h2 : (P.Kch : ℝ) ≤ (P.xch : ℝ) := by
      unfold Params.xch
      exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  refine ⟨hx6, ?_⟩
  obtain ⟨-, hMup, hM1⟩ := Params.M_log (P := P) (by simpa [hPN] using hP) (by simpa [hPN] using hL)
  have hN1 : 1 ≤ log (N : ℝ) := by have := hL.logN; subst hPN; linarith
  have hΛ := Lambda23_le_log hN1
  have hM0 : (0 : ℝ) < P.M := by linarith
  have hlogM : log (4 * (P.M : ℝ)) < log (P.xch : ℝ) := by
    rw [Real.log_mul (by norm_num) hM0.ne']
    have h4 : log (4 : ℝ) ≤ 2 := by
      have : log (4 : ℝ) = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    subst hPN
    linarith
  have := (Real.log_lt_log_iff (by positivity) hxpos).1 hlogM
  linarith

/-- `K_ch ≥ exp(8Λ_{1/3}/15)/8` for large `N`. -/
theorem Kch_ge_exp : EvParams fun P => exp (8 / 15 * Lambda13 P.N) / 8 ≤ P.Kch := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  have hΛ := abs_le.1 hP.Λ13h_near
  obtain ⟨hKch, -⟩ := Params.expWin_bounds hP.Kch_win
  have hA : exp (-(8 / 15)) * exp (8 / 15 * Lambda13 P.N) ≤ exp (8 / 15 * (P.Λ13h : ℝ)) := by
    rw [← exp_add, exp_le_exp]; linarith
  have h1 : 7 / 15 ≤ exp (-(8 / 15) : ℝ) := by linarith [add_one_le_exp (-(8 / 15) : ℝ)]
  have hE : 10 ≤ exp (8 / 15 * Lambda13 P.N) := by
    have := hL.lam
    linarith [add_one_le_exp (8 / 15 * Lambda13 P.N)]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (8 / 15 * Lambda13 P.N)).le
  linarith

/-- `(2d)! ≤ exp(0.35 Λ_{1/3})`. -/
theorem factorial_two_d_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    ((2 * P.d).factorial : ℝ) ≤ exp (0.35 * Lambda13 P.N) := by
  set t := log (P.N : ℝ) with ht
  have ht4 : 10 ^ 4 ≤ t := hL.logN
  have hdn := Params.d_near hP hL
  have hU := hL.U
  have hU3 := Ups_cube_le (x := (P.N : ℝ)) (by linarith [exp_one_lt_d9])
  have hUpos : 0 < Ups (P.N : ℝ) := by linarith
  have hll : 105 ≤ log t := hL.loglog
  have hmul := Ups_mul_loglog (x := (P.N : ℝ)) (by linarith)
  have h2d : ((2 * P.d : ℕ) : ℝ) ≤ Ups (P.N : ℝ) + 4 := by push_cast; linarith
  have h2d0 : (0 : ℝ) < ((2 * P.d : ℕ) : ℝ) := by
    push_cast; linarith
  have hlogU : log (Ups (P.N : ℝ)) ≤ log t / 3 := by
    have : 3 * log (Ups (P.N : ℝ)) ≤ log t := by
      have := Real.log_le_log (by positivity) hU3
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hlog2d : log ((2 * P.d : ℕ) : ℝ) ≤ log t / 3 + 1 / 100 := by
    have h1 : ((2 * P.d : ℕ) : ℝ) ≤ Ups (P.N : ℝ) * (1 + 1 / 100) := by nlinarith
    have := Real.log_le_log h2d0 h1
    rw [Real.log_mul hUpos.ne' (by norm_num)] at this
    have h3 : log (1 + 1 / 100 : ℝ) ≤ 1 / 100 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1 + 1 / 100); linarith
    linarith
  have hfac : ((2 * P.d).factorial : ℝ) ≤ ((2 * P.d : ℕ) : ℝ) ^ (2 * P.d) := by
    exact_mod_cast Nat.factorial_le_pow (2 * P.d)
  have hpow : ((2 * P.d : ℕ) : ℝ) ^ (2 * P.d) =
      exp (((2 * P.d : ℕ) : ℝ) * log ((2 * P.d : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2d0]; ring_nf
  refine hfac.trans (hpow.trans_le (exp_le_exp.2 ?_))
  have hlogt : 0 ≤ log t / 3 + 1 / 100 := by linarith
  have h4 : ((2 * P.d : ℕ) : ℝ) * log ((2 * P.d : ℕ) : ℝ) ≤
      (Ups (P.N : ℝ) + 4) * (log t / 3 + 1 / 100) :=
    mul_le_mul h2d hlog2d (by
      have := Real.log_nonneg (show (1:ℝ) ≤ ((2 * P.d : ℕ) : ℝ) by
        push_cast; linarith)
      exact this) (by linarith)
  have h5 : (Ups (P.N : ℝ) + 4) * (log t / 3 + 1 / 100) ≤ 0.35 * (Ups (P.N : ℝ) * log t) := by
    nlinarith
  rw [← hmul]; linarith


/-- `ln D ∈ [0, 3 (ln N)²]` for `D = 4^d c_d^d |Δ̃|^{d+3}`. -/
theorem logD_bounds (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hsz : 1 ≤ P.M ∧ 2 * (P.d : ℝ) * logb 2 ((P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2)
      + 4) + P.d + P.d * logb 2 (2 * (P.M : ℝ)) ≤ log P.N ^ 2) (hH : CertHyp P F) :
    0 ≤ log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ∧
    log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤ 3 * log P.N ^ 2 := by
  obtain ⟨hM1, hsz⟩ := hsz
  set t := log (P.N : ℝ) with ht
  have ht4 : 10 ^ 4 ≤ t := hL.logN
  have hd : F.d = P.d := hH.1
  have hdn := Params.d_near hP hL
  have hU := hL.U
  have hUl : Ups (P.N : ℝ) ≤ t := Ups_le_log (by linarith [exp_one_lt_d9])
  have hdt : (P.d : ℝ) ≤ t := by linarith
  have hd3 : (3 : ℝ) ≤ P.d := by
    have : 3 ≤ P.d := by rw [← hd]; exact hF.2.2.2.1
    exact_mod_cast this
  have hΔ := discTilde_abs_le hC F hF P.M hM1 (fun i hi => hH.2.1 i (hd ▸ hi))
  rw [hd] at hΔ
  set X : ℝ := (P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2) with hX
  have hM1' : (1 : ℝ) ≤ P.M := by exact_mod_cast hM1
  have hX0 : 0 ≤ X := by positivity
  have hlb : 0 ≤ logb 2 (2 * (P.M : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hl4 : 0 ≤ logb 2 (X + 4) := Real.logb_nonneg (by norm_num) (by linarith)
  have hl2 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  -- `d logb(X+4) ≤ t²/2`, `d logb(2M) ≤ t²`
  have hA : 2 * (P.d : ℝ) * logb 2 (X + 4) ≤ t ^ 2 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ P.d) hlb; linarith
  have hB : (P.d : ℝ) * logb 2 (2 * (P.M : ℝ)) ≤ t ^ 2 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 2 * P.d) hl4
    linarith
  have hlogX : (P.d : ℝ) * log (X + 4) ≤ t ^ 2 / 2 * log 2 := by
    have e : log (X + 4) = logb 2 (X + 4) * log 2 := by rw [Real.logb]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hA hl20.le
    nlinarith
  have hlogM : (P.d : ℝ) * log (2 * (P.M : ℝ)) ≤ t ^ 2 * log 2 := by
    have e : log (2 * (P.M : ℝ)) = logb 2 (2 * (P.M : ℝ)) * log 2 := by
      rw [Real.logb]; field_simp
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB hl20.le
  have hcd1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hF.2.2.2.2.1
  have hcd2 : (F.cd : ℝ) ≤ 2 * P.M := by
    have h1 : F.cd ≤ 2 * (P.M : ℤ) := (le_abs_self _).trans (hH.2.1 F.d hd.le)
    exact_mod_cast h1
  rw [hd]
  by_cases hD0 : discTilde F.θ = 0
  · rw [hD0]; simp
    positivity
  have hΔ1 : (1 : ℝ) ≤ |(discTilde F.θ : ℝ)| := by
    have : (1 : ℤ) ≤ |discTilde F.θ| := Int.one_le_abs hD0
    exact_mod_cast this
  have hpos : 0 < (4 : ℝ) ^ P.d * (F.cd : ℝ) ^ P.d * |(discTilde F.θ : ℝ)| ^ (P.d + 3) := by
    positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  have hlc : log (F.cd : ℝ) ≤ log (2 * (P.M : ℝ)) := Real.log_le_log (by linarith) hcd2
  have hld : log |(discTilde F.θ : ℝ)| ≤ log (X + 4) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlc0 : 0 ≤ log (F.cd : ℝ) := Real.log_nonneg hcd1
  have hld0 : 0 ≤ log |(discTilde F.θ : ℝ)| := Real.log_nonneg hΔ1
  have hl4' : log (4 : ℝ) ≤ 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hl40 : 0 ≤ log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : (P.d : ℝ) * log 4 ≤ t ^ 2 := by nlinarith
  have h2 : (P.d : ℝ) * log (F.cd : ℝ) ≤ t ^ 2 * log 2 :=
    (mul_le_mul_of_nonneg_left hlc (by linarith)).trans hlogM
  have h3 : ((P.d : ℝ) + 3) * log |(discTilde F.θ : ℝ)| ≤ t ^ 2 * log 2 := by
    have h4 : ((P.d : ℝ) + 3) * log |(discTilde F.θ : ℝ)| ≤ 2 * P.d * log (X + 4) :=
      (mul_le_mul_of_nonneg_right (by linarith) hld0).trans
        (mul_le_mul_of_nonneg_left hld (by linarith))
    nlinarith
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- `K_ch/2 ≤ ln x_ch`. -/
theorem Kch_half_le_log (P : Params) : (P.Kch : ℝ) / 2 ≤ log (P.xch : ℝ) := by
  unfold Params.xch
  push_cast
  rw [Real.log_pow]
  have := half_lt_log2
  nlinarith [(Nat.cast_nonneg P.Kch : (0 : ℝ) ≤ P.Kch)]

/-- `ln x_ch` dominates every fixed polylog of `ln N`. -/
theorem logx_polylog (K : ℝ) (k : ℕ) : EvParams fun P =>
    K * (log (P.N : ℝ) + 1) ^ k ≤ log (P.xch : ℝ) / 2 := by
  have hev : EvParams fun P => 32 * |K| * (log (P.N : ℝ) + 1) ^ k ≤
      exp (8 / 15 * Lambda13 P.N) := by
    refine EvParams.of_eventually ?_
    filter_upwards [polylog_le_L13 (32 * |K|) k (δ := 8 / 15) (by norm_num)] with N hK P hPN hP
    subst hPN
    exact hK
  refine (Kch_ge_exp.and hev).mono fun P hP hQ => ?_
  obtain ⟨hKe, hpoly⟩ := hQ
  have h1 := Kch_half_le_log P
  have h3 : K * (log (P.N : ℝ) + 1) ^ k ≤ |K| * (log (P.N : ℝ) + 1) ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by
      have : 0 ≤ log (P.N : ℝ) := Real.log_natCast_nonneg _
      positivity)
  linarith

/-- `A (2d)! · 3 (ln N)² ≤ ln x_ch / 2`: the numerics behind `stark_numeric` and the Stark
step of `cheb_K_close` (`(2d)! = exp((1/3 + o(1))Λ)`, `ln x_ch ≥ exp(8Λ/15)/16`). -/
theorem big_numeric (A : ℝ) : EvParams fun P =>
    A * ((2 * P.d).factorial : ℝ) * (3 * log (P.N : ℝ) ^ 2) ≤ log (P.xch : ℝ) / 2 := by
  set A' : ℝ := max |A| 1 with hA'
  have hA1 : 1 ≤ A' := le_max_right _ _
  have hev : EvParams fun P => LargeN P.N ∧
      96 * A' * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (1 / 10 * Lambda13 P.N) := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN, polylog_le_L13 (96 * A') 2 (δ := 1 / 10) (by norm_num)]
      with N hL hK P hPN hP
    subst hPN
    exact ⟨hL, hK⟩
  refine (Kch_ge_exp.and hev).mono fun P hP hQ => ?_
  obtain ⟨hKe, hL, hpoly⟩ := hQ
  set t := log (P.N : ℝ) with ht
  have ht0 : 0 ≤ t := by linarith [hL.logN]
  have hlx := Kch_half_le_log P
  have hfac := factorial_two_d_le hP hL
  have hΛ0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hexp : exp (0.35 * Lambda13 P.N) * exp (1 / 10 * Lambda13 P.N) ≤
      exp (8 / 15 * Lambda13 P.N) := by
    rw [← exp_add, exp_le_exp]; linarith
  have hfpos : (0 : ℝ) ≤ ((2 * P.d).factorial : ℝ) := by positivity
  have hAA : A ≤ A' := (le_abs_self A).trans (le_max_left _ _)
  have hp1 : 12 * A' * t ^ 2 ≤ exp (1 / 10 * Lambda13 P.N) / 8 := by
    have : t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
    nlinarith
  have h1 : 12 * A' * t ^ 2 * ((2 * P.d).factorial : ℝ) ≤
      exp (1 / 10 * Lambda13 P.N) / 8 * exp (0.35 * Lambda13 P.N) :=
    mul_le_mul hp1 hfac hfpos (by positivity)
  have h3 : exp (1 / 10 * Lambda13 P.N) / 8 * exp (0.35 * Lambda13 P.N) ≤
      exp (8 / 15 * Lambda13 P.N) / 8 := by linarith
  have h4 : A * ((2 * P.d).factorial : ℝ) * (3 * t ^ 2) ≤
      3 * A' * t ^ 2 * ((2 * P.d).factorial : ℝ) := by
    have : A * ((2 * P.d).factorial : ℝ) ≤ A' * ((2 * P.d).factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hAA hfpos
    nlinarith [sq_nonneg t]
  linarith

/-- A zero `β < 1` of `ζ_K` in Stark's box, `K` of odd degree, is `< 1 − 1/(c_St d! ln|Δ_K|)`. -/
theorem stark_odd (E : Type) [Field E] [NumberField E] {cSt : ℝ}
    (hSt : ∀ (E : Type) [Field E] [NumberField E], 1 < Module.finrank ℚ E →
      (∀ β : ℝ, (β : ℂ) ∈ starkBox E → β < 1 → dzeta E β = 0 →
      1 - 1 / (cSt * (Module.finrank ℚ E).factorial * log |(discr E : ℝ)|) ≤ β →
      ∃ F : IntermediateField ℚ E, Module.finrank ℚ F = 2 ∧ dzeta F β = 0))
    (hodd : Odd (Module.finrank ℚ E)) (h1 : 1 < Module.finrank ℚ E)
    (β : ℝ) (hb : (β : ℂ) ∈ starkBox E) (hb1 : β < 1) (hz : dzeta E β = 0) :
    β < 1 - 1 / (cSt * (Module.finrank ℚ E).factorial * log |(discr E : ℝ)|) := by
  by_contra h
  obtain ⟨F, hF2, -⟩ := hSt E h1 β hb hb1 hz (not_lt.1 h)
  have := Module.finrank_mul_finrank ℚ F E
  rw [hF2] at this
  obtain ⟨k, hk⟩ := hodd
  omega

theorem abs_discr_le_D (F : FormField) (hF : F.Hyp) :
    |(discr F.K : ℝ)| ≤ |(discTilde F.θ : ℝ)| := by
  have := ClassBound.abs_discr_le F.θ hF.1
  have h : |((discr F.K : ℤ) : ℝ)| ≤ |((minpoly ℤ F.θ).discr : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast this
  exact h

/-- **Chebotarev for `K/K`** (PDF p. 42, "Because `d` is odd, `K_ι` has no quadratic subfield;
hence Stark's lemma and effective Chebotarev (2.6(5)) applied to `K_ι/K_ι` yield
`|I_ch| = (½ + o(1)) Li(x_ch)`"): the prime ideal counts at `x_ch` and `x_ch/2` are within
`δ Li(x_ch)` of `Li`. Needs `x_ch/2 ≥ exp(10 d (ln |Δ_K|)²)`, Stark (no real zero of `ζ_K` within
`1 − 1/(c_St d! ln |Δ_K|)` of `1`, since `K` has no quadratic subfield) and
`c_St d! ln|Δ_K| ≪ ln x_ch`, error term `x exp(−c d^{-1/2} √ln x) ≪ Li x`. -/
theorem cheb_K_close (hC : ClassicalInputs) {δ : ℝ} (hδ : 0 < δ) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      |cntK F.K P.xch - Li P.xch| ≤ δ * Li P.xch ∧
      |cntK F.K ((P.xch : ℝ) / 2) - Li ((P.xch : ℝ) / 2)| ≤ δ * Li P.xch := by
  obtain ⟨cLO, hcLO, CLO, hCLO, hK, -⟩ := hC.chebotarev
  obtain ⟨cSt, hcSt, hSt⟩ := hC.stark
  set ε : ℝ := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Y₀, hY⟩ := Li_rpow_small hε0
  obtain ⟨T₀, hT⟩ := err_small CLO cLO ε hcLO hε0
  set u0 : ℝ := log (4 / ε) with hu0
  have hev : EvParams fun P => LargeN P.N ∧
      max (2 * Y₀) (max 8 (2 * exp T₀)) ≤ (P.xch : ℝ) := by
    refine EvParams.and (EvParams.of_eventually ?_)
      (xch_large (max (2 * Y₀) (max 8 (2 * exp T₀))))
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN; exact hL
  refine (hev.and (size_numeric.and ((logx_polylog 1 8).and ((logx_polylog 90 5).and
    (big_numeric (|u0| * cSt)))))).mono fun P hP hQ F hF hH => ?_
  obtain ⟨⟨hL, hx⟩, hsz, h8, h5, hbig⟩ := hQ
  set t := log (P.N : ℝ) with ht
  set x : ℝ := (P.xch : ℝ) with hxdef
  have ht0 : 0 ≤ t := by linarith [hL.logN]
  have hx8 : 8 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxY : 2 * Y₀ ≤ x := (le_max_left _ _).trans hx
  have hxT : 2 * exp T₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hd : F.d = P.d := hH.1
  have hd3 : (3 : ℕ) ≤ F.d := hF.2.2.2.1
  have hfd : Module.finrank ℚ F.K = F.d := hF.2.1
  have hdU : (F.d : ℝ) ≤ t := by
    have hdn := Params.d_near hP hL
    have hUl : Ups (P.N : ℝ) ≤ t := Ups_le_log (by linarith [exp_one_lt_d9, hL.logN])
    have := hL.U
    rw [hd]; linarith
  -- discriminant
  have hdisc := abs_discr_le_D F hF
  have hΔt : (1 : ℝ) ≤ |(discTilde F.θ : ℝ)| := by
    have : (1 : ℤ) ≤ |discTilde F.θ| := Int.one_le_abs (discTilde_ne_zero F hF)
    exact_mod_cast this
  have hcd1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hF.2.2.2.2.1
  have hDbig : |(discTilde F.θ : ℝ)| ≤
      4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3) := by
    have h1 : (1 : ℝ) ≤ 4 ^ F.d * (F.cd : ℝ) ^ F.d :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hcd1)
    have h2 : |(discTilde F.θ : ℝ)| ≤ |(discTilde F.θ : ℝ)| ^ (F.d + 3) := by
      calc |(discTilde F.θ : ℝ)| = |(discTilde F.θ : ℝ)| ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hΔt (by omega)
    nlinarith [abs_nonneg (discTilde F.θ : ℝ)]
  obtain ⟨-, hlogD⟩ := logD_bounds hC F hF hP hL hsz hH
  have hlogΔ : log |(discr F.K : ℝ)| ≤ 3 * t ^ 2 := by
    have h2 : 2 < |(discr F.K : ℝ)| := by
      have := NumberField.abs_discr_gt_two (K := F.K) (by rw [hfd]; omega)
      exact_mod_cast this
    calc log |(discr F.K : ℝ)| ≤ log |(discTilde F.θ : ℝ)| :=
          Real.log_le_log (by linarith) hdisc
      _ ≤ log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) :=
          Real.log_le_log (by linarith) hDbig
      _ ≤ 3 * log (P.N : ℝ) ^ 2 := hlogD
  have hΔ2 : 2 < |(discr F.K : ℝ)| := by
    have := NumberField.abs_discr_gt_two (K := F.K) (by rw [hfd]; omega)
    exact_mod_cast this
  have hLΔ : 1 / 2 < log |(discr F.K : ℝ)| := by
    have := Real.log_lt_log (by norm_num) hΔ2
    linarith [half_lt_log2]
  -- the two applications
  have key : ∀ y : ℝ, x / 2 ≤ y → y ≤ x →
      |(primeIdealCount F.K y (fun _ => True) : ℝ) - Li y| ≤ δ * Li y := by
    intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    have hlog : log x / 2 ≤ log y := by
      have h1 : log (x / 2) ≤ log y := Real.log_le_log (by linarith) hy1
      rw [Real.log_div hx0.ne' (by norm_num)] at h1
      have : Real.log 8 ≤ log x := Real.log_le_log (by norm_num) hx8
      have h8' : Real.log 8 = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [half_lt_log2]
    have hYy : Y₀ ≤ y := by linarith
    have hTy : T₀ ≤ log y := by
      rw [Real.le_log_iff_exp_le hy0]; linarith
    have hm1 : (1 : ℝ) ≤ F.d := by exact_mod_cast (by omega : 1 ≤ F.d)
    have hmT : (F.d : ℝ) ≤ (log y) ^ ((1 : ℝ) / 8) := by
      have h1 : ((t + 1) ^ 8 : ℝ) ≤ log y := by linarith
      have h2 : (F.d : ℝ) ≤ t + 1 := by linarith
      have h3 : t + 1 = ((t + 1) ^ 8) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc (F.d : ℝ) ≤ t + 1 := h2
        _ = ((t + 1) ^ 8) ^ ((1 : ℝ) / 8) := h3
        _ ≤ (log y) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hexp : exp (10 * (F.d : ℝ) * (log |(discr F.K : ℝ)|) ^ 2) ≤ y := by
      have : 10 * (F.d : ℝ) * (log |(discr F.K : ℝ)|) ^ 2 ≤ log y := by
        have hL0 : 0 ≤ log |(discr F.K : ℝ)| := by linarith
        have h1 : (log |(discr F.K : ℝ)|) ^ 2 ≤ (3 * t ^ 2) ^ 2 :=
          pow_le_pow_left₀ hL0 hlogΔ 2
        have h2 : 10 * (F.d : ℝ) * (log |(discr F.K : ℝ)|) ^ 2 ≤ 10 * t * (3 * t ^ 2) ^ 2 := by
          have : (F.d : ℝ) * (log |(discr F.K : ℝ)|) ^ 2 ≤ t * (3 * t ^ 2) ^ 2 :=
            mul_le_mul hdU h1 (by positivity) ht0
          linarith
        have h3 : 10 * t * (3 * t ^ 2) ^ 2 ≤ 90 * (t + 1) ^ 5 := by
          have e : 10 * t * (3 * t ^ 2) ^ 2 = 90 * t ^ 5 := by ring
          rw [e]
          have : t ^ 5 ≤ (t + 1) ^ 5 := pow_le_pow_left₀ ht0 (by linarith) 5
          linarith
        linarith
      rw [← Real.exp_log hy0]; exact exp_le_exp.2 this
    have hexp' : exp (10 * (Module.finrank ℚ F.K : ℝ) * (log |(discr F.K : ℝ)|) ^ 2) ≤ y := by
      rw [hfd]; exact hexp
    have hch := hK F.K (by rw [hfd]; omega) y hexp'
    rw [hfd] at hch
    have herr := hT y (F.d : ℝ) hy0 hm1 hTy hmT
    have hLi0 : 0 ≤ Li y := Li_nonneg (by linarith)
    have hodd : Odd (Module.finrank ℚ F.K) := by rw [hfd]; exact hF.2.2.1
    set Q : ℝ := cSt * ((2 * F.d).factorial : ℝ) * (3 * t ^ 2) with hQdef
    have hfpos : (0 : ℝ) < ((2 * F.d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have ht2 : 0 < t := by linarith [hL.logN]
    have hQ0 : 0 < Q := by positivity
    have hexc : exceptionalTerm F.K y ≤ ε * Li y := by
      apply exceptionalTerm_le F.K (mul_nonneg hε0.le hLi0)
      intro β hb hb1 hz
      have hβ := stark_odd F.K (cSt := cSt) (fun E _ _ h => (hSt E h).2.2) hodd
        (by rw [hfd]; omega) β hb hb1 hz
      rw [hfd] at hβ
      have hb' : 1 - 1 / (4 * log |(discr F.K : ℝ)|) ≤ β := by
        have := hb.1; simpa [starkBox] using this
      have hβ2 : 1 / 2 ≤ β := by
        have : 1 / (4 * log |(discr F.K : ℝ)|) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hLpos : 0 < log |(discr F.K : ℝ)| := by linarith
      have hdf : ((F.d).factorial : ℝ) ≤ ((2 * F.d).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hden : cSt * ((F.d).factorial : ℝ) * log |(discr F.K : ℝ)| ≤ Q := by
        have h1 : cSt * ((F.d).factorial : ℝ) ≤ cSt * ((2 * F.d).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hdf hcSt.le
        have h2 : 0 ≤ cSt * ((F.d).factorial : ℝ) := by positivity
        calc _ ≤ cSt * ((2 * F.d).factorial : ℝ) * log |(discr F.K : ℝ)| :=
              mul_le_mul_of_nonneg_right h1 hLpos.le
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogΔ (by positivity)
      have hden0 : 0 < cSt * ((F.d).factorial : ℝ) * log |(discr F.K : ℝ)| := by
        have : (0 : ℝ) < ((F.d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        positivity
      have hη : 1 / Q ≤ 1 - β := by
        have h1 : 1 / Q ≤ 1 / (cSt * ((F.d).factorial : ℝ) * log |(discr F.K : ℝ)|) :=
          one_div_le_one_div_of_le hden0 hden
        linarith
      have hu : u0 ≤ (1 - β) * log y := by
        have h1 : |u0| ≤ log y / Q := by
          rw [le_div_iff₀ hQ0]
          have : |u0| * Q = |u0| * cSt * ((2 * P.d).factorial : ℝ) * (3 * t ^ 2) := by
            rw [hQdef, hd]; ring
          linarith
        have h2 : log y / Q = 1 / Q * log y := by ring
        have hlx0 : 0 ≤ log x := Real.log_nonneg (by linarith)
        have h3 : 1 / Q * log y ≤ (1 - β) * log y :=
          mul_le_mul_of_nonneg_right hη (by linarith)
        linarith [le_abs_self u0]
      exact hY y β hYy hβ2 hb1.le hu
    have h1 := hch
    calc _ ≤ exceptionalTerm F.K y + CLO * y *
          exp (-cLO * (F.d : ℝ) ^ (-(1 : ℝ) / 2) * √(log y)) := hch
      _ ≤ ε * Li y + ε * Li y := add_le_add hexc herr
      _ = δ * Li y := by rw [hε]; ring
  have hLi2 : Li (x / 2) ≤ Li x := Li_mono (by linarith) (by linarith)
  have hLx : 0 ≤ Li x := Li_nonneg (by linarith)
  refine ⟨key x (by linarith) le_rfl, ?_⟩
  have := key (x / 2) le_rfl (by linarith)
  have hδL : δ * Li (x / 2) ≤ δ * Li x := mul_le_mul_of_nonneg_left hLi2 hδ.le
  exact (show |cntK F.K (x / 2) - Li (x / 2)| ≤ δ * Li (x / 2) from this).trans hδL

/-- A representative of a class `q ≠ 1` is not a square in `K`. -/
theorem nonsq_of_ne_one (F : FormField) (hF : F.Hyp) (q : modSquares (F.VA' hF)) (hq : q ≠ 1)
    (x : F.VA' hF) (hx : (QuotientGroup.mk x : modSquares (F.VA' hF)) = q) :
    ∀ z : F.K, z ^ 2 ≠ ((x : F.Kˣ) : F.K) := by
  intro z hz
  apply hq
  rw [← hx]
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ?_)
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : ((x : F.Kˣ) : F.K) = 0 := by rw [← hz]; ring
    exact (x : F.Kˣ).ne_zero this
  rw [mem_sqSub]
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- If `𝔏 = (ℓ, θ − s)`, `(ℓ, s) ∈ I_ch`, is inert in `L = K(√x₀)`, then `χ̄_{ℓ,s}(x₀) ≠ 1`. -/
theorem inert_charVal_ne_one (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) {N xch ℓ s : ℕ}
    (h : (ℓ, s) ∈ F.Ich N xch) (hx : (6 : ℝ) ≤ xch) (x₀ : F.Kˣ)
    (L : Type) [Field L] [NumberField L] [Algebra F.K L] (hfr : Module.finrank F.K L = 2)
    (hnsq : ∀ w : F.K, w ^ 2 ≠ (x₀ : F.K))
    (y : L) (hy : y ^ 2 = algebraMap F.K L (x₀ : F.K))
    (hinert : ((F.charIdeal ℓ s).map (algebraMap (𝓞 F.K) (𝓞 L))).IsPrime) :
    F.charVal ℓ s (x₀ : F.K) ≠ 1 := by
  obtain ⟨Q, hQ, -, hp, h1, h2, -, hQ2⟩ := Ich_quad hC F hF h
  have : Fact ℓ.Prime := ⟨hp⟩
  have hℓ4 : 4 ≤ ℓ := by
    have : (3 : ℝ) ≤ ((xch / 2 : ℕ) : ℝ) := by
      have : 6 ≤ xch := by exact_mod_cast hx
      exact_mod_cast (by omega : 3 ≤ xch / 2)
    have h3 : 3 ≤ xch / 2 := by exact_mod_cast this
    omega
  have hmax : Q.𝔏.IsMaximal := Q.isPrime_𝔏.isMaximal Q.ne_bot_𝔏
  have h2𝔏 : (2 : 𝓞 F.K) ∉ Q.𝔏 := by
    rw [Q.mem_iff]
    intro h0
    simp only [map_ofNat] at h0
    have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hinert' : (Q.𝔏.map (algebraMap (𝓞 F.K) (𝓞 L))).IsPrime := by rw [hQ]; exact hinert
  have hx0 : (x₀ : F.K) ≠ 0 := x₀.ne_zero
  obtain ⟨k, a, b, hrep⟩ := Q.rep (x₀ : F.K) hx0
  have hq : F.charVal ℓ s (x₀ : F.K) = qchar ℓ Q.𝔏 (x₀ : F.K) := by
    unfold FormField.charVal; rw [hQ]
  rw [hq, Q.qchar_eq hrep]
  obtain ⟨ha, hb, hxk⟩ := hrep
  have hl : (ℓ : F.K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hb0 : (b : F.K) ≠ 0 := by exact_mod_cast Q.ne_zero_of_not_mem hb
  have hab : a * b ∉ Q.𝔏 := fun hm => (Q.isPrime_𝔏.mem_or_mem hm).elim ha hb
  have hxeq : (x₀ : F.K) = (a : F.K) / b * (ℓ : F.K) ^ k := by
    rw [← hxk, mul_assoc, ← zpow_add₀ hl]; simp
  rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
  · -- even: `z² = a b`
    set z : L := y * algebraMap F.K L ((b : F.K) * (ℓ : F.K) ^ (-j)) with hz
    have hz2 : z ^ 2 = algebraMap F.K L (((a * b : 𝓞 F.K)) : F.K) := by
      rw [hz, mul_pow, hy, ← map_pow, ← map_mul]
      congr 1
      have ht : (ℓ : F.K) ^ j ≠ 0 := zpow_ne_zero _ hl
      have hk : (ℓ : F.K) ^ k = (ℓ : F.K) ^ j * (ℓ : F.K) ^ j := by
        rw [hj, two_mul, zpow_add₀ hl]
      rw [hxeq, hk, mul_pow, zpow_neg]
      push_cast
      field_simp
    have hns : ¬ ∃ w : F.K, w ^ 2 = ((a * b : 𝓞 F.K) : F.K) := by
      rintro ⟨w, hw⟩
      have ht : (b : F.K) * (ℓ : F.K) ^ (-j) ≠ 0 := mul_ne_zero hb0 (zpow_ne_zero _ hl)
      have hsq : (z - algebraMap F.K L w) * (z + algebraMap F.K L w) = 0 := by
        have : z ^ 2 = algebraMap F.K L w ^ 2 := by rw [hz2, ← hw, map_pow]
        linear_combination this
      have hyz : y = z * algebraMap F.K L ((b : F.K) * (ℓ : F.K) ^ (-j))⁻¹ := by
        rw [hz, mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, mul_one]
      rcases mul_eq_zero.1 hsq with h0 | h0
      · have hzw : z = algebraMap F.K L w := sub_eq_zero.1 h0
        refine hnsq (w * ((b : F.K) * (ℓ : F.K) ^ (-j))⁻¹) ?_
        apply (algebraMap F.K L).injective
        rw [map_pow, map_mul, ← hzw, ← hyz, hy]
      · have hzw : z = -algebraMap F.K L w := eq_neg_of_add_eq_zero_left h0
        refine hnsq (-w * ((b : F.K) * (ℓ : F.K) ^ (-j))⁻¹) ?_
        apply (algebraMap F.K L).injective
        rw [map_pow, map_mul, map_neg, ← hzw, ← hyz, hy]
    have hno := (inert_iff_nonsquare hC Q.𝔏 h2𝔏 (a * b) hab hns hfr z hz2).1 hinert'
    have hqc := Q.qc_cond ⟨ha, hb, hxk⟩
    rw [if_neg hno] at hqc
    rw [← hqc]; norm_num
  · -- odd: `z² = ℓ a b`
    set z : L := y * algebraMap F.K L ((b : F.K) * (ℓ : F.K) ^ (-j)) with hz
    have hz2 : z ^ 2 = algebraMap F.K L ((((ℓ : 𝓞 F.K) * (a * b) : 𝓞 F.K)) : F.K) := by
      rw [hz, mul_pow, hy, ← map_pow, ← map_mul]
      congr 1
      have ht : (ℓ : F.K) ^ j ≠ 0 := zpow_ne_zero _ hl
      have hk : (ℓ : F.K) ^ k = (ℓ : F.K) ^ j * (ℓ : F.K) ^ j * (ℓ : F.K) := by
        rw [hj, zpow_add₀ hl, zpow_one, two_mul, zpow_add₀ hl]
      rw [hxeq, hk, mul_pow, zpow_neg]
      push_cast
      field_simp
    exact absurd hinert' (not_inert_of_odd_ord hC Q.𝔏 h2𝔏 (ℓ : 𝓞 F.K) (a * b) Q.ℓ_mem hQ2
      hab hfr z hz2)

/-- **Inert bridge** (PDF p. 42, "Proof of (3)": `χ̄_{ℓ,s}([x]) = −1` iff `𝔏` is inert in
`L_{[x]}/K_ι`): for `q ≠ 1` with representative `x₀` (a non-square), `L = K(√x₀)`; the inert primes
`𝔭` of norm in `(x/2, x]` are, up to `badCount`, the `(ℓ, s) ∈ I_ch` with `χ̄_{ℓ,s}(x₀) = −1`,
which are not in `kerSet q`. Uses: `ℓ > c_d` so `ord_𝔏(x₀)` is even (`x₀ ∈ V′_A`, P2.5(1)),
`ℓ ∤ 2Δ̃`, and Dedekind–Kummer for `L/K` at `𝔏`. -/
theorem inert_bridge (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) (N xch : ℕ) (hN : N ≠ 0) (hx : (6 : ℝ) ≤ xch)
    (hcd : (F.cd : ℝ) < xch / 2) (q : modSquares (F.VA' hF)) (hq : q ≠ 1) (x₀ : F.VA' hF)
    (hx₀ : (QuotientGroup.mk x₀ : modSquares (F.VA' hF)) = q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F.K L),
      Module.finrank F.K L = 2 ∧ (∃ y : L, y ^ 2 = algebraMap F.K L ((x₀ : F.Kˣ) : F.K)) ∧
      cntInert F.K L xch - cntInert F.K L ((xch : ℝ) / 2) ≤
        ((F.Ich N xch \ kerSet F hF (F.Ich N xch) q).card : ℝ) + badCount F N xch := by
  classical
  have hnsq := nonsq_of_ne_one F hF q hq x₀ hx₀
  obtain ⟨L, iF, iN, iA, hfr, y, hy⟩ := exists_sqrt_ext F.K _ hnsq
  refine ⟨L, iF, iN, iA, hfr, ⟨y, hy⟩, ?_⟩
  have h := cnt_diff_le hC F hF N xch hN (fun 𝔭 => (𝔭.map (algebraMap (𝓞 F.K) (𝓞 L))).IsPrime)
  unfold cntInert
  refine h.trans ?_
  gcongr
  intro ls hls
  obtain ⟨hmem, hin⟩ := Finset.mem_filter.1 hls
  refine Finset.mem_sdiff.2 ⟨hmem, fun hk => ?_⟩
  have h1 := ((mem_kerSet F hF).1 hk).2 x₀ hx₀
  exact inert_charVal_ne_one hC F hF hmem hx (x₀ : F.Kˣ) L hfr hnsq y hy hin h1

/-- **Chebotarev for `L/K`** (PDF p. 43, "any real zero `β` of `ζ_L` obeys `β < 1 − 20/ln x_ch`,
so `Li(x_ch^β) ≤ (e^{−20} + o(1)) Li(x_ch)`; effective Chebotarev on `L/K` gives …"): for a
quadratic `L = K(√x₀)`, `x₀ ∈ V′_A` non-square (so `|Δ_L| ≤ 4^d c_d^d |Δ̃|^{d+3}` by L5.1(2)),
without real zeros in `[1 − 20/ln x_ch, 1)`, the inert counts at `x_ch` and `x_ch/2` are within
`(e^{−20}/2 + δ) Li(x_ch)` of `Li/2`. -/
theorem cheb_L_close (hC : ClassicalInputs) {δ : ℝ} (hδ : 0 < δ) : EvParams fun P =>
    ∀ (F : FormField) (hF : F.Hyp), CertHyp P F → ∀ (x₀ : F.Kˣ), x₀ ∈ F.VA' hF → x₀ ∉ sqSub F.Kˣ →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra F.K L], Module.finrank F.K L = 2 →
        (∃ y : L, y ^ 2 = algebraMap F.K L (x₀ : F.K)) →
        (∀ β : ℝ, 1 - 20 / log P.xch ≤ β → β < 1 → dzeta L β ≠ 0) →
        |cntInert F.K L P.xch - Li P.xch / 2| ≤ (exp (-20) / 2 + δ) * Li P.xch ∧
        |cntInert F.K L ((P.xch : ℝ) / 2) - Li ((P.xch : ℝ) / 2) / 2| ≤
          (exp (-20) / 2 + δ) * Li P.xch := by
  obtain ⟨cLO, hcLO, CLO, hCLO, -, hK⟩ := hC.chebotarev
  set ε : ℝ := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Y₀, hY⟩ := Li_exp20 hε0
  obtain ⟨T₀, hT⟩ := err_small CLO cLO ε hcLO hε0
  have hev : EvParams fun P => LargeN P.N ∧
      max (2 * Y₀) (max 8 (2 * exp T₀)) ≤ (P.xch : ℝ) := by
    refine EvParams.and (EvParams.of_eventually ?_)
      (xch_large (max (2 * Y₀) (max 8 (2 * exp T₀))))
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN; exact hL
  refine (hev.and (size_numeric.and ((logx_polylog 256 8).and
    (logx_polylog 180 5)))).mono fun P hP hQ F hF hH x₀ hx₀ hnsq L _ _ _ hfr hy hnz => ?_
  obtain ⟨⟨hL, hx⟩, hsz, h8, h5⟩ := hQ
  set t := log (P.N : ℝ) with ht
  set x : ℝ := (P.xch : ℝ) with hxdef
  have ht0 : 0 ≤ t := by linarith [hL.logN]
  have hx8 : 8 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxY : 2 * Y₀ ≤ x := (le_max_left _ _).trans hx
  have hxT : 2 * exp T₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hd : F.d = P.d := hH.1
  have hd3 : (3 : ℕ) ≤ F.d := hF.2.2.2.1
  have hdU : (F.d : ℝ) ≤ t := by
    have hdn := Params.d_near hP hL
    have hUl : Ups (P.N : ℝ) ≤ t := Ups_le_log (by linarith [exp_one_lt_d9, hL.logN])
    have := hL.U
    rw [hd]; linarith
  obtain ⟨-, -, hrel⟩ := lemma_5_1_2 hC F hF
  obtain ⟨hfrQ, hdiscL⟩ := hrel (x₀ : F.Kˣ) hx₀ hnsq L hfr hy
  have hΔt : (1 : ℝ) ≤ |(discTilde F.θ : ℝ)| := by
    have : (1 : ℤ) ≤ |discTilde F.θ| := Int.one_le_abs (discTilde_ne_zero F hF)
    exact_mod_cast this
  have hcd1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hF.2.2.2.2.1
  have hDbig : 1 ≤ 4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3) := by
    have h1 : (1 : ℝ) ≤ 4 ^ F.d * (F.cd : ℝ) ^ F.d :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hcd1)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hΔt)
  obtain ⟨-, hlogD⟩ := logD_bounds hC F hF hP hL hsz hH
  have hΔ2 : 2 < |(discr L : ℝ)| := by
    have := NumberField.abs_discr_gt_two (K := L) (by rw [hfrQ]; omega)
    exact_mod_cast this
  have hlogΔ : log |(discr L : ℝ)| ≤ 3 * t ^ 2 :=
    (Real.log_le_log (by linarith) hdiscL).trans hlogD
  have hLΔ : 1 / 2 < log |(discr L : ℝ)| := by
    have := Real.log_lt_log (by norm_num) hΔ2
    linarith [half_lt_log2]
  have key : ∀ y : ℝ, x / 2 ≤ y → y ≤ x →
      |(primeIdealCount F.K y (fun 𝔭 => (𝔭.map (algebraMap (𝓞 F.K) (𝓞 L))).IsPrime) : ℝ) -
        Li y / 2| ≤ (exp (-20) / 2 + δ) * Li x := by
    intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    have hlog : log x / 2 ≤ log y := by
      have h1 : log (x / 2) ≤ log y := Real.log_le_log (by linarith) hy1
      rw [Real.log_div hx0.ne' (by norm_num)] at h1
      have : Real.log 8 ≤ log x := Real.log_le_log (by norm_num) hx8
      have h8' : Real.log 8 = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [half_lt_log2]
    have hTy : T₀ ≤ log y := by
      rw [Real.le_log_iff_exp_le hy0]; linarith
    have hm1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
      rw [hfrQ]; exact_mod_cast (by omega : 1 ≤ 2 * F.d)
    have hmT : (Module.finrank ℚ L : ℝ) ≤ (log y) ^ ((1 : ℝ) / 8) := by
      have h1 : (2 * (t + 1)) ^ 8 ≤ log y := by
        have : (2 * (t + 1)) ^ 8 = 256 * (t + 1) ^ 8 := by ring
        linarith
      have h2 : (Module.finrank ℚ L : ℝ) ≤ 2 * (t + 1) := by
        rw [hfrQ]; push_cast; linarith
      have h3 : 2 * (t + 1) = ((2 * (t + 1)) ^ 8) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc (Module.finrank ℚ L : ℝ) ≤ 2 * (t + 1) := h2
        _ = ((2 * (t + 1)) ^ 8) ^ ((1 : ℝ) / 8) := h3
        _ ≤ (log y) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hexp : exp (10 * (Module.finrank ℚ L : ℝ) * (log |(discr L : ℝ)|) ^ 2) ≤ y := by
      have : 10 * (Module.finrank ℚ L : ℝ) * (log |(discr L : ℝ)|) ^ 2 ≤ log y := by
        have hL0 : 0 ≤ log |(discr L : ℝ)| := by linarith
        have h1 : (log |(discr L : ℝ)|) ^ 2 ≤ (3 * t ^ 2) ^ 2 :=
          pow_le_pow_left₀ hL0 hlogΔ 2
        have h0 : (Module.finrank ℚ L : ℝ) ≤ 2 * t := by
          rw [hfrQ]; push_cast; linarith
        have h2 : 10 * (Module.finrank ℚ L : ℝ) * (log |(discr L : ℝ)|) ^ 2 ≤
            10 * (2 * t) * (3 * t ^ 2) ^ 2 := by
          have : (Module.finrank ℚ L : ℝ) * (log |(discr L : ℝ)|) ^ 2 ≤
              (2 * t) * (3 * t ^ 2) ^ 2 :=
            mul_le_mul h0 h1 (by positivity) (by positivity)
          linarith
        have h3 : 10 * (2 * t) * (3 * t ^ 2) ^ 2 ≤ 180 * (t + 1) ^ 5 := by
          have e : 10 * (2 * t) * (3 * t ^ 2) ^ 2 = 180 * t ^ 5 := by ring
          rw [e]
          have : t ^ 5 ≤ (t + 1) ^ 5 := pow_le_pow_left₀ ht0 (by linarith) 5
          linarith
        linarith
      rw [← Real.exp_log hy0]; exact exp_le_exp.2 this
    have hch := hK F.K L hfr y hexp
    have herr := hT y (Module.finrank ℚ L : ℝ) hy0 hm1 hTy hmT
    have hLix : Li y ≤ Li x := Li_mono (by linarith) hy2
    have hLi0 : 0 ≤ Li y := Li_nonneg (by linarith)
    have hLx0 : 0 ≤ Li x := by linarith
    have hexc : exceptionalTerm L y ≤ (exp (-20) + ε) * Li x := by
      apply exceptionalTerm_le L (mul_nonneg (by positivity) hLx0)
      intro β hb hb1 hz
      have hb' : 1 - 1 / (4 * log |(discr L : ℝ)|) ≤ β := by
        have := hb.1; simpa [starkBox] using this
      have hβ2 : 1 / 2 ≤ β := by
        have : 1 / (4 * log |(discr L : ℝ)|) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hβx : β < 1 - 20 / log (P.xch : ℝ) := by
        by_contra hcon
        exact hnz β (not_lt.1 hcon) hb1 hz
      have hlogx : 0 < log x := by
        have := Real.log_pos (show (1 : ℝ) < x by linarith); exact this
      have hxe : x ^ β ≤ x * exp (-20) := by
        have h1 : x ^ β ≤ x ^ (1 - 20 / log x) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hβx.le
        have h2 : x ^ (1 - 20 / log x) = x * exp (-20) := by
          rw [Real.rpow_def_of_pos hx0, show log x * (1 - 20 / log x) = log x + (-20) by
            field_simp; ring, Real.exp_add, Real.exp_log hx0]
        linarith
      have hyx : y ^ β ≤ x ^ β := Real.rpow_le_rpow hy0.le hy2 (by linarith)
      have hs : 2 ≤ y ^ β := by
        have h1 : √y ≤ y ^ β := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hβ2
        have h2 : (2 : ℝ) ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
        linarith
      calc Li (y ^ β) ≤ Li (x * exp (-20)) := Li_mono hs (hyx.trans hxe)
        _ ≤ (exp (-20) + ε) * Li x := hY x (by linarith)
    have hLy : Li y / 2 ≤ Li x / 2 := by linarith
    have herr' : CLO * y * exp (-cLO * (Module.finrank ℚ L : ℝ) ^ (-(1 : ℝ) / 2) * √(log y)) ≤
        ε * Li x := herr.trans (mul_le_mul_of_nonneg_left hLix hε0.le)
    calc _ ≤ exceptionalTerm L y / 2 + CLO * y *
          exp (-cLO * (Module.finrank ℚ L : ℝ) ^ (-(1 : ℝ) / 2) * √(log y)) := hch
      _ ≤ (exp (-20) + ε) * Li x / 2 + ε * Li x := by linarith
      _ ≤ (exp (-20) / 2 + δ) * Li x := by
        have : 0 ≤ Li x := hLx0
        rw [hε]; nlinarith
  have hLi2 : Li (x / 2) ≤ Li x := Li_mono (by linarith) (by linarith)
  refine ⟨key x (by linarith) le_rfl, ?_⟩
  have := key (x / 2) le_rfl (by linarith)
  exact this

/-- **Stark numerics** (PDF p. 42, "`c_St (2d)! ln|Δ_L| = L_N(1/3, 1/3 + o(1)) ≪ (1/20) ln x_ch`
(since `1/3 < 8/15`)", and `|D| ≤ |Δ_L|^{1/d} ≤ Z_Q`): with `D = 4^d c_d^d |Δ̃|^{d+3}` the
bound of L5.1(2) on `|Δ_L|`, `max(80, 20 c_St (2d)!) ln D ≤ ln x_ch` and `ln D ≤ d (ln N)²`.
Generalised (2026-11-27, hypothesis `F.Hyp` added) — false without it (`Δ̃` unconstrained);
the only use has `F.Hyp` in scope. -/
theorem stark_numeric (hC : ClassicalInputs) (cSt : ℝ) : EvParams fun P =>
    ∀ F : FormField, F.Hyp → CertHyp P F →
      max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) *
        log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤ log P.xch ∧
      log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤
        F.d * log P.N ^ 2 := by
  set c : ℝ := max cSt 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hev : EvParams fun P => LargeN P.N ∧
      3840 * c * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (1 / 10 * Lambda13 P.N) := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN, polylog_le_L13 (3840 * c) 2 (δ := 1 / 10) (by norm_num)]
      with N hL hK P hPN hP
    subst hPN
    exact ⟨hL, hK⟩
  refine (size_numeric.and (Kch_ge_exp.and hev)).mono fun P hP hQ F hF hH => ?_
  obtain ⟨hsz, hKe, hL, hpoly⟩ := hQ
  have hb := logD_bounds hC F hF hP hL hsz hH
  have hd : F.d = P.d := hH.1
  have hd3 : (3 : ℝ) ≤ P.d := by
    have : 3 ≤ P.d := by rw [← hd]; exact hF.2.2.2.1
    exact_mod_cast this
  set t := log (P.N : ℝ) with ht
  have ht0 : 0 ≤ t := by linarith [hL.logN]
  rw [hd] at hb ⊢
  obtain ⟨hb0, hb1⟩ := hb
  refine ⟨?_, ?_⟩
  swap
  · nlinarith [sq_nonneg t]
  have hlx : P.Kch / 2 ≤ log (P.xch : ℝ) := by
    unfold Params.xch
    push_cast
    rw [Real.log_pow]
    have := half_lt_log2
    nlinarith [(Nat.cast_nonneg P.Kch : (0 : ℝ) ≤ P.Kch)]
  have hfac := factorial_two_d_le hP hL
  have hf1 : (1 : ℝ) ≤ ((2 * P.d).factorial : ℝ) := Nat.one_le_cast.2 (Nat.factorial_pos _)
  have hmax : max 80 (20 * cSt * ((2 * P.d).factorial : ℝ)) ≤ 80 * c * (2 * P.d).factorial := by
    refine max_le ?_ ?_
    · nlinarith
    · have : cSt ≤ c := le_max_left _ _
      nlinarith
  have hΛ0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hexp : exp (0.35 * Lambda13 P.N) * exp (1 / 10 * Lambda13 P.N) ≤
      exp (8 / 15 * Lambda13 P.N) := by
    rw [← exp_add, exp_le_exp]; linarith
  have hcp : 0 ≤ (240 : ℝ) * c := by linarith
  have hp1 : 240 * c * t ^ 2 ≤ exp (1 / 10 * Lambda13 P.N) / 16 := by
    have : t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
    nlinarith
  have hfpos : (0 : ℝ) ≤ ((2 * P.d).factorial : ℝ) := by positivity
  have h1 : 240 * c * t ^ 2 * ((2 * P.d).factorial : ℝ) ≤
      exp (1 / 10 * Lambda13 P.N) / 16 * exp (0.35 * Lambda13 P.N) :=
    mul_le_mul hp1 hfac hfpos (by positivity)
  have hmm : max 80 (20 * cSt * ((2 * P.d).factorial : ℝ)) * log
      (4 ^ P.d * (F.cd : ℝ) ^ P.d * |(discTilde F.θ : ℝ)| ^ (P.d + 3)) ≤
      80 * c * (2 * P.d).factorial * (3 * t ^ 2) :=
    mul_le_mul hmax hb1 hb0 (by positivity)
  have h2 : 80 * c * ((2 * P.d).factorial : ℝ) * (3 * t ^ 2) =
      240 * c * t ^ 2 * ((2 * P.d).factorial : ℝ) := by ring
  have h3 : exp (1 / 10 * Lambda13 P.N) / 16 * exp (0.35 * Lambda13 P.N) ≤
      exp (8 / 15 * Lambda13 P.N) / 16 := by linarith
  linarith

/-- Per-class datum of the Stark step: the real primitive character `χ` (conductor `m`) attached
to the quadratic subfield `F' ⊂ L = K(√x₀)` of a representative `x₀` of `q`. -/
def QData (F : FormField) (hF : F.Hyp) (q : modSquares (F.VA' hF)) (m : ℕ+)
    (χ : DirichletCharacter ℂ (m : ℕ)) : Prop :=
  ∃ (x₀ : F.VA' hF) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F.K L),
    (QuotientGroup.mk x₀ : modSquares (F.VA' hF)) = q ∧ Module.finrank F.K L = 2 ∧
    (∃ y : L, y ^ 2 = algebraMap F.K L ((x₀ : F.Kˣ) : F.K)) ∧
    ∃ F' : IntermediateField ℚ L, Module.finrank ℚ F' = 2 ∧
      ∀ s : ℂ, s ≠ 1 → dzeta F' s = riemannZeta s * χ.LFunction s

/-- Injectivity: the datum `(m, χ)` determines `q ≠ 1` (Kummer theory; `d` odd). -/
theorem qdata_inj (hC : ClassicalInputs)
    (hZ : DedekindZetaContinuation) (F : FormField) (hF : F.Hyp)
    (q q' : modSquares (F.VA' hF)) (hq : q ≠ 1) (hq' : q' ≠ 1) (m : ℕ+)
    (χ : DirichletCharacter ℂ (m : ℕ)) (h : QData F hF q m χ) (h' : QData F hF q' m χ) :
    q = q' := by
  obtain ⟨x₁, L₁, _, _, _, hx₁, hfr₁, ⟨y₁, hy₁⟩, F₁, hF₁, hz₁⟩ := h
  obtain ⟨x₂, L₂, _, _, _, hx₂, hfr₂, ⟨y₂, hy₂⟩, F₂, hF₂, hz₂⟩ := h'
  have hodd : Odd (Module.finrank ℚ F.K) := by rw [hF.2.1]; exact hF.2.2.1
  have hn₁ := nonsq_of_ne_one F hF q hq x₁ hx₁
  have hn₂ := nonsq_of_ne_one F hF q' hq' x₂ hx₂
  -- isomorphism of the quadratic subfields
  obtain ⟨σ⟩ := quad_iso_of_dzeta_eq hC hZ hF₁ hF₂ (fun s hs => by
    rw [hz₁ s hs, hz₂ s hs])
  obtain ⟨a, haQ, r, har⟩ := quad_elt (E := ↥F₁) hF₁
  have hst₁ : IsScalarTower ℚ F.K L₁ := IsScalarTower.of_algebraMap_eq (fun q => by
    simp [eq_ratCast])
  have hst₂ : IsScalarTower ℚ F.K L₂ := IsScalarTower.of_algebraMap_eq (fun q => by
    simp [eq_ratCast])
  have ha₁ : (F₁.val a) ^ 2 = algebraMap ℚ L₁ r := by
    rw [← map_pow, har]; simp
  have haQ₁ : ∀ q : ℚ, F₁.val a ≠ algebraMap ℚ L₁ q := by
    intro q hq
    apply haQ q
    refine F₁.val.injective ?_
    simpa using hq
  have hσa : (F₂.val (σ a)) ^ 2 = algebraMap ℚ L₂ r := by
    rw [← map_pow, ← map_pow, har]; simp
  have hσQ : ∀ q : ℚ, F₂.val (σ a) ≠ algebraMap ℚ L₂ q := by
    intro q hq
    apply haQ q
    apply σ.injective
    refine F₂.val.injective ?_
    simpa using hq
  obtain ⟨v₁, hv₁⟩ := sq_class_of_quad hodd hfr₁ _ hn₁ y₁ hy₁ (F₁.val a) r ha₁ haQ₁
  obtain ⟨v₂, hv₂⟩ := sq_class_of_quad hodd hfr₂ _ hn₂ y₂ hy₂ _ r hσa hσQ
  have hx₁0 : ((x₁ : F.Kˣ) : F.K) ≠ 0 := (x₁ : F.Kˣ).ne_zero
  have hx₂0 : ((x₂ : F.Kˣ) : F.K) ≠ 0 := (x₂ : F.Kˣ).ne_zero
  have hv₁0 : v₁ ≠ 0 := by rintro rfl; apply hx₁0; rw [hv₁]; ring
  have hv₂0 : v₂ ≠ 0 := by rintro rfl; apply hx₂0; rw [hv₂]; ring
  rw [← hx₁, ← hx₂, QuotientGroup.eq]
  refine Subgroup.mem_subgroupOf.2 ?_
  rw [mem_sqSub]
  refine ⟨Units.mk0 (v₂ / v₁) (div_ne_zero hv₂0 hv₁0), Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Subgroup.coe_mul, Subgroup.coe_inv,
    Units.val_mul, Units.val_inv_eq_inv_val]
  rw [hv₁, hv₂]
  have hr : algebraMap ℚ F.K r ≠ 0 := by
    intro h0; apply hx₁0; rw [hv₁, h0]; ring
  field_simp

/-- Stark's third clause for the constant `cSt`. -/
def StarkThird (cSt : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], 1 < Module.finrank ℚ E →
    ∀ β : ℝ, (β : ℂ) ∈ starkBox E → β < 1 → dzeta E β = 0 →
      1 - 1 / (cSt * (Module.finrank ℚ E).factorial * log |(discr E : ℝ)|) ≤ β →
      ∃ F : IntermediateField ℚ E, Module.finrank ℚ F = 2 ∧ dzeta F β = 0

theorem qdata_exists (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N xch : ℕ)
    (Zq : ℝ) (cSt : ℝ) (hcSt : 0 < cSt) (hSt : StarkThird cSt)
    (hnum : max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) *
        log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤ log xch ∧
      log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤
        F.d * log N ^ 2) (hZ : Zq = exp (log N ^ 2))
    (q : modSquares (F.VA' hF)) (hq : q ∈ Estar F hF xch) :
    ∃ (m : ℕ+) (χ : DirichletCharacter ℂ (m : ℕ)), (m : ℝ) ≤ Zq ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧
      (∃ β : ℝ, 1 - 20 / log xch ≤ β ∧ β < 1 ∧ χ.LFunction β = 0) ∧ QData F hF q m χ := by
  obtain ⟨hq1, x, hxq, L, iF, iN, iA, hfr, ⟨y, hy⟩, β, hβ1, hβ2, hz⟩ := hq
  have hnsq := nonsq_of_ne_one F hF q hq1 x hxq
  have hnsq' : (x : F.Kˣ) ∉ sqSub F.Kˣ := by
    intro h
    obtain ⟨z, hz⟩ := mem_sqSub.1 h
    exact hnsq (z : F.K) (by rw [← hz]; simp)
  obtain ⟨-, -, hrel⟩ := lemma_5_1_2 hC F hF
  obtain ⟨hfrQ, hdiscL⟩ := hrel (x : F.Kˣ) x.2 hnsq' L hfr ⟨y, hy⟩
  set D : ℝ := 4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3) with hD
  obtain ⟨hnum1, hnum2⟩ := hnum
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  have hΔ2 : 2 < |(discr L : ℝ)| := by
    have := NumberField.abs_discr_gt_two (K := L) (by rw [hfrQ]; omega)
    exact_mod_cast this
  have hD0 : 0 < D := by linarith
  have hlΔ : log |(discr L : ℝ)| ≤ log D := Real.log_le_log (by linarith) hdiscL
  have hlΔ0 : 0 < log |(discr L : ℝ)| := Real.log_pos (by linarith)
  have hmaxA : (80 : ℝ) ≤ max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) := le_max_left _ _
  have hmaxB : 20 * cSt * ((2 * F.d).factorial : ℝ) ≤
      max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) := le_max_right _ _
  set A : ℝ := max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) with hA
  have hlD0 : 0 < log D := lt_of_lt_of_le hlΔ0 hlΔ
  have hx80 : 80 * log |(discr L : ℝ)| ≤ log xch := by
    have h1 : 80 * log |(discr L : ℝ)| ≤ A * log D :=
      mul_le_mul hmaxA hlΔ hlΔ0.le (by linarith)
    linarith
  have hxcS : 20 * cSt * ((2 * F.d).factorial : ℝ) * log |(discr L : ℝ)| ≤ log xch := by
    have h1 : 20 * cSt * ((2 * F.d).factorial : ℝ) * log |(discr L : ℝ)| ≤ A * log D :=
      mul_le_mul hmaxB hlΔ hlΔ0.le (by linarith)
    linarith
  have hlx : 80 * log 2 < log (xch : ℝ) := by
    have := Real.log_lt_log (by norm_num : (0:ℝ) < 2) hΔ2
    linarith
  have hlogx : 20 < log (xch : ℝ) := by linarith [half_lt_log2]
  have hβ0 : 0 < β := by
    have : 20 / log (xch : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hlogx
    linarith
  -- Stark
  have hbox : (β : ℂ) ∈ starkBox L := by
    refine ⟨?_, by simp; positivity⟩
    simp only [Complex.ofReal_re]
    have : 20 / log (xch : ℝ) ≤ 1 / (4 * log |(discr L : ℝ)|) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    linarith
  have hthird : 1 - 1 / (cSt * (Module.finrank ℚ L).factorial * log |(discr L : ℝ)|) ≤ β := by
    rw [hfrQ]
    have hcpos : 0 < cSt * ((2 * F.d).factorial : ℝ) * log |(discr L : ℝ)| := by positivity
    have : 20 / log (xch : ℝ) ≤ 1 / (cSt * ((2 * F.d).factorial : ℝ) * log |(discr L : ℝ)|) := by
      rw [div_le_div_iff₀ (by linarith) hcpos]; nlinarith
    linarith
  obtain ⟨F', hF'2, hF'z⟩ := hSt L (by rw [hfrQ]; omega) β hbox hβ2 hz hthird
  have hC9 := hC.quadZeta F' hF'2
  obtain ⟨m, hm0, hmdisc, χ, hprim, hsq, hne, hfac⟩ := hC9
  have hβne : (β : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hLz : χ.LFunction β = 0 := by
    have := hfac β hβne
    rw [hF'z] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (riemannZeta_ne_zero_of_mem_Ioo hC hβ0 hβ2)
    · exact h
  -- the conductor
  have hfin : Module.finrank F' L = F.d := by
    have := Module.finrank_mul_finrank ℚ F' L
    rw [hF'2, hfrQ] at this
    omega
  have hdisc' := abs_discr_pow_le hC F'
  rw [hfin] at hdisc'
  have hmR : (m : ℝ) = |((discr F' : ℤ) : ℝ)| := by
    rw [hmdisc]; push_cast; simp
  have hDe : D ≤ exp (F.d * log N ^ 2) := by
    calc D = exp (log D) := (Real.exp_log hD0).symm
      _ ≤ _ := exp_le_exp.2 hnum2
  have hZd : (m : ℝ) ^ F.d ≤ Zq ^ F.d := by
    calc (m : ℝ) ^ F.d ≤ |(discr L : ℝ)| := by rw [hmR]; exact hdisc'
      _ ≤ D := hdiscL
      _ ≤ exp (F.d * log N ^ 2) := hDe
      _ = Zq ^ F.d := by
        rw [hZ, ← Real.exp_nat_mul]
  have hmZ : (m : ℝ) ≤ Zq := by
    have hZ0 : 0 ≤ Zq := by rw [hZ]; exact (exp_pos _).le
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hZ0 (by omega)).1 hZd
  refine ⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, χ, hmZ, hprim, hsq, ⟨β, hβ1, hβ2, hLz⟩, ?_⟩
  exact ⟨x, L, iF, iN, iA, hxq, hfr, ⟨y, hy⟩, F', hF'2, hfac⟩

/-- **Stark → quadratic subfield → Landau–Page datum** (PDF p. 42: "each `[x] ∈ E*` produces a
quadratic subfield `F_{[x]} ⊂ L_{[x]}` with `ζ_{F_{[x]}}(β_{[x]}) = 0`. Because `d` is odd,
`K ∩ F_{[x]} = ℚ` and `L_{[x]} = K F_{[x]}`, so distinct classes `[x] ∈ E*` determine distinct
fundamental discriminants `D_{[x]}`, `|D_{[x]}| ≤ |Δ_L|^{1/d} ≤ Z_Q`"; by C9, `β` is a zero of
`L(s, χ_{D})`), conditional on the numerics of `stark_numeric`.
Proved from C6, C9 and the STANDARD facts of `Standard.lean` (`ζ(β) ≠ 0` on `(0, 1)`, tower
discriminant, quadratic fields determined by `ζ`) plus Kummer theory (`QuadSubfield.lean`).
Generalised (2026-11-27, hypothesis `hSt : StarkThird cSt` added) — the original statement left
`cSt` an arbitrary positive constant, for which the claim is false (take `cSt` tiny); `cSt` must be
Stark's constant (the only use takes it from `hC.stark`). -/
theorem stark_alg (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N xch : ℕ)
    (Zq : ℝ) (cSt : ℝ) (hcSt : 0 < cSt) (hSt : StarkThird cSt)
    (hnum : max 80 (20 * cSt * ((2 * F.d).factorial : ℝ)) *
        log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤ log xch ∧
      log (4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3)) ≤
        F.d * log N ^ 2) (hZ : Zq = exp (log N ^ 2)) :
    ∃ φ : Estar F hF xch → Σ m : ℕ+, DirichletCharacter ℂ (m : ℕ), Function.Injective φ ∧
      ∀ q, ((φ q).1 : ℝ) ≤ Zq ∧ (φ q).2.IsPrimitive ∧ (φ q).2 ^ 2 = 1 ∧
        ∃ β : ℝ, 1 - 20 / log xch ≤ β ∧ β < 1 ∧ (φ q).2.LFunction β = 0 := by
  have hex : ∀ q : Estar F hF xch, ∃ p : Σ m : ℕ+, DirichletCharacter ℂ (m : ℕ),
      ((p.1 : ℕ) : ℝ) ≤ Zq ∧ p.2.IsPrimitive ∧ p.2 ^ 2 = 1 ∧
      (∃ β : ℝ, 1 - 20 / log xch ≤ β ∧ β < 1 ∧ p.2.LFunction β = 0) ∧
      QData F hF q.1 p.1 p.2 := by
    intro q
    obtain ⟨m, χ, h1, h2, h3, h4, h5⟩ := qdata_exists hC F hF N xch Zq cSt hcSt hSt hnum hZ q.1 q.2
    exact ⟨⟨m, χ⟩, h1, h2, h3, h4, h5⟩
  choose φ hφ using hex
  refine ⟨φ, ?_, fun q => ⟨(hφ q).1, (hφ q).2.1, (hφ q).2.2.1, (hφ q).2.2.2.1⟩⟩
  intro q q' h
  apply Subtype.ext
  have hq := (hφ q).2.2.2.2
  have hq' := (hφ q').2.2.2.2
  rw [← h] at hq'
  exact qdata_inj hC hC.zetaCont F hF q.1 q'.1 q.2.1 q'.2.1 _ _ hq hq'

/-! ### Skeleton steps of Lemma 5.1(3) -/

theorem Li_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Li x := by
  have h := Li_seg_ge (le_refl (2 : ℝ)) (show (2 : ℝ) ≤ x by linarith)
  rw [Li_two] at h
  have : 0 < (x - 2) / log x := div_pos (by linarith) (log_pos (by linarith))
  linarith

theorem exp_neg19_le : exp (-19 : ℝ) ≤ 1 / 16 := by
  have := Real.add_one_le_exp (19 : ℝ)
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith

/-- **L5.1(3) step (size of `I_ch`)** (PDF p. 42): "Because `d` is odd, `K_ι` has no
quadratic subfield; hence Stark's lemma and effective Chebotarev applied to `K_ι/K_ι` yield
`|I_ch(ι)| = (½ + o(1)) Li(x_ch)`" (degree-1 primes `(ℓ, θ − s)`; ideals of degree `≥ 2` or
dividing `2NΔ̃` contribute `O(d x_ch^{1/2})`). Only the upper bound is used. -/
theorem lemma_5_1_3_step_Ich_upper (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      ((F.Ich P.N P.xch).card : ℝ) ≤ (1 / 2 + exp (-19)) * Li P.xch := by
  have hε : (0 : ℝ) < exp (-19) / 4 := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (Li_diff_half hε)
  refine ((cheb_K_close hC hε).and (xch_large (max X 4))).mono fun P _ hP F hF hH => ?_
  obtain ⟨hcheb, hxl⟩ := hP
  obtain ⟨c1, c2⟩ := hcheb F hF hH
  have hx : X ≤ (P.xch : ℝ) := le_trans (le_max_left _ _) hxl
  have hx4 : 4 ≤ (P.xch : ℝ) := le_trans (le_max_right _ _) hxl
  have hd := abs_le.1 (hX _ hx)
  have hI := Ich_card_le_diff hC F hF P.N P.xch
  have hL0 : 0 ≤ Li (P.xch : ℝ) := Li_nonneg (by linarith)
  have hc1 := abs_le.1 c1
  have hc2 := abs_le.1 c2
  have h0 : 0 ≤ exp (-19) * Li (P.xch : ℝ) := by positivity
  linarith [hd.1, hd.2, hc1.1, hc1.2, hc2.1, hc2.2]

/-- **L5.1(3) step (`I_ch` nonempty)** (PDF p. 42): the lower half of
`|I_ch(ι)| = (½ + o(1)) Li(x_ch)` (same Chebotarev/Stark application as `…_Ich_upper`), used by
Step 2 of Definition 6.1 (an empty `I_ch` restarts the phase). -/
theorem lemma_5_1_3_step_Ich_nonempty (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F → (F.Ich P.N P.xch).Nonempty := by
  have hε : (0 : ℝ) < exp (-19) / 4 := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (Li_diff_half hε)
  refine (((cheb_K_close hC hε).and (xch_large (max X 4))).and (badCount_small hC)).mono
    fun P hspec hP F hF hH => ?_
  obtain ⟨⟨hcheb, hxl⟩, hbad⟩ := hP
  obtain ⟨c1, c2⟩ := hcheb F hF hH
  have hx : X ≤ (P.xch : ℝ) := le_trans (le_max_left _ _) hxl
  have hx4 : 4 ≤ (P.xch : ℝ) := le_trans (le_max_right _ _) hxl
  have hN : P.N ≠ 0 := by have := hspec.N_gt; omega
  have hd := abs_le.1 (hX _ hx)
  have hI := diff_le_Ich_card hC F hF P.N P.xch hN
  have hLpos : 0 < Li (P.xch : ℝ) := Li_pos_of_three_le (by linarith)
  have hc1 := abs_le.1 c1
  have hc2 := abs_le.1 c2
  have hb := hbad F hF hH
  have e19 := exp_neg19_le
  have e22 : exp (-22 : ℝ) ≤ exp (-19) := exp_le_exp.2 (by norm_num)
  have hA : exp (-19) * Li (P.xch : ℝ) ≤ 1 / 16 * Li (P.xch : ℝ) :=
    mul_le_mul_of_nonneg_right e19 hLpos.le
  have hB : exp (-22) * Li (P.xch : ℝ) ≤ 1 / 16 * Li (P.xch : ℝ) :=
    mul_le_mul_of_nonneg_right (e22.trans e19) hLpos.le
  have hpos : (0 : ℝ) < (F.Ich P.N P.xch).card := by
    linarith [hd.1, hd.2, hc1.1, hc1.2, hc2.1, hc2.2]
  exact Finset.card_pos.1 (by exact_mod_cast hpos)

/-- **L5.1(3) step (inert primes)** (PDF pp. 42–43): for `[x] ∉ E_exc`,
`χ̄_{ℓ,s}([x]) = −1` iff `𝔏` is inert in `L_{[x]} = K(√x_𝔏)/K`; every real zero of `ζ_{L_{[x]}}`
is `< 1 − 20/ln x_ch`, so `Li(x_ch^β) ≤ (e^{−20} + o(1)) Li(x_ch)`, and effective Chebotarev on
`L_{[x]}/K` gives `#{(ℓ, s) ∈ I_ch : χ̄_{ℓ,s}([x]) = −1} ≥ (¼ − e^{−19}) Li(x_ch)`. -/
theorem lemma_5_1_3_step_inert (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (hF : F.Hyp), CertHyp P F → ∀ q, q ∉ Eexc F hF P.xch →
      (1 / 4 - exp (-19)) * Li P.xch ≤
        ((F.Ich P.N P.xch \ kerSet F hF (F.Ich P.N P.xch) q).card : ℝ) := by
  have hc : (0 : ℝ) < exp (-20) := exp_pos _
  have hδ : (0 : ℝ) < exp (-20) / 4 := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (Li_diff_half hc)
  refine (((cheb_L_close hC hδ).and (xch_large (max X 6))).and
    (ell_range.and (badCount_small hC))).mono fun P hspec hP F hF hH q hq => ?_
  obtain ⟨⟨hCL, hxl⟩, ⟨hr, hbad⟩⟩ := hP
  have hN : P.N ≠ 0 := by have := hspec.N_gt; omega
  have hxX : X ≤ (P.xch : ℝ) := le_trans (le_max_left _ _) hxl
  have hx6 : (6 : ℝ) ≤ P.xch := hr.1
  have hcd : (F.cd : ℝ) < (P.xch : ℝ) / 2 := by
    have h1 : F.cd ≤ 2 * (P.M : ℤ) := (le_abs_self _).trans (hH.2.1 F.d (le_of_eq hH.1))
    have h2 : (F.cd : ℝ) ≤ 2 * (P.M : ℝ) := by exact_mod_cast h1
    linarith [hr.2]
  simp only [Eexc, Set.mem_insert_iff, not_or] at hq
  obtain ⟨hq1, hqE⟩ := hq
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective q
  have hnsq : (x₀ : F.Kˣ) ∉ sqSub F.Kˣ := by
    intro h
    apply hq1
    rw [← hx₀]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 h)
  have hnz : ¬ NearZero F P.xch ((x₀ : F.Kˣ) : F.K) := fun h => hqE ⟨hq1, x₀, hx₀, h⟩
  obtain ⟨L, i1, i2, i3, hfr, hy, hineq⟩ := inert_bridge hC F hF P.N P.xch hN hx6 hcd q hq1 x₀ hx₀
  have hno : ∀ β : ℝ, 1 - 20 / log P.xch ≤ β → β < 1 → dzeta L β ≠ 0 := fun β h1 h2 h0 =>
    hnz ⟨L, i1, i2, i3, hfr, hy, β, h1, h2, h0⟩
  obtain ⟨hL1, hL2⟩ := hCL F hF hH (x₀ : F.Kˣ) x₀.2 hnsq L hfr hy hno
  have hd := abs_le.1 (hX _ hxX)
  have hLpos : 0 < Li (P.xch : ℝ) := Li_pos_of_three_le (by linarith)
  have hb := hbad F hF hH
  have hl1 := abs_le.1 hL1
  have hl2 := abs_le.1 hL2
  have hE19 : exp (-19 : ℝ) = exp (-20) * exp 1 := by rw [← exp_add]; norm_num
  have hE22 : exp (-22 : ℝ) = exp (-20) * exp (-2) := by rw [← exp_add]; norm_num
  have hE2 : exp (-2 : ℝ) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have hcL : 0 ≤ exp (-20) * Li (P.xch : ℝ) := by positivity
  have hA := mul_le_mul_of_nonneg_right e_ge_27 hcL
  have hB := mul_le_mul_of_nonneg_right hE2 hcL
  rw [hE19] at *
  rw [hE22] at hb
  nlinarith [hd.1, hd.2, hl1.1, hl1.2, hl2.1, hl2.2]

/-- **L5.1(3) step (Stark)** (PDF pp. 42–43): each `[x] ∈ E*` gives, by Stark's lemma
(`c_St (2d)! ln|Δ_L| ≪ ln x_ch/20`, L5.1(2)), a quadratic subfield `F_{[x]} ⊂ L_{[x]}` with
`ζ_{F_{[x]}}(β) = 0`; since `d` is odd, `L_{[x]} = K F_{[x]}`, so distinct classes have distinct
fundamental discriminants `D_{[x]}`, `|D_{[x]}| ≤ |Δ_L|^{1/d} ≤ Z_Q = exp((ln N)²)`. By C9, `β` is
a zero of `L(s, χ_{D_{[x]}})`. -/
theorem lemma_5_1_3_step_stark (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (hF : F.Hyp), CertHyp P F →
      ∃ φ : Estar F hF P.xch → Σ m : ℕ+, DirichletCharacter ℂ (m : ℕ), Function.Injective φ ∧
        ∀ q, ((φ q).1 : ℝ) ≤ exp (log P.N ^ 2) ∧ (φ q).2.IsPrimitive ∧ (φ q).2 ^ 2 = 1 ∧
          ∃ β : ℝ, 1 - 20 / log P.xch ≤ β ∧ β < 1 ∧ (φ q).2.LFunction β = 0 := by
  obtain ⟨cSt, hcSt, hSt3⟩ := hC.stark
  refine (stark_numeric hC cSt).mono fun P _ hP F hF hH => ?_
  exact stark_alg hC F hF P.N P.xch (exp (log P.N ^ 2)) cSt hcSt
    (fun E _ _ h => (hSt3 E h).2.2) (hP F hF hH) rfl

/-- **L5.1(3) step (Landau–Page range)** (PDF p. 43): "`(20/ln x_ch) < c_LP/ln Z_Q`", for any
fixed `c > 0` (`ln x_ch = κ_ch Λ̂^{1/3}`-scale `≫ (ln N)²= ln Z_Q`), and `Z_Q ≥ 3`. -/
theorem lemma_5_1_3_step_LP_numeric (c : ℝ) (hc : 0 < c) : EvParams fun P =>
    3 ≤ exp (log P.N ^ 2) ∧ 20 / log P.xch ≤ c / log (exp (log P.N ^ 2)) := by
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_log_ge 2,
    polylog_le_L13 (exp (8 / 15) * (2 + 40 / (c * log 2))) 2 (δ := 8 / 15) (by norm_num)]
    with N hL hK P hPN hP
  subst hPN
  set L := log (P.N : ℝ) with hLdef
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · linarith [add_one_le_exp (L ^ 2)]
  rw [log_exp]
  have hΛ := abs_le.1 hP.Λ13h_near
  obtain ⟨hK1, -⟩ := Params.expWin_bounds hP.Kch_win
  -- `A = exp(8/15 Λ̂) ≥ exp(−8/15) L_N(1/3, 8/15)`
  have hA : exp (-(8 / 15)) * L13 P.N (8 / 15) ≤ exp (8 / 15 * (P.Λ13h : ℝ)) := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have hK' : (2 + 40 / (c * log 2)) * (L + 1) ^ 2 ≤ exp (-(8 / 15)) * L13 P.N (8 / 15) := by
    have h := hK
    rw [exp_neg]
    rw [mul_assoc, ← le_inv_mul_iff₀ (exp_pos _)] at h
    simpa [L13] using h
  have hc1 : 0 < 40 / (c * log 2) := by positivity
  have hsq : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have h1 : 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hKch : 20 / (c * log 2) * L ^ 2 ≤ (P.Kch : ℝ) := by
    have : 20 / (c * log 2) * L ^ 2 = (40 / (c * log 2) * L ^ 2) / 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hsq hc1.le]
  have hKpos : 0 < (P.Kch : ℝ) := lt_of_lt_of_le (by positivity) hKch
  have hx : log (P.xch : ℝ) = P.Kch * log 2 := by
    unfold Params.xch; push_cast; rw [log_pow]
  rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 20 / (c * log 2) * L ^ 2 * (c * log 2) = 20 * L ^ 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hKch (show 0 ≤ c * log 2 by positivity)]

/-- **L5.1(3) step (numerics)** (PDF p. 43): `2 · 2^{D} (2/3)^{L_ch} ≤
2 (32/81)^{(ln N)²} (2/3)^{40} < 1/100`, using `(L̂₁ + 1)² ≥ (ln N)²`. -/
theorem lemma_5_1_3_step_numeric : EvParams fun P =>
    2 * (2 : ℝ) ^ (log P.N ^ 2) * (2 / 3 : ℝ) ^ Lch P ≤ 1 / 100 := by
  refine ⟨1, fun P hP hN => ?_⟩
  set a := log (P.N : ℝ) ^ 2 with ha
  have hlog : 0 ≤ log (P.N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have ha0 : 0 ≤ a := by positivity
  have hL := hP.L1h_near
  have hsq : a ≤ ((P.L1h : ℝ) + 1) ^ 2 := by
    rw [ha]; apply pow_le_pow_left₀ hlog; linarith [(abs_le.1 hL).1]
  have hn : 4 * a + 40 ≤ (Lch P : ℝ) := by
    unfold Lch; push_cast
    have := Nat.le_ceil ((P.L1h + 1) ^ 2)
    have h' : (((P.L1h + 1) ^ 2 : ℚ) : ℝ) ≤ ((⌈(P.L1h + 1) ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; linarith
  have h23 : (2 / 3 : ℝ) ^ Lch P ≤ (2 / 3 : ℝ) ^ (4 * a + 40) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn
  have hsplit : (2 : ℝ) ^ a * (2 / 3 : ℝ) ^ (4 * a + 40) =
      (2 * (2 / 3 : ℝ) ^ (4 : ℝ)) ^ a * (2 / 3 : ℝ) ^ (40 : ℕ) := by
    rw [Real.rpow_add (by norm_num), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by norm_num), mul_comm (4 : ℝ) a,
      show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hb : (2 * (2 / 3 : ℝ) ^ (4 : ℝ)) ^ a ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ ha0
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h2a : 0 ≤ (2 : ℝ) ^ a := by positivity
  calc 2 * (2 : ℝ) ^ a * (2 / 3 : ℝ) ^ Lch P ≤ 2 * ((2 : ℝ) ^ a * (2 / 3 : ℝ) ^ (4 * a + 40)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 h2a)
            (by norm_num)
    _ ≤ 2 * (1 * (2 / 3 : ℝ) ^ (40 : ℕ)) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb (by positivity)) (by norm_num)
    _ ≤ 1 / 100 := by norm_num

/-! ### Assembly -/

namespace Cert

variable {F : FormField} {hF : F.Hyp}

/-- `|E*| ≤ 1`, hence `|E_exc| ≤ 2` (PDF p. 43): Landau–Page repulsion. -/
theorem card_Eexc_le [Finite (modSquares (F.VA' hF))] (xch : ℕ) (Z : ℝ) (cLP : ℝ)
    (hLP : ∀ (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
      (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
      χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      (r₁ : ℝ) ≤ Z → (r₂ : ℝ) ≤ Z →
      HasRealZeroNearOne χ₁ cLP Z → HasRealZeroNearOne χ₂ cLP Z → r₁ = r₂ ∧ HEq χ₁ χ₂)
    (hnum : 20 / log xch ≤ cLP / log Z)
    (φ : Estar F hF xch → Σ m : ℕ+, DirichletCharacter ℂ (m : ℕ)) (hinj : Function.Injective φ)
    (hφ : ∀ q, ((φ q).1 : ℝ) ≤ Z ∧ (φ q).2.IsPrimitive ∧ (φ q).2 ^ 2 = 1 ∧
      ∃ β : ℝ, 1 - 20 / log xch ≤ β ∧ β < 1 ∧ (φ q).2.LFunction β = 0) :
    Nat.card (Eexc F hF xch) ≤ 2 := by
  have hsub : (Estar F hF xch).Subsingleton := by
    intro q₁ h₁ q₂ h₂
    have hz : ∀ q, HasRealZeroNearOne (φ q).2 cLP Z := fun q => by
      obtain ⟨-, -, -, β, hβ, hβ1, hL⟩ := hφ q
      exact ⟨β, by linarith, hβ1, hL⟩
    obtain ⟨hr, hχ⟩ := hLP _ _ (φ ⟨q₁, h₁⟩).2 (φ ⟨q₂, h₂⟩).2 (hφ _).2.1 (hφ _).2.1
      (hφ _).2.2.1 (hφ _).2.2.1 (hφ _).1 (hφ _).1 (hz _) (hz _)
    have : φ ⟨q₁, h₁⟩ = φ ⟨q₂, h₂⟩ := Sigma.ext (PNat.coe_injective hr) hχ
    exact congrArg Subtype.val (hinj this)
  have hfin : (Estar F hF xch).Finite := Set.toFinite _
  calc Nat.card (Eexc F hF xch) ≤ Nat.card (Estar F hF xch) + 1 := by
        unfold Eexc; rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_insert_le _ _
    _ ≤ 1 + 1 := by
        gcongr
        rw [Nat.card_coe_set_eq]; exact Set.ncard_le_one_iff_subsingleton.2 hsub
    _ = 2 := rfl

/-- Per-class bound `3|kerSet q| ≤ 2|I|` for `q ∉ E_exc` (PDF p. 43, `> ⅓|I_ch|`). -/
theorem kerSet_card {I : Finset (ℕ × ℕ)} (q : modSquares (F.VA' hF)) (Li₀ : ℝ)
    (hup : (I.card : ℝ) ≤ (1 / 2 + exp (-19)) * Li₀)
    (hin : (1 / 4 - exp (-19)) * Li₀ ≤ ((I \ kerSet F hF I q).card : ℝ)) :
    3 * (kerSet F hF I q).card ≤ 2 * I.card := by
  have he : exp (-19 : ℝ) ≤ 1 / 16 := by
    have := Real.add_one_le_exp (19 : ℝ)
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have hsub : kerSet F hF I q ⊆ I := kerSet_subset F hF I q
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hLi : 0 ≤ Li₀ := by
    by_contra h; push Not at h
    have : (1 / 2 + exp (-19)) * Li₀ < 0 := mul_neg_of_pos_of_neg (by positivity) h
    linarith [(Nat.cast_nonneg I.card : (0 : ℝ) ≤ _)]
  have hc' : ((I \ kerSet F hF I q).card : ℝ) + (kerSet F hF I q).card = I.card := by
    exact_mod_cast hc
  have : (3 * (kerSet F hF I q).card : ℝ) ≤ 2 * I.card := by
    nlinarith [mul_le_mul_of_nonneg_right he hLi]
  exact_mod_cast this

/-- Union bound in counting form (PDF p. 43): the tuples in `Iⁿ` all of whose entries lie in
`K q` for some `q ∈ S`, with `3|K q| ≤ 2|I|`, number at most `|S| 2ⁿ |I|ⁿ / 3ⁿ`. -/
theorem card_bad_le {α H : Type*} [DecidableEq α] (I : Finset α) (n : ℕ) (S : Finset H)
    (K : H → Finset α) (hK : ∀ q ∈ S, 3 * (K q).card ≤ 2 * I.card)  :
    ((Fintype.piFinset fun _ : Fin n => I).filter
      fun t => ∃ q ∈ S, ∀ j, t j ∈ K q).card * 3 ^ n ≤ S.card * 2 ^ n * I.card ^ n := by
  classical
  have hsub : ((Fintype.piFinset fun _ : Fin n => I).filter fun t => ∃ q ∈ S, ∀ j, t j ∈ K q) ⊆
      S.biUnion fun q => Fintype.piFinset fun _ : Fin n => K q := by
    intro t ht
    obtain ⟨-, q, hq, ht⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_biUnion.2 ⟨q, hq, Fintype.mem_piFinset.2 ht⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ (∑ q ∈ S, (Fintype.piFinset fun _ : Fin n => K q).card) * 3 ^ n :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ q ∈ S, ((K q).card * 3) ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    _ ≤ ∑ _q ∈ S, (2 * I.card) ^ n := Finset.sum_le_sum fun q hq =>
        Nat.pow_le_pow_left (by linarith [hK q hq]) _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_pow, mul_assoc]

/-- Off the failure event, the joint kernel lies in `E_exc` (PDF p. 43). -/
theorem jointKernel_subset {n : ℕ} (I : Finset (ℕ × ℕ)) (ls : Fin n → ℕ × ℕ)
    (hls : ∀ j, ls j ∈ I) (E : Set (modSquares (F.VA' hF)))
    (hgood : ¬ ∃ q, q ∉ E ∧ ∀ j, ls j ∈ kerSet F hF I q) :
    F.jointKernel hF ls ⊆ E := by
  intro q hq
  by_contra hqE
  refine hgood ⟨q, hqE, fun j => ?_⟩
  exact (mem_kerSet F hF).2 ⟨hls j, fun x hx => hq x hx j⟩

end Cert

/-- **L5.1(3)**, certification (statement as in `Sec5/Certification.lean` before the move). -/
theorem lemma_5_1_3_cert (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp), F₁.d = P.d → F₂.d = P.d →
      (∀ i ≤ P.d, |F₁.c i| ≤ 2 * (P.M : ℤ) ∧ |F₂.c i| ≤ 2 * (P.M : ℤ)) →
      Int.gcd F₁.cd P.N = 1 → Int.gcd F₂.cd P.N = 1 →
      let Lch := 4 * ⌈(P.L1h + 1) ^ 2⌉₊ + 40
      let I₁ := F₁.Ich P.N P.xch
      let I₂ := F₂.Ich P.N P.xch
      (99 / 100 : ℝ) * (I₁.card ^ Lch * I₂.card ^ Lch) ≤
        ((Fintype.piFinset fun _ : Fin Lch => I₁) ×ˢ (Fintype.piFinset fun _ : Fin Lch => I₂)
          |>.filter fun ls =>
            Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4).card := by
  classical
  obtain ⟨cLP, hcLP, -, hLP⟩ := hC.landauPage
  have HH := (((lemma_5_1_3_step_Ich_upper hC).and (lemma_5_1_3_step_inert hC)).and
    ((lemma_5_1_3_step_stark hC).and (lemma_5_1_3_step_LP_numeric cLP hcLP))).and
    ((lemma_5_1_2_size hC).and lemma_5_1_3_step_numeric)
  refine HH.mono fun P _ hP => ?_
  obtain ⟨⟨⟨hup, hin⟩, ⟨hst, hZ3, hLPn⟩⟩, ⟨hsize, hnum⟩⟩ := hP
  intro F₁ F₂ h₁ h₂ hd₁ hd₂ hc hg₁ hg₂ n I₁ I₂
  change (99 / 100 : ℝ) * (I₁.card ^ Lch P * I₂.card ^ Lch P) ≤
    ((Fintype.piFinset fun _ : Fin (Lch P) => I₁) ×ˢ (Fintype.piFinset fun _ : Fin (Lch P) => I₂)
      |>.filter fun ls =>
        Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4).card
  clear n
  set n := Lch P with hn
  have hH₁ : CertHyp P F₁ := ⟨hd₁, fun i hi => (hc i hi).1, hg₁⟩
  have hH₂ : CertHyp P F₂ := ⟨hd₂, fun i hi => (hc i hi).2, hg₂⟩
  -- per field: finiteness, size of `H′`, `|E_exc| ≤ 2`, `3|kerSet q| ≤ 2|I|` off `E_exc`
  have field : ∀ (F : FormField) (hF : F.Hyp), CertHyp P F →
      Finite (modSquares (F.VA' hF)) ∧
      (Nat.card (modSquares (F.VA' hF)) : ℝ) ≤ 2 ^ (log P.N ^ 2) ∧
      Nat.card (Eexc F hF P.xch) ≤ 2 ∧
      ∀ q, q ∉ Eexc F hF P.xch →
        3 * (kerSet F hF (F.Ich P.N P.xch) q).card ≤ 2 * (F.Ich P.N P.xch).card := by
    intro F hF hH
    have hfin := (lemma_5_1_2 hC F hF).1
    refine ⟨hfin, hsize F hF hH.1 (fun i hi => hH.2.1 i (hH.1 ▸ hi)), ?_, fun q hq =>
      kerSet_card q _ (hup F hF hH) (hin F hF hH q hq)⟩
    obtain ⟨φ, hinj, hφ⟩ := hst F hF hH
    exact card_Eexc_le P.xch (exp (log P.N ^ 2)) cLP (fun r₁ r₂ _ _ χ₁ χ₂ =>
        hLP _ hZ3 r₁ r₂ χ₁ χ₂) hLPn φ hinj hφ
  obtain ⟨hfin₁, hcard₁, hE₁, hK₁⟩ := field F₁ h₁ hH₁
  obtain ⟨hfin₂, hcard₂, hE₂, hK₂⟩ := field F₂ h₂ hH₂
  let _ := Fintype.ofFinite (modSquares (F₁.VA' h₁))
  let _ := Fintype.ofFinite (modSquares (F₂.VA' h₂))
  -- the bad classes and the failure events
  set S₁ := (Finset.univ : Finset (modSquares (F₁.VA' h₁))).filter (· ∉ Eexc F₁ h₁ P.xch)
  set S₂ := (Finset.univ : Finset (modSquares (F₂.VA' h₂))).filter (· ∉ Eexc F₂ h₂ P.xch)
  set A₁ := Fintype.piFinset fun _ : Fin n => I₁
  set A₂ := Fintype.piFinset fun _ : Fin n => I₂
  set B₁ := A₁.filter fun t => ∃ q ∈ S₁, ∀ j, t j ∈ kerSet F₁ h₁ I₁ q
  set B₂ := A₂.filter fun t => ∃ q ∈ S₂, ∀ j, t j ∈ kerSet F₂ h₂ I₂ q
  have hA₁c : A₁.card = I₁.card ^ n := by simp [A₁, Fintype.card_piFinset]
  have hA₂c : A₂.card = I₂.card ^ n := by simp [A₂, Fintype.card_piFinset]
  have hS₁ : (S₁.card : ℝ) ≤ 2 ^ (log P.N ^ 2) :=
    le_trans (by exact_mod_cast (Finset.card_le_univ S₁).trans_eq Fintype.card_eq_nat_card)
      hcard₁
  have hS₂ : (S₂.card : ℝ) ≤ 2 ^ (log P.N ^ 2) :=
    le_trans (by exact_mod_cast (Finset.card_le_univ S₂).trans_eq Fintype.card_eq_nat_card)
      hcard₂
  have hB₁ := card_bad_le I₁ n S₁ (kerSet F₁ h₁ I₁)
    (fun q hq => hK₁ q (Finset.mem_filter.1 hq).2)
  have hB₂ := card_bad_le I₂ n S₂ (kerSet F₂ h₂ I₂)
    (fun q hq => hK₂ q (Finset.mem_filter.1 hq).2)
  -- off `B₁ × A₂ ∪ A₁ × B₂`, the kernel bound holds
  have side : ∀ (F : FormField) (hF : F.Hyp) (I : Finset (ℕ × ℕ)) (t : Fin n → ℕ × ℕ)
      [Finite (modSquares (F.VA' hF))], (∀ j, t j ∈ I) →
      Nat.card (Eexc F hF P.xch) ≤ 2 →
      (¬ ∃ q, q ∉ Eexc F hF P.xch ∧ ∀ j, t j ∈ kerSet F hF I q) →
      Nat.card (F.jointKernel hF t) ≤ 2 := by
    intro F hF I t _ ht hE hno
    exact (Nat.card_mono (Set.toFinite _) (jointKernel_subset I t ht _ hno)).trans hE
  refine count_final A₁ B₁ A₂ B₂ _ ?_ n hA₁c hA₂c hB₁ hB₂ hS₁ hS₂ hnum
  intro ls hls
  obtain ⟨hA, hnot⟩ := Finset.mem_sdiff.1 hls
  obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.1 hA
  refine Finset.mem_filter.2 ⟨hA, ?_⟩
  have k₁ : Nat.card (F₁.jointKernel h₁ ls.1) ≤ 2 := by
    refine side F₁ h₁ I₁ ls.1 (Fintype.mem_piFinset.1 hA₁) hE₁ ?_
    rintro ⟨q, hq, hall⟩
    exact hnot (Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2
      ⟨hA₁, q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, hall⟩, hA₂⟩))
  have k₂ : Nat.card (F₂.jointKernel h₂ ls.2) ≤ 2 := by
    refine side F₂ h₂ I₂ ls.2 (Fintype.mem_piFinset.1 hA₂) hE₂ ?_
    rintro ⟨q, hq, hall⟩
    exact hnot (Finset.mem_union_right _ (Finset.mem_product.2 ⟨hA₁, Finset.mem_filter.2
      ⟨hA₂, q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, hall⟩⟩))
  calc _ ≤ 2 * 2 := Nat.mul_le_mul k₁ k₂
    _ = 4 := rfl

end IntegerFactorization
