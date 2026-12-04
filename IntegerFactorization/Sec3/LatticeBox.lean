module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import IntegerFactorization.Sec3.APAsymptotic
public import IntegerFactorization.Sec3.APTailSum
public import IntegerFactorization.Lattice2
public import IntegerFactorization.Sec6.LagrangeGaussComp
public import IntegerFactorization.Prop22Box
public import IntegerFactorization.Sec4.BoxCount
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Lemma 3.6 — lattice-box sampling, skewness excision, bad-conductor geometry
(PDF pp. 24–28) — items L3.6(1)–(4)

The counts of L3.6(2) are proved here (`card_latBox_bounds_of_nonSkewed`); the statement of
L3.6(2) with the non-skewness test and the exact rejection sampler is `lemma_3_6_2`
(`Sec3/Lemma362.lean`).
The steps of L3.6(4) are in `Sec3/Lemma364.lean`; the objects they are stated with are here.
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

open Classical in
/-- `S_bad = ⋃ F_bad(y_{k,ℓ}, u₀)` over `2 ≤ k ≤ J`, `0 ≤ ℓ ≤ L_grid`, admissible
`(y_{k,ℓ}, u₀)`. -/
noncomputable def Sbad : Finset ℕ :=
  (Finset.Icc 2 P.J).biUnion fun k => (Finset.range (P.Lgrid + 1)).biUnion fun ℓ =>
    ((Finset.range (P.ucap + 1)).filter fun u₀ => P.Admissible (P.ygrid k ℓ) u₀).biUnion
      fun u₀ => Fbad P.N (P.ygrid k ℓ) u₀

open Classical in
/-- `Q_exc = {q prime : B < q ≤ Q₀, q ∣ N or q ∣ f for some f ∈ S_bad}`. -/
noncomputable def Qexc : Finset ℕ :=
  (Finset.Ioc P.B P.Q0).filter fun q => q.Prime ∧ (q ∣ P.N ∨ ∃ f ∈ P.Sbad, q ∣ f)

/-- `Λ_{q, r_q} = {(a, b) : a ≡ b r_q (mod q)}` is `L_{r_q}` of `Lattice2.lean` with modulus `q`. -/
abbrev InLam (q rq : ℕ) (w : ℤ × ℤ) : Prop := InLz q rq w

/-- `(q, r_q)` is non-skewed: `λ₁(Λ_{q,r_q}) ≥ √q / S_skew`. -/
def NonSkewed (q rq : ℕ) : Prop :=
  ∀ w : ℤ × ℤ, w ≠ 0 → InLam q rq w → (q : ℝ) / (P.Sskew : ℝ) ^ 2 ≤ nsq w

open Classical in
/-- `Λ_{q,r_q} ∩ B_q`. -/
noncomputable def latBox (q rq : ℕ) : Finset (ℤ × ℤ) := (P.Bq q).filter (InLam q rq)

open Classical in
/-- Primitive points of `Λ_{q,r_q} ∩ B_q`. -/
noncomputable def latBoxPrim (q rq : ℕ) : Finset (ℤ × ℤ) :=
  (P.latBox q rq).filter fun w => Int.gcd w.1 w.2 = 1

end Params

/-- Standing hypotheses of Lemma 3.6 and §4: `N` has no prime factor `≤ B`, and the base pair
`(g₀, g₁) ∈ [G, 2G]²` is coprime with `gcd(g₀ g₁, N) = 1`. -/
def BaseHyp (P : Params) (g₀ g₁ : ℕ) : Prop :=
  (∀ p, p.Prime → p ∣ P.N → P.B < p) ∧ P.G ≤ g₀ ∧ g₀ ≤ 2 * P.G ∧ P.G ≤ g₁ ∧ g₁ ≤ 2 * P.G ∧
    Nat.Coprime g₀ g₁ ∧ Nat.Coprime (g₀ * g₁) P.N

/-! ### Proof of L3.6(1) -/

/-- `ω(n) ≤ 2 ln N` for `1 ≤ n ≤ N` (`2^{ω(n)} ≤ ∏_{p ∣ n} p ≤ n ≤ N`, `ln 2 > 1/2`). -/
theorem omega_le_two_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (n.primeFactors.card : ℝ) ≤ 2 * log N := by
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : (2 : ℝ) ^ n.primeFactors.card ≤ N := by exact_mod_cast h1.trans (h2.trans hnN)
  have h4 : (n.primeFactors.card : ℝ) * log 2 ≤ log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h3
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ n.primeFactors.card := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h5.le h6
  linarith

/-- Every admissible `(y₁, u₀)` has `Q_AP(y₁, u₀) ≤ N` (indeed `x₁ = y₁^{u₀} ≤ Q₀^{r₀} ≤ √N/2`,
using `u₀ ≤ 0.24 Υ ≤ r₀`). -/
theorem QAP_le_N {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) : QAP y u ≤ P.N := by
  obtain ⟨hB, hyQ, -, -, h4u, -⟩ := hA
  have hU6 : (1000000 : ℝ) ≤ Ups (P.N : ℝ) := le_trans (by norm_num) hL.U
  have hU40 : (40 : ℝ) ≤ Ups (P.N : ℝ) := by linarith
  obtain ⟨hr1, -, -, hQ160, -, -, -⟩ := Params.logQ0_bounds hP hU40 hL.pow
  obtain ⟨-, -, -, hQr, -⟩ := Params.d_r0_Q0_bounds_of_Ups_ge hP hU40 hL.pow
  have hB1 : (1 : ℝ) ≤ P.B := by
    have : 2 ^ 100 ≤ P.B := Params.B_ge hP hL
    exact_mod_cast le_trans Nat.one_le_two_pow this
  have hy1 : (1 : ℝ) ≤ y := le_trans (Real.one_le_rpow hB1 (by norm_num)) hB
  have hy0 : 0 < y := by
    have : (0 : ℝ) < y := by linarith
    exact_mod_cast this
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  have hQ1 : (1 : ℝ) ≤ P.Q0 := by linarith
  have hu : (u : ℝ) ≤ P.r0 := by linarith
  have hur : u ≤ P.r0 := by exact_mod_cast hu
  have hxle : ((y ^ u : ℕ) : ℝ) ≤ sqrt P.N / 2 := by
    push_cast
    calc (y : ℝ) ^ u ≤ (P.Q0 : ℝ) ^ u := pow_le_pow_left₀ (by linarith) hyQ' u
      _ ≤ (P.Q0 : ℝ) ^ P.r0 := pow_le_pow_right₀ hQ1 hur
      _ ≤ _ := hQr
  have hN1 : (1 : ℝ) ≤ P.N := by
    have : 1 ≤ P.N := le_trans (by norm_num) hP.four_le_N
    exact_mod_cast this
  have hsq : sqrt (P.N : ℝ) ≤ P.N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith only [hN1]⟩
  have hx1 : (1 : ℝ) ≤ ((y ^ u : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hy0
  have hfl : (QAP y u : ℝ) ≤ ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) := by
    unfold QAP x1
    exact Nat.floor_le (by positivity)
  have hy16 : (y : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
  have hsX : ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = sqrt ((y ^ u : ℕ) : ℝ) :=
    (Real.sqrt_eq_rpow _).symm
  have hQ : (QAP y u : ℝ) ≤ P.N := by
    calc (QAP y u : ℝ) ≤ ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) := hfl
      _ ≤ ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hy16 (by positivity)
      _ = sqrt ((y ^ u : ℕ) : ℝ) := by rw [mul_one, hsX]
      _ ≤ ((y ^ u : ℕ) : ℝ) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith only [hx1]⟩
      _ ≤ sqrt P.N / 2 := hxle
      _ ≤ P.N := by linarith
  exact_mod_cast hQ

open Classical in
/-- Every element of `S_bad` lies in `[1, N]`. -/
theorem Sbad_mem_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {f : ℕ}
    (hf : f ∈ P.Sbad) : 0 < f ∧ f ≤ P.N := by
  unfold Params.Sbad at hf
  simp only [Finset.mem_biUnion, Finset.mem_filter] at hf
  obtain ⟨k, -, ℓ, -, u, ⟨-, hA⟩, hfF⟩ := hf
  unfold Fbad at hfF
  rw [Finset.mem_filter, Finset.mem_Ioc] at hfF
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) hfF.1.1, hfF.1.2.trans (QAP_le_N hP hL hA)⟩

open Classical in
/-- `|S_bad| ≤ (J − 1)(L_grid + 1)(u_cap + 1) · M` when `|F_bad(y,u)| ≤ M` for admissible pairs. -/
theorem Sbad_card_le (P : Params) (M : ℕ)
    (hM : ∀ y u : ℕ, P.Admissible y u → (Fbad P.N y u).card ≤ M) :
    P.Sbad.card ≤ (P.J - 1) * ((P.Lgrid + 1) * ((P.ucap + 1) * M)) := by
  unfold Params.Sbad
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ ((P.Lgrid + 1) * ((P.ucap + 1) * M))
    (fun k _ => ?_)) ?_
  · refine le_trans (Finset.card_biUnion_le_card_mul _ _ ((P.ucap + 1) * M) (fun ℓ _ => ?_)) ?_
    · refine le_trans (Finset.card_biUnion_le_card_mul _ _ M (fun u hu => ?_)) ?_
      · exact hM _ _ (Finset.mem_filter.1 hu).2
      · exact Nat.mul_le_mul_right M ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
    · exact Nat.mul_le_mul_right _ (Finset.card_range _).le
  · rw [Nat.card_Icc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- L3.6(1) for a fixed parameter record, given the three eventual facts. -/
theorem sbad_qexc_bounds (P : Params) (hP : P.Spec) (hL : LargeN P.N)
    (hFb : ∀ y u : ℕ, P.Admissible y u → ((Fbad P.N y u).card : ℝ) ≤ L13 P.N 1.46)
    (h72 : 72 * (log (P.N : ℝ) + 1) ^ 3 ≤ exp (0.02 * Lambda13 P.N))
    (h4 : 4 * (log (P.N : ℝ) + 1) ^ 1 ≤ exp (0.01 * Lambda13 P.N)) :
    (P.Sbad.card : ℝ) ≤ L13 P.N 1.48 ∧ (P.Qexc.card : ℝ) ≤ L13 P.N 1.49 ∧
    ∀ q, q.Prime → P.B < q → q ≤ P.Q0 → q ∉ P.Qexc →
      ¬ q ∣ 3 * P.N ∧ ∀ f ∈ P.Sbad, ¬ q ∣ f := by
  have hL4 : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hL.logN
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hlogN_ll : log (log (P.N : ℝ)) ≤ log (P.N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hL0; linarith
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := Real.log_nonneg (by linarith)
  have hUle : Ups (P.N : ℝ) ≤ log (P.N : ℝ) := Ups_le_log hL.e_le_log
  have hU6 : (1000000 : ℝ) ≤ Ups (P.N : ℝ) := le_trans (by norm_num) hL.U
  have hlam : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hJ4 : 4 ≤ P.J := Params.four_le_J hP hL
  have hgrid := Params.grid_size hP hL
  have hΥ := abs_le.1 hP.Υh_near
  have hucap : (P.ucap : ℝ) ≤ 4 * Ups (P.N : ℝ) + 5 := by
    unfold Params.ucap
    have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 4 * P.Υh by
      have : (0 : ℝ) ≤ P.Υh := by linarith
      exact_mod_cast (show (0 : ℝ) ≤ ((4 * P.Υh : ℚ) : ℝ) by push_cast; linarith))
    have : ((⌈4 * P.Υh⌉₊ : ℚ) : ℝ) < ((4 * P.Υh + 1 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hS1 : (1 : ℝ) ≤ L13 P.N 1.48 := by
    unfold L13; exact one_le_exp (mul_nonneg (by norm_num) (by linarith))
  -- the bound on `|S_bad|`
  have hSb : (P.Sbad.card : ℝ) ≤ L13 P.N 1.48 := by
    have hM : ∀ y u : ℕ, P.Admissible y u → (Fbad P.N y u).card ≤ ⌊L13 P.N 1.46⌋₊ :=
      fun y u hA => Nat.le_floor (hFb y u hA)
    have h1 := Sbad_card_le P _ hM
    have hJ1 : 1 ≤ P.J := by omega
    have h2 : (P.Sbad.card : ℝ) ≤ ((P.J : ℝ) - 1) *
        (((P.Lgrid : ℝ) + 1) * (((P.ucap : ℝ) + 1) * (⌊L13 P.N 1.46⌋₊ : ℝ))) := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast [Nat.cast_sub hJ1] at this
      exact this
    have hM0 : (⌊L13 P.N 1.46⌋₊ : ℝ) ≤ L13 P.N 1.46 := Nat.floor_le (exp_pos _).le
    have hLg0 : (0 : ℝ) ≤ (P.Lgrid : ℝ) + 1 := by positivity
    have huc0 : (0 : ℝ) ≤ (P.ucap : ℝ) + 1 := by positivity
    have hX0 : (0 : ℝ) ≤ 12 * log (P.N : ℝ) * log (log (P.N : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hL0.le) hll0
    have hu : (P.ucap : ℝ) + 1 ≤ 4 * log (P.N : ℝ) + 6 := by linarith
    have h3 : ((P.J : ℝ) - 1) * (((P.Lgrid : ℝ) + 1) * (((P.ucap : ℝ) + 1) *
          (⌊L13 P.N 1.46⌋₊ : ℝ))) ≤
        (12 * log (P.N : ℝ) * log (log (P.N : ℝ))) * (4 * log (P.N : ℝ) + 6) *
          L13 P.N 1.46 := by
      have e1 : ((P.J : ℝ) - 1) * (((P.Lgrid : ℝ) + 1) * (((P.ucap : ℝ) + 1) *
          (⌊L13 P.N 1.46⌋₊ : ℝ))) =
          (((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1)) * ((P.ucap : ℝ) + 1) *
            (⌊L13 P.N 1.46⌋₊ : ℝ) := by ring
      rw [e1]
      exact mul_le_mul (mul_le_mul hgrid hu huc0 hX0) hM0 (Nat.cast_nonneg _)
        (mul_nonneg hX0 (by linarith))
    have h5 : (12 * log (P.N : ℝ) * log (log (P.N : ℝ))) * (4 * log (P.N : ℝ) + 6) ≤
        72 * (log (P.N : ℝ) + 1) ^ 3 := by
      have h6 : 12 * log (P.N : ℝ) * log (log (P.N : ℝ)) ≤
          12 * log (P.N : ℝ) * log (P.N : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN_ll (by linarith)
      linarith only [mul_le_mul_of_nonneg_right h6
          (show (0 : ℝ) ≤ 4 * log (P.N : ℝ) + 6 by linarith),
        pow_pos hL0 2, pow_pos hL0 3, hL0]
    calc (P.Sbad.card : ℝ) ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ (72 * (log (P.N : ℝ) + 1) ^ 3) * L13 P.N 1.46 :=
          mul_le_mul_of_nonneg_right h5 (exp_pos _).le
      _ ≤ exp (0.02 * Lambda13 P.N) * L13 P.N 1.46 :=
          mul_le_mul_of_nonneg_right h72 (exp_pos _).le
      _ = L13 P.N 1.48 := by
          rw [show exp (0.02 * Lambda13 (P.N : ℝ)) = L13 P.N 0.02 from rfl, L13_mul]; norm_num
  have hN0 : P.N ≠ 0 := by have := hP.four_le_N; omega
  -- the bound on `|Q_exc|`
  have hQb : (P.Qexc.card : ℝ) ≤ L13 P.N 1.49 := by
    have hsub : P.Qexc ⊆ P.N.primeFactors ∪ P.Sbad.biUnion (fun f => f.primeFactors) := by
      intro q hq
      unfold Params.Qexc at hq
      rw [Finset.mem_filter] at hq
      obtain ⟨-, hqp, hq2⟩ := hq
      rw [Finset.mem_union, Finset.mem_biUnion]
      rcases hq2 with hq2 | ⟨f, hf, hqf⟩
      · exact Or.inl (Nat.mem_primeFactors.2 ⟨hqp, hq2, hN0⟩)
      · exact Or.inr ⟨f, hf, Nat.mem_primeFactors.2 ⟨hqp, hqf, (Sbad_mem_bounds hP hL hf).1.ne'⟩⟩
    have hc : P.Qexc.card ≤ P.N.primeFactors.card + ∑ f ∈ P.Sbad, f.primeFactors.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcR : (P.Qexc.card : ℝ) ≤
        (P.N.primeFactors.card : ℝ) + ∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ) := by
      exact_mod_cast hc
    have hωN : (P.N.primeFactors.card : ℝ) ≤ 2 * log P.N :=
      omega_le_two_log (Nat.pos_of_ne_zero hN0) le_rfl
    have hsum : ∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ) ≤ P.Sbad.card * (2 * log (P.N : ℝ)) := by
      calc ∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ) ≤ ∑ f ∈ P.Sbad, (2 * log (P.N : ℝ)) :=
            Finset.sum_le_sum fun f hf => omega_le_two_log (Sbad_mem_bounds hP hL hf).1
              (Sbad_mem_bounds hP hL hf).2
        _ = P.Sbad.card * (2 * log (P.N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4' : 4 * (log (P.N : ℝ) + 1) ≤ exp (0.01 * Lambda13 P.N) := by
      rw [pow_one] at h4; exact h4
    calc (P.Qexc.card : ℝ) ≤ 2 * log (P.N : ℝ) + P.Sbad.card * (2 * log (P.N : ℝ)) := by
          linarith
      _ ≤ 2 * log (P.N : ℝ) + L13 P.N 1.48 * (2 * log (P.N : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hSb (show (0 : ℝ) ≤ 2 * log (P.N : ℝ) by linarith)
          linarith
      _ ≤ 4 * (log (P.N : ℝ) + 1) * L13 P.N 1.48 := by
          linarith only [mul_le_mul_of_nonneg_left hS1 hL0.le, hS1]
      _ ≤ exp (0.01 * Lambda13 P.N) * L13 P.N 1.48 := mul_le_mul_of_nonneg_right h4' (by linarith)
      _ = L13 P.N 1.49 := by
          rw [show exp (0.01 * Lambda13 (P.N : ℝ)) = L13 P.N 0.01 from rfl, L13_mul]; norm_num
  refine ⟨hSb, hQb, ?_⟩
  intro q hq hBq hqQ hqn
  have hB3 : 3 < P.B := by
    have : 2 ^ 100 ≤ P.B := Params.B_ge hP hL
    exact lt_of_lt_of_le (by norm_num) this
  have hnQ : (q ∣ P.N ∨ ∃ f ∈ P.Sbad, q ∣ f) → False := fun h =>
    hqn (by
      unfold Params.Qexc
      exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBq, hqQ⟩, hq, h⟩)
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h3 | hN
    · have := Nat.le_of_dvd (by norm_num) h3
      omega
    · exact hnQ (Or.inl hN)
  · intro f hf hqf
    exact hnQ (Or.inr ⟨f, hf, hqf⟩)

/-- **L3.6(1)** exceptional set sizes. -/
theorem lemma_3_6_1 (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    (P.Sbad.card : ℝ) ≤ L13 P.N 1.48 ∧ (P.Qexc.card : ℝ) ≤ L13 P.N 1.49 ∧
    ∀ q, q.Prime → P.B < q → q ≤ P.Q0 → q ∉ P.Qexc → ¬ q ∣ 3 * P.N ∧ ∀ f ∈ P.Sbad, ¬ q ∣ f := by
  have hF := card_Fbad_le hLS hPNT
  have h2 : EvParams fun P : Params => LargeN P.N ∧
      72 * (log (P.N : ℝ) + 1) ^ 3 ≤ exp (0.02 * Lambda13 P.N) ∧
      4 * (log (P.N : ℝ) + 1) ^ 1 ≤ exp (0.01 * Lambda13 P.N) := by
    apply EvParams.of_eventually
    filter_upwards [eventually_LargeN, polylog_le_L13 72 3 (show (0 : ℝ) < 0.02 by norm_num),
      polylog_le_L13 4 1 (show (0 : ℝ) < 0.01 by norm_num)] with N hL h72 h4 P hPN hP
    subst hPN
    exact ⟨hL, h72, h4⟩
  refine (hF.and h2).mono ?_
  rintro P hP ⟨hFb, hL, h72, h4⟩ -
  exact sbad_qexc_bounds P hP hL hFb h72 h4

/-! ### Proof of L3.6(2)

Following the paper: a Lagrange–Gauss reduced basis `(v₁, v₂)` of `Λ_{q,r_q}` (`exists_redBasis`);
non-skewness bounds `‖v₂‖² ≤ 4 q S_skew²` (`RedBasis.nsq_v₂_le`), i.e. the fundamental tile has
diameter `≤ ρ := 2 √q S_skew ≤ E_q L_N(1/3,−1.49)` (`rho_le_E`); the tiling argument
(`latBox_tile_bounds`, from the tiling lemma of `Prop22Box.lean`) gives
`|Λ ∩ box| = area/q + O(ρ·perimeter/q + ρ²/q)`; `latBox_two_sided` is the first two claims; the
primitive count is Möbius inversion (`latBoxPrim_asymp`). -/

/-- A Lagrange–Gauss reduced basis `(v₁, v₂)` of `Λ_{q,r_q}`: `|det| = q`. -/
structure RedBasis (q rq : ℕ) (v₁ v₂ : ℤ × ℤ) : Prop where
  red : LGReduced v₁ v₂
  span : ∀ w, Params.InLam q rq w ↔ InSpan v₁ v₂ w
  det : det2 v₁ v₂ ^ 2 = (q : ℤ) ^ 2

/-- `Λ_{q,r_q}` is the lattice spanned by `(q, 0), (r_q, 1)`. -/
theorem inLam_iff_inSpan (q rq : ℕ) (w : ℤ × ℤ) :
    Params.InLam q rq w ↔ InSpan ((q : ℤ), 0) ((rq : ℤ), 1) w := by
  obtain ⟨w1, w2⟩ := w
  constructor
  · intro h
    dsimp only [Params.InLam, InLz] at h
    obtain ⟨k, hk⟩ := h
    unfold InSpan
    refine ⟨k, w2, Prod.ext ?_ ?_⟩ <;> simp <;> linarith
  · rintro ⟨a, b, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp at h1 h2
    dsimp only [Params.InLam, InLz]
    refine ⟨a, ?_⟩
    rw [h1, h2]; ring

/-- The basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` is independent (`q ≥ 1`). -/
theorem det2_qr_ne (q rq : ℕ) (hq : 0 < q) : det2 ((q : ℤ), 0) ((rq : ℤ), 1) ≠ 0 := by
  have hdq : det2 ((q : ℤ), 0) ((rq : ℤ), 1) = q := by simp [det2]
  rw [hdq]; exact_mod_cast hq.ne'

/-- The norms of `(q, 0), (r_q, 1)` are at most the bound `B₀` of the Lagrange–Gauss program. -/
theorem nsq_qr_le (q rq : ℕ) :
    nsq ((q : ℤ), 0) ≤ (lgB0 ((q : ℤ), 0) ((rq : ℤ), 1) : ℤ) ^ 2 ∧
      nsq ((rq : ℤ), 1) ≤ (lgB0 ((q : ℤ), 0) ((rq : ℤ), 1) : ℤ) ^ 2 := by
  have h := Primitives.nsq_le_lgB0 ((q : ℤ), 0) ((rq : ℤ), 1)
  push_cast at h
  exact h

/-- `Λ_{q,r_q}` has a Lagrange–Gauss reduced basis (Prop. 2.3(1) applied to `(q,0), (r_q,1)`). -/
theorem exists_redBasis (q rq : ℕ) (hq : 0 < q) : ∃ v₁ v₂, RedBasis q rq v₁ v₂ := by
  have hdq : det2 ((q : ℤ), 0) ((rq : ℤ), 1) = q := by simp [det2]
  have hdet : det2 ((q : ℤ), 0) ((rq : ℤ), 1) ≠ 0 := by
    rw [hdq]; exact_mod_cast hq.ne'
  obtain ⟨⟨hred, hspan⟩, -, -⟩ :=
    prop_2_3_1 _ _ (det2_qr_ne q rq hq) _ (le_max_left _ _) (nsq_qr_le q rq)
  exact ⟨_, _, ⟨hred, fun w => (inLam_iff_inSpan q rq w).trans (hspan w).symm,
    by rw [det2_sq_eq_of_span hdet hspan, hdq]⟩⟩

/-- Non-skewness bounds the second reduced vector: `‖v₂‖² ≤ (4/3) q S² ≤ 4 q S²`. -/
theorem RedBasis.nsq_v₂_le {P : Params} {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ}
    (hb : RedBasis q rq v₁ v₂) (hS : 1 ≤ (P.Sskew : ℝ)) (hns : P.NonSkewed q rq) :
    (nsq v₂ : ℝ) ≤ 4 * q * (P.Sskew : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by positivity
  have hq2 : ((q : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq.ne')
  have hdq : det2 v₁ v₂ ≠ 0 := fun h => hq2 (by rw [← hb.det, h]; norm_num)
  have hv1ne : v₁ ≠ 0 := fun h => hdq (by rw [h]; simp [det2])
  have hv1 : Params.InLam q rq v₁ := (hb.span v₁).2 (by unfold InSpan; exact ⟨1, 0, by simp⟩)
  have hn1 : (q : ℝ) / (P.Sskew : ℝ) ^ 2 ≤ nsq v₁ := hns v₁ hv1ne hv1
  -- Proposition 2.3(1): `‖v₁‖₂‖v₂‖₂ ≤ (2/√3) det(Λ_{q,r_q}) = (2/√3) q`
  have hsp : ∀ v, InSpan v₁ v₂ v ↔ InSpan ((q : ℤ), 0) ((rq : ℤ), 1) v := fun v =>
    (hb.span v).symm.trans (inLam_iff_inSpan q rq v)
  have hdet := ((prop_2_3_1 _ _ (det2_qr_ne q rq hq) _ (le_max_left _ _)
    (nsq_qr_le q rq)).2.2 v₁ v₂ hb.red hsp).2.2.2.2
  have hdet' : (3 : ℝ) * ((nsq v₁ : ℝ) * nsq v₂) ≤ 4 * (q : ℝ) ^ 2 := by
    have hdq : |((det2 ((q : ℤ), 0) ((rq : ℤ), 1) : ℤ) : ℝ)| = q := by simp [det2]
    rw [hdq] at hdet
    have h0 : 0 ≤ norm2 v₁ * norm2 v₂ := by unfold norm2; positivity
    have h2 := pow_le_pow_left₀ h0 hdet 2
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), norm2, norm2,
      Real.sq_sqrt (by exact_mod_cast nsq_nonneg v₁),
      Real.sq_sqrt (by exact_mod_cast nsq_nonneg v₂)] at h2
    nlinarith
  have hn2 : (0 : ℝ) ≤ nsq v₂ := by exact_mod_cast nsq_nonneg v₂
  have hq1 : (q : ℝ) ≤ nsq v₁ * (P.Sskew : ℝ) ^ 2 := (div_le_iff₀ hS2).1 hn1
  have h3 : (nsq v₂ : ℝ) * q ≤ nsq v₂ * (nsq v₁ * (P.Sskew : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hq1 hn2
  have h5 : (q : ℝ) * nsq v₂ ≤ (q : ℝ) * (4 * q * (P.Sskew : ℝ) ^ 2) := by
    nlinarith [h3, mul_le_mul_of_nonneg_right hdet' hS2.le,
      mul_nonneg (sq_nonneg (q : ℝ)) hS2.le]
  exact le_of_mul_le_mul_left h5 hq0

/-- `InLambda` (Prop. 2.2, `n = 2`, `m = −r_q`) is membership in `Λ_{q,r_q}`. -/
theorem inLambda2_iff (q rq : ℕ) (a b : ℤ) :
    InLambda (n := 2) (q : ℤ) (-(rq : ℤ)) ![a, b] ↔ Params.InLam q rq (a, b) := by
  have e : ∑ s : Fin 2, (![a, b] : Fin 2 → ℤ) s * (-(rq : ℤ)) ^ (s : ℕ) = a - rq * b := by
    rw [Fin.sum_univ_two]; simp <;> ring
  show (q : ℤ) ∣ ∑ s : Fin 2, (![a, b] : Fin 2 → ℤ) s * (-(rq : ℤ)) ^ (s : ℕ) ↔
    (q : ℤ) ∣ a - rq * b
  rw [e]

/-- Coordinates of a lattice vector with `‖v‖² ≤ ρ²` are at most `ρ`. -/
theorem abs_comp_le {v : ℤ × ℤ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (h : (nsq v : ℝ) ≤ ρ ^ 2) :
    |(v.1 : ℝ)| ≤ ρ ∧ |(v.2 : ℝ)| ≤ ρ := by
  have h' : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ ρ ^ 2 := by
    have : ((nsq v : ℤ) : ℝ) = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by simp [nsq]
    linarith
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v.2 : ℝ)]) hρ0,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v.1 : ℝ)]) hρ0⟩

open Classical in
/-- **Tiling argument** (the paper's proof of (2)), from the `n`-dimensional version
`box_count_bounds` of `Prop22Box.lean` with `n = 2`, `N = q`, `m = −r_q`: if `(v₁, v₂)` is a
reduced basis of `Λ_{q,r_q}` and `‖v₂‖ ≤ ρ`, then (tiles of diameter `≤ ρ` about each point)
`(a₁−a₀−2ρ)(b₁−b₀−2ρ)/q ≤ |Λ ∩ box| ≤ (a₁−a₀+2ρ)(b₁−b₀+2ρ)/q` when both widths are `≥ 2ρ`. -/
theorem latBox_tile_bounds {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : (nsq v₂ : ℝ) ≤ ρ ^ 2) {a₀ a₁ b₀ b₁ : ℤ}
    (hwa : 2 * ρ ≤ (a₁ : ℝ) - a₀) (hwb : 2 * ρ ≤ (b₁ : ℝ) - b₀) :
    ((a₁ : ℝ) - a₀ - 2 * ρ) * ((b₁ : ℝ) - b₀ - 2 * ρ) / q ≤
        (((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).card : ℝ) ∧
    (((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).card : ℝ) ≤
        ((a₁ : ℝ) - a₀ + 2 * ρ) * ((b₁ : ℝ) - b₀ + 2 * ρ) / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hv1 : (nsq v₁ : ℝ) ≤ ρ ^ 2 := le_trans (by exact_mod_cast hb.red.le) hρ
  obtain ⟨c11, c12⟩ := abs_comp_le hρ0 hv1
  obtain ⟨c21, c22⟩ := abs_comp_le hρ0 hρ
  let B : Fin 2 → Fin 2 → ℤ := ![![v₁.1, v₁.2], ![v₂.1, v₂.2]]
  have hmem : ∀ i, InLambda (n := 2) (q : ℤ) (-(rq : ℤ)) (B i) := by
    intro i
    fin_cases i
    · exact (inLambda2_iff q rq v₁.1 v₁.2).2
        ((hb.span v₁).2 (by unfold InSpan; exact ⟨1, 0, by simp⟩))
    · exact (inLambda2_iff q rq v₂.1 v₂.2).2
        ((hb.span v₂).2 (by unfold InSpan; exact ⟨0, 1, by simp⟩))
  have hspan : ∀ h : Fin 2 → ℤ, InLambda (n := 2) (q : ℤ) (-(rq : ℤ)) h →
      ∃ c : Fin 2 → ℤ, ∀ s, h s = ∑ i, c i * B i s := by
    intro h hh
    have hh' : h = ![h 0, h 1] := by
      funext s; fin_cases s <;> rfl
    rw [hh'] at hh
    have hw := (hb.span (h 0, h 1)).1 ((inLambda2_iff q rq (h 0) (h 1)).1 hh)
    obtain ⟨a, b, hab⟩ := hw
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp at h1 h2
    refine ⟨![a, b], fun s => ?_⟩
    fin_cases s
    · simp [B, Fin.sum_univ_two]; linarith
    · simp [B, Fin.sum_univ_two]; linarith
  have hdetN : |(Matrix.of B).det| = (q : ℤ) := by
    have h1 : (Matrix.of B).det = det2 v₁ v₂ := by
      simp only [B]
      rw [show (Matrix.of ![![v₁.1, v₁.2], ![v₂.1, v₂.2]]) = !![v₁.1, v₁.2; v₂.1, v₂.2] from rfl,
        Matrix.det_fin_two_of]
      simp [det2]
    rw [h1]
    have := (sq_eq_sq_iff_abs_eq_abs (det2 v₁ v₂) (q : ℤ)).1 hb.det
    rw [this, Nat.abs_cast]
  have hη : ∀ θ : Fin 2 → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ ρ := by
    intro θ hθ s
    have hθ0 := hθ 0
    have hθ1 := hθ 1
    have a0 : |θ 0| ≤ 1 / 2 := abs_le.2 ⟨hθ0.1, hθ0.2.le⟩
    have a1 : |θ 1| ≤ 1 / 2 := abs_le.2 ⟨hθ1.1, hθ1.2.le⟩
    have key : ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → |θ 0 * x + θ 1 * y| ≤ ρ := by
      intro x y hx hy
      calc |θ 0 * x + θ 1 * y| ≤ |θ 0 * x| + |θ 1 * y| := abs_add_le _ _
        _ = |θ 0| * |x| + |θ 1| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 / 2 * ρ + 1 / 2 * ρ :=
            add_le_add (mul_le_mul a0 hx (abs_nonneg _) (by norm_num))
              (mul_le_mul a1 hy (abs_nonneg _) (by norm_num))
        _ = ρ := by ring
    rw [Fin.sum_univ_two]
    fin_cases s
    · exact key _ _ (by simpa [B] using c11) (by simpa [B] using c21)
    · exact key _ _ (by simpa [B] using c12) (by simpa [B] using c22)
  have hW : ∀ i : Fin 2, 2 * ρ ≤
      (((![a₁, b₁] : Fin 2 → ℤ) i : ℤ) : ℝ) - ((![a₀, b₀] : Fin 2 → ℤ) i : ℤ) := by
    intro i; fin_cases i
    · simpa using hwa
    · simpa using hwb
  obtain ⟨hlo, hup⟩ := box_count_bounds (n := 2) (q : ℤ) (-(rq : ℤ)) 0 (by exact_mod_cast hq)
      (by norm_num)
    B hmem hspan hdetN ρ hη ![a₀, b₀] ![a₁, b₁] hW
  have hcard : (boxCoset (n := 2) (q : ℤ) (-(rq : ℤ)) 0 ![a₀, b₀] ![a₁, b₁]).card =
      ((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).card := by
    apply Finset.card_nbij' (fun c => (c 0, c 1)) (fun w => ![w.1, w.2])
    · intro c hc
      have hc' := hc
      simp only [boxCoset, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc, Fin.forall_fin_two] at hc'
      obtain ⟨⟨h0, h1⟩, hd⟩ := hc'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨by simpa using h0, by simpa using h1⟩, ?_⟩
      have := (inLambda2_iff q rq (c 0) (c 1)).1 (by
        have hc2 : c = ![c 0, c 1] := by funext s; fin_cases s <;> rfl
        rw [← hc2]; simpa only [InLambda, sub_zero] using hd)
      exact this
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
      obtain ⟨⟨h0, h1⟩, hd⟩ := hw
      simp only [boxCoset, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc, Fin.forall_fin_two]
      refine ⟨⟨by simpa using h0, by simpa using h1⟩, ?_⟩
      rw [sub_zero]
      exact (inLambda2_iff q rq w.1 w.2).2 hd
    · intro c hc; funext s; fin_cases s <;> rfl
    · intro w hw; rfl
  rw [hcard] at hlo hup
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hlo hup
  simp only [Int.cast_natCast] at hlo hup
  constructor
  · rw [div_le_iff₀ hq0]; linarith
  · rw [le_div_iff₀ hq0]; linarith

/-- The integer corners of `B_q = [⌈¾E⌉, E] × [⌈E/8⌉, ⌊E/4⌋]`. -/
def bqA0 (E : ℕ) : ℤ := ⌈(3 : ℚ) * E / 4⌉
def bqB0 (E : ℕ) : ℤ := ⌈(E : ℚ) / 8⌉
def bqB1 (E : ℕ) : ℤ := ⌊(E : ℚ) / 4⌋

open Classical in
theorem Params.latBox_eq (P : Params) (q rq : ℕ) :
    P.latBox q rq = (Finset.Icc (bqA0 (P.Efun q)) (P.Efun q : ℤ) ×ˢ
      Finset.Icc (bqB0 (P.Efun q)) (bqB1 (P.Efun q))).filter (Params.InLam q rq) := rfl

theorem bq_bounds (E : ℕ) :
    (3 : ℝ) * E / 4 ≤ bqA0 E ∧ (bqA0 E : ℝ) < 3 * E / 4 + 1 ∧
    (E : ℝ) / 8 ≤ bqB0 E ∧ (bqB0 E : ℝ) < E / 8 + 1 ∧
    (bqB1 E : ℝ) ≤ E / 4 ∧ (E : ℝ) / 4 < bqB1 E + 1 := by
  have h1 : (3 : ℚ) * E / 4 ≤ bqA0 E := Int.le_ceil _
  have h2 : (bqA0 E : ℚ) < (3 : ℚ) * E / 4 + 1 := Int.ceil_lt_add_one _
  have h3 : (E : ℚ) / 8 ≤ bqB0 E := Int.le_ceil _
  have h4 : (bqB0 E : ℚ) < (E : ℚ) / 8 + 1 := Int.ceil_lt_add_one _
  have h5 : (bqB1 E : ℚ) ≤ (E : ℚ) / 4 := Int.floor_le _
  have h6 : (E : ℚ) / 4 < bqB1 E + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h2; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h4; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h6; push_cast at this; exact this

/-- `1 ≤ S_skew` and `ln S_skew ≤ Λ̂_{1/3}/2 + 2`. -/
theorem Sskew_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    1 ≤ (P.Sskew : ℝ) ∧ log (P.Sskew : ℝ) ≤ (P.Λ13h : ℝ) / 2 + 2 := by
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  obtain ⟨hS0, hlo, hhi⟩ := Params.expWin_log hP.Sskew_win (by linarith)
  refine ⟨?_, hhi⟩
  have : 0 ≤ log (P.Sskew : ℝ) := by linarith
  exact (Real.log_nonneg_iff hS0).1 this

/-- `ρ = 2 √q S_skew ≤ E_q L_N(1/3, −1.49)`. -/
theorem rho_le_E {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) :
    2 * sqrt (q : ℝ) * P.Sskew ≤ (P.Efun q : ℝ) * L13 P.N (-1.49) := by
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  obtain ⟨hE1, -, hE1000⟩ := Params.E_log hP hL hBq hqQ
  obtain ⟨hS1, hSlog⟩ := Sskew_facts hP hL
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have hE0 : (0 : ℝ) < P.Efun q := by linarith
  have hsq0 : 0 < sqrt (q : ℝ) := Real.sqrt_pos.2 hq0
  have hρ0 : 0 < 2 * sqrt (q : ℝ) * P.Sskew := mul_pos (mul_pos (by norm_num) hsq0) hS0
  have hL13pos : 0 < L13 P.N (-1.49) := exp_pos _
  have hR0 : 0 < (P.Efun q : ℝ) * L13 P.N (-1.49) := mul_pos hE0 hL13pos
  have hL13 : log (L13 P.N (-1.49)) = -1.49 * Lambda13 (P.N : ℝ) := by
    unfold L13; rw [Real.log_exp]
  rw [← Real.log_le_log_iff hρ0 hR0]
  rw [Real.log_mul (mul_pos (by norm_num) hsq0).ne' hS0.ne',
    Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hsq0.ne',
    Real.log_mul hE0.ne' hL13pos.ne', Real.log_sqrt hq0.le, hL13]
  have h2 : log (2 : ℝ) ≤ 1 := by have := Real.log_two_lt_d9; linarith
  linarith

/-- `L_N(1/3, −1.49) ≤ 1/10000`. -/
theorem L13_neg149_le {P : Params} (hL : LargeN P.N) : L13 P.N (-1.49) ≤ 1 / 10000 := by
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hx : (10000 : ℝ) ≤ exp (1.49 * Lambda13 (P.N : ℝ)) := by
    have := Real.add_one_le_exp (1.49 * Lambda13 (P.N : ℝ)); linarith
  calc L13 P.N (-1.49) = 1 / exp (1.49 * Lambda13 (P.N : ℝ)) := by
        unfold L13; rw [one_div, ← Real.exp_neg]; congr 1; ring
    _ ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hx

/-- The first two claims of L3.6(2): `E²/(33q) ≤ |Λ ∩ B_q| ≤ E²/(31q)`. -/
theorem latBox_two_sided {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q rq : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hns : P.NonSkewed q rq) :
    (P.Efun q : ℝ) ^ 2 / (33 * q) ≤ (P.latBox q rq).card ∧
      ((P.latBox q rq).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by
  have hq0' : 0 < q := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0'
  obtain ⟨-, -, hE1000⟩ := Params.E_log hP hL hBq hqQ
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  have hρE := rho_le_E hP hL hBq hqQ
  have hL13 := L13_neg149_le hL
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * sqrt (q : ℝ) * P.Sskew := ⟨_, rfl⟩
  rw [← hρ] at hρE
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ10 : ρ ≤ (P.Efun q : ℝ) / 10000 := by
    calc ρ ≤ (P.Efun q : ℝ) * L13 P.N (-1.49) := hρE
      _ ≤ (P.Efun q : ℝ) * (1 / 10000) :=
          mul_le_mul_of_nonneg_left hL13 (by linarith)
      _ = (P.Efun q : ℝ) / 10000 := by ring
  obtain ⟨v₁, v₂, hb⟩ := exists_redBasis q rq hq0'
  have hv2 : (nsq v₂ : ℝ) ≤ ρ ^ 2 := by
    have := hb.nsq_v₂_le (P := P) hq0' hS1 hns
    calc (nsq v₂ : ℝ) ≤ 4 * q * (P.Sskew : ℝ) ^ 2 := this
      _ = ρ ^ 2 := by rw [hρ, mul_pow, mul_pow, Real.sq_sqrt hq0.le]; norm_num
  have hEq : (1000 : ℚ) ≤ P.Efun q := by
    have : 1000 ≤ P.Efun q := by exact_mod_cast hE1000
    exact_mod_cast this
  have ha : bqA0 (P.Efun q) ≤ (P.Efun q : ℤ) := by
    unfold bqA0
    refine Int.ceil_le.2 ?_
    push_cast
    linarith
  have hb' : bqB0 (P.Efun q) ≤ bqB1 (P.Efun q) := by
    unfold bqB0 bqB1
    refine Int.le_floor.2 ?_
    have := Int.ceil_lt_add_one ((P.Efun q : ℚ) / 8)
    linarith
  have hwa : 2 * ρ ≤ ((P.Efun q : ℤ) : ℝ) - bqA0 (P.Efun q) := by
    push_cast; obtain ⟨c1, c2, -⟩ := bq_bounds (P.Efun q); linarith
  have hwb : 2 * ρ ≤ (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) := by
    obtain ⟨-, -, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q); linarith
  obtain ⟨klow, kup⟩ := latBox_tile_bounds hq0' hb hρ0 hv2 hwa hwb
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  push_cast at klow kup
  rw [Params.latBox_eq]
  have hX : (0.2488 : ℝ) * P.Efun q ≤ (P.Efun q : ℝ) - bqA0 (P.Efun q) - 2 * ρ := by linarith
  have hY : (0.1228 : ℝ) * P.Efun q ≤ (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) - 2 * ρ := by
    linarith
  have hXY := mul_le_mul hX hY (by linarith) (by linarith)
  have hU1 : (P.Efun q : ℝ) - bqA0 (P.Efun q) + 2 * ρ ≤ 0.2502 * P.Efun q := by linarith
  have hU2 : (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) + 2 * ρ ≤ 0.1252 * P.Efun q := by linarith
  have hU1' : 0 ≤ (P.Efun q : ℝ) - bqA0 (P.Efun q) + 2 * ρ := by linarith
  have hU2' : 0 ≤ (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) + 2 * ρ := by linarith
  have hUU := mul_le_mul hU1 hU2 hU2' (by linarith)
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hq0).1 klow
    linarith only [this, hXY, sq_nonneg (P.Efun q : ℝ)]
  · rw [le_div_iff₀ (by linarith)]
    have := (le_div_iff₀ hq0).1 kup
    linarith only [this, hUU, sq_nonneg (P.Efun q : ℝ)]

/-! #### Primitive count: Möbius inversion with the non-skewness cut-off -/

/-- `∑_{e ≥ 1} μ(e)/e² = 6/π²` (Mathlib: `L(μ, 2) = 1/ζ(2)`, `ζ(2) = π²/6`). -/
theorem moebius_sq_hasSum :
    HasSum (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2) (6 / π ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h1
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      ((6 / π ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (pow_ne_zero 2 hπ)]
    linear_combination 6 * h1
  have hsum : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  have h2 := hsum.LSeriesHasSum
  rw [hL] at h2
  have h2' : HasSum (LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2)
      ((6 / π ^ 2 : ℝ) : ℂ) := h2
  have hterm : ∀ n : ℕ, LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 n =
      (((ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · first
        | simp [LSeries.term_of_ne_zero hn, Complex.cpow_two]
        | simp [LSeries.term_of_ne_zero hn]
  rw [funext hterm] at h2'
  exact Complex.hasSum_ofReal.1 h2'

/-- Partial sums of `μ(e)/e²`: `|∑_{e ≤ M} μ(e)/e² − 6/π²| ≤ 2/M`. -/
theorem moebius_partial (M : ℕ) (hM : 1 ≤ M) :
    |∑ e ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 - 6 / π ^ 2| ≤
      2 / (M : ℝ) := by
  have hT := moebius_sq_hasSum.tendsto_sum_nat
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hf] at hT
  have h0 : f 0 = 0 := by simp [hf]
  have hS : ∑ e ∈ Finset.Icc 1 M, f e = ∑ e ∈ Finset.range (M + 1), f e := by
    apply Finset.sum_subset
    · intro e he
      simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢
      omega
    · intro e he hne
      have : e = 0 := by
        simp only [Finset.mem_Icc, Finset.mem_range] at he hne
        omega
      subst this
      exact h0
  have hfe : ∑ e ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 =
      ∑ e ∈ Finset.Icc 1 M, f e := by rw [hf]
  have hlim : Filter.Tendsto
      (fun n => |∑ e ∈ Finset.range n, f e - ∑ e ∈ Finset.range (M + 1), f e|)
      Filter.atTop (nhds |6 / π ^ 2 - ∑ e ∈ Finset.range (M + 1), f e|) :=
    (hT.sub_const _).abs
  have hb : |6 / π ^ 2 - ∑ e ∈ Finset.range (M + 1), f e| ≤ 2 / ((M : ℝ) + 1) := by
    refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩)
    rw [← Finset.sum_Ico_eq_sub _ hn]
    calc |∑ e ∈ Finset.Ico (M + 1) n, f e| ≤ ∑ e ∈ Finset.Ico (M + 1) n, |f e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Ico (M + 1) n, ((e : ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_le_sum
          intro e he
          have he1 : 1 ≤ e := by
            have := (Finset.mem_Ico.1 he).1; omega
          have he0 : (0 : ℝ) < (e : ℝ) ^ 2 := by
            have : (0 : ℝ) < e := by exact_mod_cast he1
            positivity
          rw [hf]
          simp only
          rw [abs_div, abs_of_pos he0, ← one_div]
          refine div_le_div_of_nonneg_right ?_ he0.le
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      _ = ∑ e ∈ Finset.Ioo M n, ((e : ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_Ico, Finset.mem_Ioo]
          omega
      _ ≤ 2 / ((M : ℝ) + 1) := sum_Ioo_inv_sq_le M n
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [hfe, hS, abs_sub_comm]
  refine hb.trans ?_
  rw [div_le_div_iff₀ (by linarith) hM0]
  nlinarith

/-- `∑_{e ≤ T} 1/e ≤ 1 + ln T`. -/
theorem harm_le (T : ℕ) : ∑ e ∈ Finset.Icc 1 T, (1 : ℝ) / e ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- The abstract summation: Möbius inversion with the vanishing cut-off `T`. -/
theorem prim_main_est {E T : ℕ} (hT1 : 1 ≤ T) (hTE : T ≤ E) (cnt : ℕ → ℝ)
    (prim q A B ρ : ℝ) (hq : 0 < q) (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (H1 : prim = ∑ e ∈ Finset.Icc 1 E, (ArithmeticFunction.moebius e : ℝ) * cnt e)
    (H2 : ∀ e ∈ Finset.Icc 1 E, T < e → cnt e = 0)
    (H3 : ∀ e ∈ Finset.Icc 1 T, |cnt e - A * B / ((e : ℝ) ^ 2 * q)| ≤
        (5 * ρ * (A + B) / e + 25 * ρ ^ 2) / q)
    (Z : |∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 - 6 / π ^ 2| ≤
        2 / (T : ℝ)) :
    |prim - 6 / π ^ 2 * (A * B / q)| ≤
      (5 * ρ * (A + B) * (1 + Real.log E) + 25 * ρ ^ 2 * T + 2 * (A * B) / T) / q := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hsub : Finset.Icc 1 T ⊆ Finset.Icc 1 E := Finset.Icc_subset_Icc le_rfl hTE
  have h1 : prim = ∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) * cnt e := by
    rw [H1]
    symm
    apply Finset.sum_subset hsub
    intro e he hne
    have h2 : T < e := by
      simp only [Finset.mem_Icc] at he hne
      omega
    rw [H2 e he h2, mul_zero]
  have e1 : ∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) *
      (A * B / ((e : ℝ) ^ 2 * q)) =
      A * B / q * ∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have : (e : ℝ) ≠ 0 := by
      have : 1 ≤ e := (Finset.mem_Icc.1 he).1
      exact_mod_cast (by omega : e ≠ 0)
    field_simp
  have hdiff : prim - 6 / π ^ 2 * (A * B / q) =
      ∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) *
        (cnt e - A * B / ((e : ℝ) ^ 2 * q)) +
      A * B / q * (∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) ^ 2 -
        6 / π ^ 2) := by
    rw [h1]
    simp only [mul_sub, Finset.sum_sub_distrib, e1]
    ring
  have hμ : ∀ e : ℕ, |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := fun e => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hconst : ∑ _e ∈ Finset.Icc 1 T, (25 * ρ ^ 2 : ℝ) = 25 * ρ ^ 2 * T := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
  have hlogT : Real.log T ≤ Real.log E :=
    Real.log_le_log hTpos (by exact_mod_cast hTE)
  have hharm := (harm_le T).trans (by linarith : 1 + Real.log T ≤ 1 + Real.log E)
  have hAB : 0 ≤ 5 * ρ * (A + B) := by positivity
  have hsum1 : |∑ e ∈ Finset.Icc 1 T, (ArithmeticFunction.moebius e : ℝ) *
      (cnt e - A * B / ((e : ℝ) ^ 2 * q))| ≤
      (5 * ρ * (A + B) * (1 + Real.log E) + 25 * ρ ^ 2 * T) / q := by
    calc _ ≤ ∑ e ∈ Finset.Icc 1 T, |(ArithmeticFunction.moebius e : ℝ) *
            (cnt e - A * B / ((e : ℝ) ^ 2 * q))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 T, (5 * ρ * (A + B) * (1 / (e : ℝ)) + 25 * ρ ^ 2) / q := by
          apply Finset.sum_le_sum
          intro e he
          rw [abs_mul]
          calc _ ≤ 1 * |cnt e - A * B / ((e : ℝ) ^ 2 * q)| :=
                mul_le_mul_of_nonneg_right (hμ e) (abs_nonneg _)
            _ = |cnt e - A * B / ((e : ℝ) ^ 2 * q)| := one_mul _
            _ ≤ (5 * ρ * (A + B) / e + 25 * ρ ^ 2) / q := H3 e he
            _ = _ := by rw [mul_one_div]
      _ = (5 * ρ * (A + B) * ∑ e ∈ Finset.Icc 1 T, (1 / (e : ℝ)) +
            25 * ρ ^ 2 * T) / q := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hq.le
          have := mul_le_mul_of_nonneg_left hharm hAB
          linarith
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * B / q)]
  have h2 := mul_le_mul_of_nonneg_left Z (by positivity : 0 ≤ A * B / q)
  have hfin : (5 * ρ * (A + B) * (1 + Real.log E) + 25 * ρ ^ 2 * T) / q + A * B / q * (2 / T) =
      (5 * ρ * (A + B) * (1 + Real.log E) + 25 * ρ ^ 2 * T + 2 * (A * B) / T) / q := by
    ring
  linarith

open Classical in
/-- `μ`-inversion of the primitive count: `|prim| = ∑_{e ≤ E} μ(e) N(e)`. -/
theorem prim_card_moebius (P : Params) (q rq : ℕ)
    (hbox : ∀ w ∈ P.latBox q rq, 1 ≤ w.1 ∧ w.1 ≤ (P.Efun q : ℤ) ∧ 1 ≤ w.2) :
    ((P.latBoxPrim q rq).card : ℤ) = ∑ e ∈ Finset.Icc 1 (P.Efun q),
      ArithmeticFunction.moebius e *
        (((P.latBox q rq).filter fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℤ) := by
  have h1 : ((P.latBoxPrim q rq).card : ℤ) =
      ∑ w ∈ P.latBox q rq, if Int.gcd w.1 w.2 = 1 then (1 : ℤ) else 0 := by
    simp only [Params.latBoxPrim, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have h2 : ∀ w ∈ P.latBox q rq, (if Int.gcd w.1 w.2 = 1 then (1 : ℤ) else 0) =
      ∑ e ∈ Finset.Icc 1 (P.Efun q), if e ∣ w.1.natAbs ∧ e ∣ w.2.natAbs then
        ArithmeticFunction.moebius e else 0 := by
    intro w hw
    obtain ⟨hw1, hw2, hw3⟩ := hbox w hw
    have e1 : (w.1.natAbs : ℤ) = w.1 := Int.natAbs_of_nonneg (by omega)
    have ha : 0 < w.1.natAbs := by omega
    have haM : w.1.natAbs ≤ P.Efun q := by omega
    rw [BoxCount.moeb_sum (P.Efun q) w.1.natAbs w.2.natAbs ha haM]
    have hc : Nat.Coprime w.1.natAbs w.2.natAbs ↔ Int.gcd w.1 w.2 = 1 := Iff.rfl
    simp only [hc]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hf : (P.latBox q rq).filter (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2) =
      (P.latBox q rq).filter (fun w : ℤ × ℤ => e ∣ w.1.natAbs ∧ e ∣ w.2.natAbs) :=
    Finset.filter_congr (fun w _ => by rw [Int.natCast_dvd, Int.natCast_dvd])
  rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- Coordinates of points of `Λ ∩ B_q`. -/
theorem latBox_coords {P : Params} {q rq : ℕ} (hE : (1000 : ℝ) ≤ P.Efun q) :
    ∀ w ∈ P.latBox q rq, 1 ≤ w.1 ∧ w.1 ≤ (P.Efun q : ℤ) ∧ 1 ≤ w.2 := by
  intro w hw
  rw [Params.latBox_eq] at hw
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  have ha : (1 : ℤ) ≤ bqA0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqA0 (P.Efun q) := by linarith
    exact_mod_cast this
  have hb : (1 : ℤ) ≤ bqB0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqB0 (P.Efun q) := by linarith
    exact_mod_cast this
  exact ⟨by linarith, h2, by linarith⟩

/-- Scaling `w ↦ e w` preserves membership in `Λ_{q,r_q}` for `e` prime to `q`. -/
theorem inLam_mul_iff {q rq e : ℕ} (hc : IsCoprime (q : ℤ) (e : ℤ)) (x y : ℤ) :
    Params.InLam q rq ((e : ℤ) * x, (e : ℤ) * y) ↔ Params.InLam q rq (x, y) := by
  dsimp only [Params.InLam, InLz]
  constructor
  · intro h
    have h' : (q : ℤ) ∣ (x - rq * y) * e := by
      have : (e : ℤ) * x - rq * (e * y) = (x - rq * y) * e := by ring
      rw [← this]; exact h
    exact hc.dvd_of_dvd_mul_right h'
  · intro h
    have : (e : ℤ) * x - rq * (e * y) = e * (x - rq * y) := by ring
    rw [this]; exact Dvd.dvd.mul_left h _

open Classical in
/-- The points of `Λ ∩ box` with `e ∣ both coordinates` are the `e`-multiples of the points of
`Λ ∩ e⁻¹ box` (`e` prime to `q`). -/
theorem scale_card (q rq e : ℕ) (he : 0 < e) (hcop : Nat.Coprime e q) (a₀ a₁ b₀ b₁ : ℤ) :
    (((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).filter
        (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2)).card =
    ((Finset.Icc (-((-a₀) / e)) (a₁ / e) ×ˢ Finset.Icc (-((-b₀) / e)) (b₁ / e)).filter
        (Params.InLam q rq)).card := by
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hc : IsCoprime (q : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  have hlo : ∀ x z : ℤ, -((-x) / e) ≤ z ↔ x ≤ z * e := by
    intro x z
    rw [neg_le, Int.le_ediv_iff_mul_le he']
    constructor <;> intro h <;> linarith
  have hhi : ∀ x z : ℤ, z ≤ x / e ↔ z * e ≤ x := fun x z => Int.le_ediv_iff_mul_le he'
  apply Finset.card_nbij' (fun w : ℤ × ℤ => (w.1 / e, w.2 / e))
    (fun w : ℤ × ℤ => ((e : ℤ) * w.1, (e : ℤ) * w.2))
  · rintro ⟨x, y⟩ hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hl⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hw
    subst hk1 hk2
    rw [Int.mul_ediv_cancel_left _ he'.ne', Int.mul_ediv_cancel_left _ he'.ne']
    exact ⟨⟨⟨(hlo _ _).2 (by linarith), (hhi _ _).2 (by linarith)⟩,
      (hlo _ _).2 (by linarith), (hhi _ _).2 (by linarith)⟩, (inLam_mul_iff hc _ _).1 hl⟩
  · rintro ⟨x, y⟩ hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hl⟩ := hw
    have g1 := (hlo _ _).1 h1
    have g2 := (hhi _ _).1 h2
    have g3 := (hlo _ _).1 h3
    have g4 := (hhi _ _).1 h4
    exact ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      (inLam_mul_iff hc _ _).2 hl⟩, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · rintro ⟨x, y⟩ hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
    obtain ⟨-, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hw
    subst hk1 hk2
    exact Prod.ext (by simp only; rw [Int.mul_ediv_cancel_left _ he'.ne'])
      (by simp only; rw [Int.mul_ediv_cancel_left _ he'.ne'])
  · rintro ⟨x, y⟩ _
    exact Prod.ext (Int.mul_ediv_cancel_left _ he'.ne') (Int.mul_ediv_cancel_left _ he'.ne')

/-- `⌊x/e⌋` as a real. -/
theorem ediv_real (x : ℤ) (e : ℕ) (he : 0 < e) :
    ((x / e : ℤ) : ℝ) ≤ (x : ℝ) / e ∧ (x : ℝ) / e < ((x / e : ℤ) : ℝ) + 1 := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (0 : ℤ) ≤ x % e := Int.emod_nonneg _ (by exact_mod_cast he.ne')
  have h2 : x % e < e := Int.emod_lt_of_pos _ (by exact_mod_cast he)
  have h3 : (e : ℤ) * (x / e) + x % e = x := Int.mul_ediv_add_emod x e
  have h3' : (e : ℝ) * ((x / e : ℤ) : ℝ) + ((x % e : ℤ) : ℝ) = x := by exact_mod_cast h3
  have h1' : (0 : ℝ) ≤ ((x % e : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((x % e : ℤ) : ℝ) < e := by exact_mod_cast h2
  constructor
  · rw [le_div_iff₀ he0]; nlinarith
  · rw [div_lt_iff₀ he0]; nlinarith

/-- One-dimensional enlargement to width `≥ 2ρ`. -/
theorem enlarge_width {ρ X : ℝ} (hρ1 : 1 ≤ ρ) (hX : 0 ≤ X) (lo hi : ℤ)
    (h : (hi : ℝ) - lo ≤ X) :
    ∃ W : ℤ, hi ≤ W ∧ 2 * ρ ≤ (W : ℝ) - lo ∧ (W : ℝ) - lo ≤ X + 3 * ρ := by
  have hc1 := Int.le_ceil (2 * ρ)
  have hc2 := Int.ceil_lt_add_one (2 * ρ)
  refine ⟨max hi (lo + ⌈2 * ρ⌉), le_max_left _ _, ?_, ?_⟩
  · have h0 : lo + ⌈2 * ρ⌉ ≤ max hi (lo + ⌈2 * ρ⌉) := le_max_right _ _
    have h' : ((lo + ⌈2 * ρ⌉ : ℤ) : ℝ) ≤ ((max hi (lo + ⌈2 * ρ⌉) : ℤ) : ℝ) := by
      exact_mod_cast h0
    push_cast at h' ⊢
    linarith
  · rcases le_total hi (lo + ⌈2 * ρ⌉) with h1 | h1
    · rw [max_eq_right h1]; push_cast; linarith
    · rw [max_eq_left h1]; linarith

/-- `uv ≥ XY − c(X+Y)` when `u ≥ X − c`, `v ≥ Y − c`, `u, v ≥ 0`. -/
theorem prod_lower {X Y c u v : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h1 : X - c ≤ u) (h2 : Y - c ≤ v) : X * Y - c * (X + Y) ≤ u * v := by
  by_cases hXc : X ≤ c
  · nlinarith [mul_nonneg hu hv, mul_le_mul_of_nonneg_right hXc hY]
  by_cases hYc : Y ≤ c
  · nlinarith [mul_nonneg hu hv, mul_le_mul_of_nonneg_right hYc hX]
  push Not at hXc hYc
  have := mul_le_mul h1 h2 (by linarith) hu
  nlinarith

open Classical in
/-- The per-`e` estimate: the number of points of `Λ ∩ box` with `e ∣` both coordinates is
`A B/(e² q)` up to `(5ρ(A+B)/e + 25ρ²)/q`. -/
theorem scaled_count_estimate {q rq e : ℕ} (hq : 0 < q) (he : 0 < e) (hcop : Nat.Coprime e q)
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ : (nsq v₂ : ℝ) ≤ ρ ^ 2) {a₀ a₁ b₀ b₁ : ℤ} (hA : 0 ≤ (a₁ : ℝ) - a₀)
    (hB : 0 ≤ (b₁ : ℝ) - b₀) :
    |((((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).filter
        (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2)).card : ℝ) -
      ((a₁ : ℝ) - a₀) * ((b₁ : ℝ) - b₀) / ((e : ℝ) ^ 2 * q)| ≤
    (5 * ρ * (((a₁ : ℝ) - a₀) + ((b₁ : ℝ) - b₀)) / e + 25 * ρ ^ 2) / q := by
  rw [scale_card q rq e he hcop a₀ a₁ b₀ b₁]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨a₀', ha₀'⟩ : ∃ a₀' : ℤ, a₀' = -((-a₀) / e) := ⟨_, rfl⟩
  obtain ⟨a₁', ha₁'⟩ : ∃ a₁' : ℤ, a₁' = a₁ / e := ⟨_, rfl⟩
  obtain ⟨b₀', hb₀'⟩ : ∃ b₀' : ℤ, b₀' = -((-b₀) / e) := ⟨_, rfl⟩
  obtain ⟨b₁', hb₁'⟩ : ∃ b₁' : ℤ, b₁' = b₁ / e := ⟨_, rfl⟩
  rw [← ha₀', ← ha₁', ← hb₀', ← hb₁']
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = ((a₁ : ℝ) - a₀) / e := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = ((b₁ : ℝ) - b₀) / e := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXd]; exact div_nonneg hA he0.le
  have hY0 : 0 ≤ Y := by rw [hYd]; exact div_nonneg hB he0.le
  -- real facts about the scaled corners
  have r1 := ediv_real a₁ e he
  have r2 := ediv_real (-a₀) e he
  have r3 := ediv_real b₁ e he
  have r4 := ediv_real (-b₀) e he
  rw [← ha₁'] at r1
  rw [← hb₁'] at r3
  have ha0 : (a₀' : ℝ) = -(((-a₀) / e : ℤ) : ℝ) := by rw [ha₀']; push_cast; ring
  have hb0 : (b₀' : ℝ) = -(((-b₀) / e : ℤ) : ℝ) := by rw [hb₀']; push_cast; ring
  push_cast at r2 r4
  have hXsplit : X = (a₁ : ℝ) / e - (a₀ : ℝ) / e := by rw [hXd, sub_div]
  have hYsplit : Y = (b₁ : ℝ) / e - (b₀ : ℝ) / e := by rw [hYd, sub_div]
  have hneg1 : (-(a₀ : ℝ)) / e = -((a₀ : ℝ) / e) := neg_div _ _
  have hneg2 : (-(b₀ : ℝ)) / e = -((b₀ : ℝ) / e) := neg_div _ _
  rw [hneg1] at r2
  rw [hneg2] at r4
  have hA1 : (a₁' : ℝ) - a₀' ≤ X := by linarith [r1.1, r2.2]
  have hA2 : X - 2 < (a₁' : ℝ) - a₀' := by linarith [r1.2, r2.1]
  have hB1 : (b₁' : ℝ) - b₀' ≤ Y := by linarith [r3.1, r4.2]
  have hB2 : Y - 2 < (b₁' : ℝ) - b₀' := by linarith [r3.2, r4.1]
  -- upper bound
  obtain ⟨W₁, hW₁a, hW₁b, hW₁c⟩ := enlarge_width hρ1 hX0 a₀' a₁' hA1
  obtain ⟨W₂, hW₂a, hW₂b, hW₂c⟩ := enlarge_width hρ1 hY0 b₀' b₁' hB1
  have hup := (latBox_tile_bounds hq hb hρ0 hρ hW₁b hW₂b).2
  have hsubset : ((Finset.Icc a₀' a₁' ×ˢ Finset.Icc b₀' b₁').filter (Params.InLam q rq)) ⊆
      ((Finset.Icc a₀' W₁ ×ˢ Finset.Icc b₀' W₂).filter (Params.InLam q rq)) :=
    Finset.filter_subset_filter _ (Finset.product_subset_product
      (Finset.Icc_subset_Icc le_rfl hW₁a) (Finset.Icc_subset_Icc le_rfl hW₂a))
  have hcard_le : (((Finset.Icc a₀' a₁' ×ˢ Finset.Icc b₀' b₁').filter (Params.InLam q rq)).card :
      ℝ) ≤ (((Finset.Icc a₀' W₁ ×ˢ Finset.Icc b₀' W₂).filter (Params.InLam q rq)).card : ℝ) :=
    by exact_mod_cast Finset.card_le_card hsubset
  have hU : (((Finset.Icc a₀' a₁' ×ˢ Finset.Icc b₀' b₁').filter (Params.InLam q rq)).card : ℝ) ≤
      (X + 5 * ρ) * (Y + 5 * ρ) / q := by
    refine hcard_le.trans (hup.trans ?_)
    refine div_le_div_of_nonneg_right ?_ hq0.le
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  -- lower bound
  have hlow : (max 0 (((a₁' : ℝ) - a₀') - 2 * ρ)) * (max 0 (((b₁' : ℝ) - b₀') - 2 * ρ)) / q ≤
      (((Finset.Icc a₀' a₁' ×ˢ Finset.Icc b₀' b₁').filter (Params.InLam q rq)).card : ℝ) := by
    by_cases hh : 2 * ρ ≤ (a₁' : ℝ) - a₀' ∧ 2 * ρ ≤ (b₁' : ℝ) - b₀'
    · rw [max_eq_right (by linarith [hh.1]), max_eq_right (by linarith [hh.2])]
      exact (latBox_tile_bounds hq hb hρ0 hρ hh.1 hh.2).1
    · have : max 0 (((a₁' : ℝ) - a₀') - 2 * ρ) * max 0 (((b₁' : ℝ) - b₀') - 2 * ρ) = 0 := by
        by_cases h1 : 2 * ρ ≤ (a₁' : ℝ) - a₀'
        · have h2 : (b₁' : ℝ) - b₀' < 2 * ρ := by
            by_contra h2; exact hh ⟨h1, not_lt.1 h2⟩
          rw [max_eq_left (by linarith : ((b₁' : ℝ) - b₀') - 2 * ρ ≤ 0), mul_zero]
        · rw [max_eq_left (by linarith : ((a₁' : ℝ) - a₀') - 2 * ρ ≤ 0), zero_mul]
      rw [this, zero_div]
      exact Nat.cast_nonneg _
  have hu0 : 0 ≤ max 0 (((a₁' : ℝ) - a₀') - 2 * ρ) := le_max_left _ _
  have hv0 : 0 ≤ max 0 (((b₁' : ℝ) - b₀') - 2 * ρ) := le_max_left _ _
  have hpl := prod_lower (c := 4 * ρ) hX0 hY0 (by linarith) hu0 hv0
    (by have := le_max_right 0 (((a₁' : ℝ) - a₀') - 2 * ρ); linarith)
    (by have := le_max_right 0 (((b₁' : ℝ) - b₀') - 2 * ρ); linarith)
  have hXY : ((a₁ : ℝ) - a₀) * ((b₁ : ℝ) - b₀) / ((e : ℝ) ^ 2 * q) = X * Y / q := by
    rw [hXd, hYd]; field_simp
  have hR : (5 * ρ * (((a₁ : ℝ) - a₀) + ((b₁ : ℝ) - b₀)) / e + 25 * ρ ^ 2) / q =
      (5 * ρ * (X + Y) + 25 * ρ ^ 2) / q := by
    rw [hXd, hYd]; field_simp
  rw [hXY, hR, abs_le]
  constructor
  · have h1 : (X * Y - 4 * ρ * (X + Y)) / q ≤ _ :=
      le_trans (div_le_div_of_nonneg_right hpl hq0.le) hlow
    have h2 : X * Y / q - (5 * ρ * (X + Y) + 25 * ρ ^ 2) / q ≤ (X * Y - 4 * ρ * (X + Y)) / q := by
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hq0.le
      linarith only [mul_nonneg hρ0 (add_nonneg hX0 hY0), sq_nonneg ρ]
    linarith
  · have h2 : (X + 5 * ρ) * (Y + 5 * ρ) / q =
        X * Y / q + (5 * ρ * (X + Y) + 25 * ρ ^ 2) / q := by ring
    linarith

open Classical in
/-- Dead terms: a nonzero `N(e)` forces `e² q ≤ 2 E² S²`. -/
theorem cnt_dead {P : Params} {q rq e : ℕ} (hE : (1000 : ℝ) ≤ P.Efun q) (he : 0 < e)
    (hcop : Nat.Coprime e q) (hS : 1 ≤ P.Sskew) (hns : P.NonSkewed q rq)
    (hpos : 0 < ((P.latBox q rq).filter
      fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card) :
    (e : ℝ) ^ 2 * q ≤ 2 * (P.Efun q : ℝ) ^ 2 * (P.Sskew : ℝ) ^ 2 := by
  obtain ⟨⟨x, y⟩, hw⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter, Params.latBox_eq] at hw
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hl⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hw
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  have hc : IsCoprime (q : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  subst hk1 hk2
  have hl' := (inLam_mul_iff hc k1 k2).1 hl
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have he0' : (0 : ℤ) < e := by exact_mod_cast he
  have ha1 : (1 : ℤ) ≤ bqA0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqA0 (P.Efun q) := by linarith
    exact_mod_cast this
  have hb1 : (1 : ℤ) ≤ bqB0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqB0 (P.Efun q) := by linarith
    exact_mod_cast this
  have hk1pos : 0 < k1 := by
    by_contra hneg
    push Not at hneg
    have : (e : ℤ) * k1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he0'.le hneg
    linarith
  have hk2pos : 0 < k2 := by
    by_contra hneg
    push Not at hneg
    have : (e : ℤ) * k2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he0'.le hneg
    linarith
  have hne : ((k1, k2) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.fst h
    simp at this
    omega
  have hnk := hns (k1, k2) hne hl'
  have hS1 : (1 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by positivity
  have hq1 : (q : ℝ) ≤ ((nsq (k1, k2) : ℤ) : ℝ) * (P.Sskew : ℝ) ^ 2 :=
    (div_le_iff₀ hS2).1 hnk
  have hn : ((nsq (k1, k2) : ℤ) : ℝ) = (k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 := by simp [nsq]
  rw [hn] at hq1
  have hX1 : (e : ℝ) * k1 ≤ P.Efun q := by exact_mod_cast h2
  have hX2 : (e : ℝ) * k2 ≤ (P.Efun q : ℝ) / 4 := by
    have h' : ((e : ℤ) * k2 : ℤ) ≤ bqB1 (P.Efun q) := h4
    have h'' : (e : ℝ) * k2 ≤ bqB1 (P.Efun q) := by exact_mod_cast h'
    linarith
  have hX1' : 0 ≤ (e : ℝ) * k1 := mul_nonneg he0.le (by exact_mod_cast hk1pos.le)
  have hX2' : 0 ≤ (e : ℝ) * k2 := mul_nonneg he0.le (by exact_mod_cast hk2pos.le)
  have hsq1 : ((e : ℝ) * k1) ^ 2 ≤ (P.Efun q : ℝ) ^ 2 := pow_le_pow_left₀ hX1' hX1 2
  have hsq2 : ((e : ℝ) * k2) ^ 2 ≤ ((P.Efun q : ℝ) / 4) ^ 2 := pow_le_pow_left₀ hX2' hX2 2
  have h5 : (e : ℝ) ^ 2 * q ≤ (e : ℝ) ^ 2 * (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) *
      (P.Sskew : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hq1 (by positivity)
  have h6 := mul_le_mul_of_nonneg_right (add_le_add hsq1 hsq2) hS2.le
  have hE2 : 0 ≤ (P.Efun q : ℝ) ^ 2 * (P.Sskew : ℝ) ^ 2 := by positivity
  linarith only [h5, h6, hE2]

/-- Pure-real numerics for the primitive count. -/
theorem prim_numeric {Er s S K ρ T g Λ Λh lE : ℝ} (hΛ : 10000 ≤ Λ) (hΛ1 : Λ - 1 ≤ Λh)
    (_hΛ2 : Λh ≤ Λ + 1) (hK : K = exp (2 * Λh) / 8) (hs1 : 1 ≤ s) (hS1 : 1 ≤ S)
    (hSexp : S ≤ exp (Λh / 2 + 2)) (hEK : K * s / 4 ≤ Er) (hρ : ρ = 2 * s * S)
    (hT0 : K / 8 ≤ T) (hTg : T ≤ g) (hg : g ≤ 2 * Er * S / s)
    (hlE : 1 + lE ≤ exp (0.01 * Λ)) (hlE0 : 0 ≤ 1 + lE) (hK16 : 16 ≤ K) :
    1.875 * ρ * Er * (1 + lE) + 25 * ρ ^ 2 * T + Er ^ 2 / (16 * T) + Er ≤
      2 * 10 ^ 7 * exp (-Λ / 2) * Er ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = exp (-Λ / 2) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; exact exp_pos _
  have hKpos : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  have hEr : K / 4 ≤ Er := by linarith only [mul_nonneg hKpos.le (sub_nonneg.2 hs1), hEK]
  have hErpos : 0 < Er := by linarith
  have hsK : s * K ≤ 4 * Er := by linarith
  have hTpos : 0 < T := by linarith
  have h8K : exp (2 * Λh) = 8 * K := by rw [hK]; ring
  have e1 : u * exp (2 * Λh) = exp (-Λ / 2 + 2 * Λh) := by
    rw [hu, ← Real.exp_add]
  have hKu : 1 ≤ 72 * u * K := by
    have h1 : 1 ≤ exp (-Λ / 2 + 2 * Λh) := Real.one_le_exp (by linarith)
    have : 72 * u * K = 9 * exp (-Λ / 2 + 2 * Λh) := by rw [← e1, hK]; ring
    rw [this]; linarith
  have hexp1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hen : ∀ n : ℕ, exp (n : ℝ) ≤ 3 ^ n := fun n => by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le hexp1 n
  -- `S (1 + lE) ≤ 8 u K`
  have hS1K : S * (1 + lE) ≤ 8 * u * K := by
    have h1 : S * (1 + lE) ≤ exp (Λh / 2 + 2) * exp (0.01 * Λ) :=
      mul_le_mul hSexp hlE hlE0 (exp_pos _).le
    rw [← Real.exp_add] at h1
    have h2 : exp (Λh / 2 + 2 + 0.01 * Λ) ≤ exp (-Λ / 2 + 2 * Λh) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 8 * u * K = exp (-Λ / 2 + 2 * Λh) := by rw [← e1, h8K]; ring
    rw [h3]; exact h1.trans h2
  -- `S³ ≤ 8·2187 u K`
  have hS3K : S ^ 3 ≤ 8 * 2187 * u * K := by
    have h1 : S ^ 3 ≤ exp (Λh / 2 + 2) ^ 3 := pow_le_pow_left₀ (by linarith) hSexp 3
    have h2 : exp (Λh / 2 + 2) ^ 3 = exp (3 * (Λh / 2 + 2)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : exp (3 * (Λh / 2 + 2)) ≤ exp 7 * exp (-Λ / 2 + 2 * Λh) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h4 : exp 7 ≤ 2187 := by
      have := hen 7; norm_num at this; exact this
    have h5 : 8 * 2187 * u * K = 2187 * exp (-Λ / 2 + 2 * Λh) := by rw [← e1, h8K]; ring
    rw [h5]
    calc S ^ 3 ≤ exp 7 * exp (-Λ / 2 + 2 * Λh) := h1.trans (h2.le.trans h3)
      _ ≤ 2187 * exp (-Λ / 2 + 2 * Λh) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
  have hρK : ρ * K ≤ 8 * S * Er := by
    rw [hρ]; linarith only [mul_le_mul_of_nonneg_left hsK (by linarith : (0 : ℝ) ≤ 2 * S)]
  -- t1
  have ht1 : 1.875 * ρ * Er * (1 + lE) ≤ 120 * u * Er ^ 2 := by
    have : 1.875 * ρ * Er * (1 + lE) * K ≤ 120 * u * Er ^ 2 * K := by
      have a1 : ρ * K * (Er * (1 + lE)) ≤ 8 * S * Er * (Er * (1 + lE)) :=
        mul_le_mul_of_nonneg_right hρK (mul_nonneg hErpos.le hlE0)
      have a2 : S * (1 + lE) * Er ^ 2 ≤ 8 * u * K * Er ^ 2 :=
        mul_le_mul_of_nonneg_right hS1K (by positivity)
      linarith only [a1, a2]
    exact le_of_mul_le_mul_right this hKpos
  -- t2
  have ht2 : ρ ^ 2 * T ≤ 559872 * u * Er ^ 2 := by
    have hgs : g * s ≤ 2 * Er * S := (le_div_iff₀ hs0).1 hg
    have b1 : ρ ^ 2 * T * s ≤ 8 * s ^ 2 * S ^ 3 * Er := by
      have : T * s ≤ 2 * Er * S := le_trans (mul_le_mul_of_nonneg_right hTg hs0.le) hgs
      calc ρ ^ 2 * T * s = ρ ^ 2 * (T * s) := by ring
        _ ≤ ρ ^ 2 * (2 * Er * S) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 8 * s ^ 2 * S ^ 3 * Er := by rw [hρ]; ring
    have b2 : ρ ^ 2 * T ≤ 8 * s * S ^ 3 * Er := by
      have : ρ ^ 2 * T * s ≤ (8 * s * S ^ 3 * Er) * s := by linarith only [b1]
      exact le_of_mul_le_mul_right this hs0
    have b3 : ρ ^ 2 * T * K ≤ 32 * S ^ 3 * Er ^ 2 := by
      calc ρ ^ 2 * T * K ≤ 8 * s * S ^ 3 * Er * K :=
            mul_le_mul_of_nonneg_right b2 hKpos.le
        _ = 8 * S ^ 3 * Er * (s * K) := by ring
        _ ≤ 8 * S ^ 3 * Er * (4 * Er) := mul_le_mul_of_nonneg_left hsK (by positivity)
        _ = 32 * S ^ 3 * Er ^ 2 := by ring
    have b4 : ρ ^ 2 * T * K ≤ 559872 * u * Er ^ 2 * K := by
      calc ρ ^ 2 * T * K ≤ 32 * S ^ 3 * Er ^ 2 := b3
        _ ≤ 32 * (8 * 2187 * u * K) * Er ^ 2 := by
            have := mul_le_mul_of_nonneg_left hS3K (by norm_num : (0 : ℝ) ≤ 32)
            linarith only [mul_le_mul_of_nonneg_right this (sq_nonneg Er)]
        _ = 559872 * u * Er ^ 2 * K := by ring
    exact le_of_mul_le_mul_right b4 hKpos
  -- t3
  have ht3 : Er ^ 2 / (16 * T) ≤ 36 * u * Er ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 2 * K ≤ 16 * T := by linarith
    linarith only [mul_le_mul_of_nonneg_right hKu (sq_nonneg Er),
      mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 36 * u * Er ^ 2)]
  -- t4
  have ht4 : Er ≤ 288 * u * Er ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hEr hErpos.le
    have : Er * K ≤ 4 * Er ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hKu hErpos.le
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 72 * u)
    linarith
  linarith only [ht1, ht2, ht3, ht4, mul_nonneg hu0.le (sq_nonneg Er)]


open Classical in
/-- **L3.6(2)**, third claim, for one fixed parameter record (relative error
`10¹⁰ L_N(1/3,−1/2)`). -/
theorem latBoxPrim_rel {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hlog : (log (P.N : ℝ) + 1) ^ 1 ≤ exp (0.01 * Lambda13 P.N)) {q rq : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hns : P.NonSkewed q rq) :
    |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
      10 ^ 10 * L13 P.N (-1 / 2) := by
  have hq0' : 0 < q := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0'
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0'
  obtain ⟨-, -, hE1000⟩ := Params.E_log hP hL hBq hqQ
  obtain ⟨hS1, hSlog⟩ := Sskew_facts hP hL
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  obtain ⟨hElo, -⟩ := Params.E_two_sided hP hL hBq hqQ
  have hK16' := Params.K_ge hP hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sqrt (q : ℝ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = exp (2 * (P.Λ13h : ℝ)) / 8 := ⟨_, rfl⟩
  have hK16 : 16 ≤ K := by rw [hK]; exact hK16'
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  have hqs : (q : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt hq0.le]
  have hs0 : 0 < s := by linarith
  have hKs : 4 ≤ K * s := by nlinarith only [hK16, hs1]
  have hElo' : K * s / 2 - 1 ≤ P.Efun q := by
    have h8 : 8 * (K * s / 2 - 1) ≤ (P.Efun q : ℝ) := by rw [hK, hs]; exact hElo
    linarith
  have hEK : K * s / 4 ≤ (P.Efun q : ℝ) := by linarith
  have hErpos : (0 : ℝ) < P.Efun q := by linarith
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have hSexp : (P.Sskew : ℝ) ≤ exp ((P.Λ13h : ℝ) / 2 + 2) := by
    calc (P.Sskew : ℝ) = exp (log (P.Sskew : ℝ)) := (Real.exp_log hS0).symm
      _ ≤ _ := Real.exp_le_exp.2 hSlog
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * s * P.Sskew := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith only [hs1, hS1]
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨v₁, v₂, hb⟩ := exists_redBasis q rq hq0'
  have hv2 : (nsq v₂ : ℝ) ≤ ρ ^ 2 := by
    have := hb.nsq_v₂_le (P := P) hq0' hS1 hns
    calc (nsq v₂ : ℝ) ≤ 4 * q * (P.Sskew : ℝ) ^ 2 := this
      _ = ρ ^ 2 := by rw [hρ, mul_pow, mul_pow, ← hqs]; norm_num
  -- sizes
  have hEq : (P.Efun q : ℝ) < q := by
    have h := Params.E_le hP hL hBq hqQ
    have hL69 : (1 : ℝ) < L13 P.N 6.9 := by
      unfold L13
      have := Real.add_one_le_exp (6.9 * Lambda13 (P.N : ℝ)); linarith
    exact lt_of_le_of_lt h (div_lt_self hq0 hL69)
  have hEqn : P.Efun q < q := by exact_mod_cast hEq
  have hQN : P.Q0 ≤ P.N := Nat.findGreatest_le _
  have hqN : (q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans hQN
  have hlE : 1 + log (P.Efun q : ℝ) ≤ exp (0.01 * Lambda13 P.N) := by
    have h1 : log (P.Efun q : ℝ) ≤ log (P.N : ℝ) := Real.log_le_log hErpos (hEq.le.trans hqN)
    rw [pow_one] at hlog; linarith
  have hlE0 : 0 ≤ 1 + log (P.Efun q : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P.Efun q by linarith); linarith
  -- the cut-off `g` and `T`
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = sqrt (2 * (P.Efun q : ℝ) ^ 2 * (P.Sskew : ℝ) ^ 2 / q) :=
    ⟨_, rfl⟩
  have hS2 : 1 ≤ (P.Sskew : ℝ) ^ 2 := by nlinarith only [hS1]
  have hgK : K / 4 ≤ g := by
    rw [hgd]
    refine (Real.le_sqrt' (by linarith)).2 ?_
    rw [le_div_iff₀ hq0]
    have h0 : (K / 4) ^ 2 * q = (K * s / 4) ^ 2 := by rw [hqs]; ring
    have h2 : (K * s / 4) ^ 2 ≤ (P.Efun q : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hEK 2
    linarith only [h0, h2, sq_nonneg (P.Efun q : ℝ),
        mul_le_mul_of_nonneg_left hS2 (sq_nonneg (P.Efun q : ℝ))]
  have hg0 : 0 ≤ g := by rw [hgd]; exact Real.sqrt_nonneg _
  have hg_le : g ≤ 2 * (P.Efun q : ℝ) * (P.Sskew : ℝ) / s := by
    rw [hgd]
    refine Real.sqrt_le_iff.2 ⟨div_nonneg (by positivity) hs0.le, ?_⟩
    rw [div_pow, ← hqs]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    linarith only [mul_nonneg (sq_nonneg (P.Efun q : ℝ)) (sq_nonneg (P.Sskew : ℝ))]
  obtain ⟨T, hTd⟩ : ∃ T : ℕ, T = min (P.Efun q) ⌊g⌋₊ := ⟨_, rfl⟩
  have hgfloor : g - 1 < (⌊g⌋₊ : ℝ) := by have := Nat.lt_floor_add_one g; linarith
  have hTK : K / 8 ≤ (T : ℝ) := by
    rw [hTd, Nat.cast_min]
    refine le_min ?_ ?_
    · have : K / 4 ≤ (P.Efun q : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ K)
        linarith
      linarith
    · linarith
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hTE : T ≤ P.Efun q := by rw [hTd]; exact min_le_left _ _
  have hTg : (T : ℝ) ≤ g := by
    calc (T : ℝ) ≤ (⌊g⌋₊ : ℝ) := by rw [hTd]; exact_mod_cast min_le_right _ _
      _ ≤ g := Nat.floor_le hg0
  have hcopE : ∀ e : ℕ, 0 < e → e ≤ P.Efun q → Nat.Coprime e q := by
    intro e he heE
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 ?_)
    intro hd
    have := Nat.le_of_dvd he hd
    omega
  have hS1n : 1 ≤ P.Sskew := by exact_mod_cast hS1
  -- Möbius inversion
  have H1 : ((P.latBoxPrim q rq).card : ℝ) = ∑ e ∈ Finset.Icc 1 (P.Efun q),
      (ArithmeticFunction.moebius e : ℝ) * (((P.latBox q rq).filter fun w : ℤ × ℤ =>
        (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ) := by
    have := prim_card_moebius P q rq (latBox_coords hE1000)
    exact_mod_cast this
  have H2 : ∀ e ∈ Finset.Icc 1 (P.Efun q), T < e →
      (((P.latBox q rq).filter fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ) = 0 := by
    intro e he hTe
    obtain ⟨he1, heE⟩ := Finset.mem_Icc.1 he
    by_contra hne
    have hpos : 0 < ((P.latBox q rq).filter
        fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card :=
      Nat.pos_of_ne_zero (by exact_mod_cast hne)
    have hdead := cnt_dead hE1000 (by omega) (hcopE e (by omega) heE) hS1n hns hpos
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hle : (e : ℝ) ≤ g := by
      rw [hgd]
      refine (Real.le_sqrt' he0).2 ?_
      rw [le_div_iff₀ hq0]; exact hdead
    have h3 : e ≤ ⌊g⌋₊ := Nat.le_floor hle
    have h4 : e ≤ T := by rw [hTd]; exact le_min heE h3
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  have hEz : ((P.Efun q : ℤ) : ℝ) = P.Efun q := by simp
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = ((P.Efun q : ℤ) : ℝ) - bqA0 (P.Efun q) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAd, hEz]; linarith
  have hB0 : 0 ≤ B := by rw [hBd]; linarith
  have H3 : ∀ e ∈ Finset.Icc 1 T,
      |(((P.latBox q rq).filter fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ) -
        A * B / ((e : ℝ) ^ 2 * q)| ≤ (5 * ρ * (A + B) / e + 25 * ρ ^ 2) / q := by
    intro e he
    obtain ⟨he1, heT⟩ := Finset.mem_Icc.1 he
    have key := scaled_count_estimate (e := e) (a₀ := bqA0 (P.Efun q)) (a₁ := (P.Efun q : ℤ))
      (b₀ := bqB0 (P.Efun q)) (b₁ := bqB1 (P.Efun q)) hq0' (by omega)
      (hcopE e (by omega) (heT.trans hTE)) hb hρ1 hv2 (by rw [← hAd]; exact hA0)
      (by rw [← hBd]; exact hB0)
    rw [← hAd, ← hBd] at key
    exact key
  have Z := moebius_partial T hT1
  have hmain := prim_main_est (E := P.Efun q) (T := T) hT1 hTE
    (fun e => (((P.latBox q rq).filter fun w : ℤ × ℤ =>
      (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ))
    ((P.latBoxPrim q rq).card : ℝ) q A B ρ hq0 hρ0 hA0 hB0 H1 H2 H3 Z
  -- sizes of `A`, `B`
  have hAup : A ≤ (P.Efun q : ℝ) / 4 := by rw [hAd, hEz]; linarith
  have hAlo : (P.Efun q : ℝ) / 4 - 1 < A := by rw [hAd, hEz]; linarith
  have hBup : B ≤ (P.Efun q : ℝ) / 8 := by rw [hBd]; linarith
  have hBlo : (P.Efun q : ℝ) / 8 - 2 < B := by rw [hBd]; linarith
  have hABup : A * B ≤ (P.Efun q : ℝ) ^ 2 / 32 := by
    calc A * B ≤ ((P.Efun q : ℝ) / 4) * ((P.Efun q : ℝ) / 8) :=
          mul_le_mul hAup hBup hB0 (by linarith)
      _ = (P.Efun q : ℝ) ^ 2 / 32 := by ring
  have hABlo : (P.Efun q : ℝ) ^ 2 / 32 - P.Efun q ≤ A * B := by
    have := mul_le_mul hAlo.le hBlo.le (by linarith) hA0
    linarith only [this, hErpos]
  -- constants
  have hpi2 : 9 ≤ π ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi3 : π ^ 2 ≤ 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hc0a : (0.6 : ℝ) ≤ 6 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hc0b : 6 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hc0 : 0 ≤ 6 / π ^ 2 := by linarith
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q) := ⟨_, rfl⟩
  rw [← hYd]
  have hY' : 0.6 * (P.Efun q : ℝ) ^ 2 / (32 * q) ≤ Y := by
    rw [hYd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc0a (sq_nonneg _))
      (by positivity)
  have hY0 : 0 < Y := by
    have : 0 < 0.6 * (P.Efun q : ℝ) ^ 2 / (32 * q) := by positivity
    linarith
  -- `|prim - Y|`
  have hshift : |6 / π ^ 2 * (A * B / q) - Y| ≤ (P.Efun q : ℝ) / q := by
    have e1 : 6 / π ^ 2 * (A * B / q) - Y =
        6 / π ^ 2 * (A * B - (P.Efun q : ℝ) ^ 2 / 32) / q := by
      rw [hYd]; field_simp
    rw [e1, abs_div, abs_of_pos hq0, abs_mul, abs_of_nonneg hc0]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    have : |A * B - (P.Efun q : ℝ) ^ 2 / 32| ≤ (P.Efun q : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
    calc 6 / π ^ 2 * |A * B - (P.Efun q : ℝ) ^ 2 / 32| ≤ 1 * (P.Efun q : ℝ) :=
          mul_le_mul hc0b this (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hprim : |((P.latBoxPrim q rq).card : ℝ) - Y| ≤
      (5 * ρ * (A + B) * (1 + Real.log (P.Efun q)) + 25 * ρ ^ 2 * T + 2 * (A * B) / T) / q +
        (P.Efun q : ℝ) / q := by
    calc |((P.latBoxPrim q rq).card : ℝ) - Y|
        = |(((P.latBoxPrim q rq).card : ℝ) - 6 / π ^ 2 * (A * B / q)) +
            (6 / π ^ 2 * (A * B / q) - Y)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmain hshift)
  -- numerics
  have hnum := prim_numeric (Er := (P.Efun q : ℝ)) (s := s) (S := (P.Sskew : ℝ)) (K := K)
    (ρ := ρ) (T := (T : ℝ)) (g := g) (Λ := Lambda13 (P.N : ℝ)) (Λh := (P.Λ13h : ℝ))
    (lE := log (P.Efun q : ℝ)) hl (by linarith) (by linarith) hK hs1 hS1 hSexp hEK hρ hTK hTg
    hg_le hlE hlE0 hK16
  have hAB' : 5 * ρ * (A + B) * (1 + Real.log (P.Efun q)) ≤
      1.875 * ρ * (P.Efun q : ℝ) * (1 + Real.log (P.Efun q)) := by
    have h1 : 5 * ρ * (A + B) ≤ 5 * ρ * (3 * (P.Efun q : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right h1 hlE0
    linarith only [this]
  have hTpos : (0 : ℝ) < T := by linarith
  have hAB2 : 2 * (A * B) / T ≤ (P.Efun q : ℝ) ^ 2 / (16 * T) := by
    have : 2 * (A * B) / T ≤ 2 * ((P.Efun q : ℝ) ^ 2 / 32) / T :=
      div_le_div_of_nonneg_right (by linarith) hTpos.le
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have hsum : |((P.latBoxPrim q rq).card : ℝ) - Y| ≤
      (2 * 10 ^ 7 * exp (-Lambda13 (P.N : ℝ) / 2) * (P.Efun q : ℝ) ^ 2) / q := by
    refine hprim.trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    linarith
  have hL13 : L13 P.N (-1 / 2) = exp (-Lambda13 (P.N : ℝ) / 2) := by
    unfold L13; congr 1; ring
  rw [div_sub_one hY0.ne', abs_div, abs_of_pos hY0, div_le_iff₀ hY0, hL13]
  refine hsum.trans ?_
  have hu : 0 < exp (-Lambda13 (P.N : ℝ) / 2) := exp_pos _
  have h1 := mul_le_mul_of_nonneg_left hY'
    (by positivity : (0 : ℝ) ≤ 10 ^ 10 * exp (-Lambda13 (P.N : ℝ) / 2))
  have h2 : (2 * 10 ^ 7 * exp (-Lambda13 (P.N : ℝ) / 2) * (P.Efun q : ℝ) ^ 2) / q =
      2 * 10 ^ 7 * exp (-Lambda13 (P.N : ℝ) / 2) * ((P.Efun q : ℝ) ^ 2 / q) := by ring
  have h3 : (10 : ℝ) ^ 10 * exp (-Lambda13 (P.N : ℝ) / 2) *
      (0.6 * (P.Efun q : ℝ) ^ 2 / (32 * q)) =
      1.875e8 * exp (-Lambda13 (P.N : ℝ) / 2) * ((P.Efun q : ℝ) ^ 2 / q) := by
    field_simp; ring
  have h4 : 0 ≤ exp (-Lambda13 (P.N : ℝ) / 2) * ((P.Efun q : ℝ) ^ 2 / q) := by positivity
  rw [h2]
  linarith only [h1, h3, h4]

/-- The primitive count of L3.6(2) (Möbius inversion; the paper's proof of (2)), a step of
`lemma_3_6_2`. -/
theorem latBoxPrim_asymp : ∃ C : ℝ, EvParams fun P =>
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
        C * L13 P.N (-1 / 2) := by
  refine ⟨10 ^ 10, ?_⟩
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN, polylog_le_L13 1 1 (show (0 : ℝ) < 0.01 by norm_num)]
    with N hL hpoly P hPN hP
  subst hPN
  intro q rq hq hBq hqQ hrq hns
  rw [one_mul] at hpoly
  exact latBoxPrim_rel hP hL hpoly hq hBq hqQ hns

/-- The non-skewed special-q box counts of L3.6(2), a step of `lemma_3_6_2`
(`Sec3/Lemma362.lean`). -/
theorem card_latBox_bounds_of_nonSkewed : ∃ C : ℝ, EvParams fun P =>
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      (P.Efun q : ℝ) ^ 2 / (33 * q) ≤ (P.latBox q rq).card ∧
      ((P.latBox q rq).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) ∧
      |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
        C * L13 P.N (-1 / 2) := by
  obtain ⟨C, hC⟩ := latBoxPrim_asymp
  refine ⟨C, ?_⟩
  have hbase : EvParams fun P : Params => LargeN P.N := by
    apply EvParams.of_eventually
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact hL
  refine (hC.and hbase).mono ?_
  rintro P hP ⟨hCP, hL⟩ q rq hq hBq hqQ hrq hns
  obtain ⟨h1, h2⟩ := latBox_two_sided hP hL hq hBq hqQ hns
  exact ⟨h1, h2, hCP q rq hq hBq hqQ hrq hns⟩

open Classical in
/-- `P_bad(a, Y_forb; y₁)`: primes `p ∈ (B, y₁]` with `p ∈ Q_exc`, `p ∣ b`, `p ∣ Y_forb`, or
(`p ∤ b` and `(p, a b⁻¹ mod p)` skewed). -/
noncomputable def Params.Pbad (P : Params) (a b : ℤ) (Yforb y₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc P.B y₁).filter fun p => p.Prime ∧
    (p ∈ P.Qexc ∨ (p : ℤ) ∣ b ∨ p ∣ Yforb ∨
      (¬ (p : ℤ) ∣ b ∧ ¬ P.NonSkewed p ((a : ZMod p) * (b : ZMod p)⁻¹).val))

/-! ### Proof of L3.6(3)

Two inputs, then a numerical assembly:
* `sum_inv_Pbad_le` — `∑_{p ∈ P_bad} 1/p ≤ L_N(1/3, −0.94)` (skewed primes in a dyadic block
  `(P₁/2, P₁]` are at most `8 log₂N · P₁ S_skew^{-2}`, since each yields `(u,v) ≠ 0` of norm
  `< √y₁ ≤ max(a,b)` with `p ∣ ub − va ≠ 0`; plus `|Q_exc| ≤ L_N(1/3,1.49)` (L3.6(1)),
  `ω(b) ≤ log₂N`, `ω(Y_forb) ≤ 4 ln N (ln ln N)²`; then dyadic summation);
* `avg_wt_dvd_prime_le_sum_inv` — the proof of L3.5(4)(b) repeated with the excluded prime set
  (cases (A)
  `p = pᵢ` and (B) `p ∣ m₁'`), giving a bound by `∑_{p∈S} 1/p` times a polylogarithmic factor. -/

/-! #### Reciprocal sum over `P_bad`

`P_bad ⊆ P_exc ∪ P_skew`. The exceptional primes `P_exc` (`Q_exc`, `p ∣ b`, `p ∣ Y_forb`) are
few and `> B`, so contribute `≤ |P_exc|/B`. For a skewed prime `p` with `Nat.log 2 p = i` there is
`(u,v) ≠ 0` with `S² (u²+v²) < p < 2^{i+1}` and `p ∣ ub − va ≠ 0`; the number of such `(u,v)` is
`≤ 9·2^{i+1}/S²` and each `ub − va` has `≤ 4 ln N` prime factors, so block `i` has
`≤ 36 ln N · 2^{i+1}/S²` skewed primes and contributes `≤ 72 ln N/S²` to `∑ 1/p`. -/

open Classical in
/-- Skewed primes of `P_bad`. -/
noncomputable def Params.Pskew (P : Params) (a b : ℤ) (y₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc P.B y₁).filter fun p => p.Prime ∧ ¬ (p : ℤ) ∣ b ∧
    ¬ P.NonSkewed p ((a : ZMod p) * (b : ZMod p)⁻¹).val

open Classical in
/-- Exceptional primes of `P_bad`. -/
noncomputable def Params.Pexc (P : Params) (b : ℤ) (Yforb y₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc P.B y₁).filter fun p => p.Prime ∧ (p ∈ P.Qexc ∨ (p : ℤ) ∣ b ∨ p ∣ Yforb)

open Classical in
theorem Pbad_subset (P : Params) (a b : ℤ) (Yforb y₁ : ℕ) :
    P.Pbad a b Yforb y₁ ⊆ P.Pexc b Yforb y₁ ∪ P.Pskew a b y₁ := by
  intro p hp
  unfold Params.Pbad at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hI, hpr, h⟩ := hp
  rw [Finset.mem_union]
  rcases h with h | h | h | h
  · left; exact Finset.mem_filter.2 ⟨hI, hpr, Or.inl h⟩
  · left; exact Finset.mem_filter.2 ⟨hI, hpr, Or.inr (Or.inl h)⟩
  · left; exact Finset.mem_filter.2 ⟨hI, hpr, Or.inr (Or.inr h)⟩
  · right; exact Finset.mem_filter.2 ⟨hI, hpr, h⟩

/-- `S_skew² ≥ e^{Λ̂ − 4}`. -/
theorem Sskew_sq_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp ((P.Λ13h : ℝ) - 4) ≤ (P.Sskew : ℝ) ^ 2 := by
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  obtain ⟨hS0, hlo, hhi⟩ := Params.expWin_log hP.Sskew_win (by linarith)
  have h1 : exp ((P.Λ13h : ℝ) - 4) ≤ exp (2 * log (P.Sskew : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : exp (2 * log (P.Sskew : ℝ)) = (P.Sskew : ℝ) ^ 2 := by
    calc exp (2 * log (P.Sskew : ℝ)) = exp (log (P.Sskew : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ = (P.Sskew : ℝ) ^ 2 := by rw [Real.exp_log hS0]
  rw [← h2]; exact h1

/-- `S_skew² ≤ B`. -/
theorem Sskew_sq_le_B {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.Sskew : ℝ) ^ 2 ≤ P.B := by
  obtain ⟨hS1, hSlog⟩ := Sskew_facts hP hL
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have h1 : log ((P.Sskew : ℝ) ^ 2) ≤ log (P.B : ℝ) := by
    rw [Real.log_pow]; push_cast; linarith
  exact (Real.log_le_log_iff (by positivity) hB0).1 h1

/-- A skewed prime yields a short lattice vector `w` with `p ∣ w₁ b − a w₂ ≠ 0`. -/
theorem skew_witness {P : Params} {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : 1 ≤ a)
    (hab : Int.gcd a b = 1) {y₁ : ℕ} (hy : (y₁ : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2)
    (hpy : p ≤ y₁) (hS : 1 ≤ P.Sskew) (hb : ¬ (p : ℤ) ∣ b)
    (hns : ¬ P.NonSkewed p ((a : ZMod p) * (b : ZMod p)⁻¹).val) :
    ∃ w : ℤ × ℤ, w ≠ 0 ∧ (P.Sskew : ℝ) ^ 2 * (nsq w : ℝ) < p ∧
      (p : ℤ) ∣ w.1 * b - a * w.2 ∧ w.1 * b - a * w.2 ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hS1 : (1 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by positivity
  unfold Params.NonSkewed at hns
  push Not at hns
  obtain ⟨w, hw0, hwl, hwn⟩ := hns
  have hwn' : (P.Sskew : ℝ) ^ 2 * (nsq w : ℝ) < p := by
    rw [lt_div_iff₀ hS2] at hwn; linarith
  refine ⟨w, hw0, hwn', ?_, ?_⟩
  · have hb0 : (b : ZMod p) ≠ 0 := by
      intro h; exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h)
    dsimp only [Params.InLam, InLz] at hwl
    have h1 : ((w.1 - ((((a : ZMod p) * (b : ZMod p)⁻¹).val : ℕ) : ℤ) * w.2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hwl
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h1
    rw [ZMod.natCast_zmod_val] at h1
    have hinv : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb0
    have h2 : ((w.1 * b - a * w.2 : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul]
      linear_combination (b : ZMod p) * h1 + ((a : ZMod p) * (w.2 : ZMod p)) * hinv
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h2
  · intro hD
    have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hab
    have hD' : w.1 * b = a * w.2 := by linarith
    have hdvd : a ∣ w.1 * b := ⟨w.2, hD'⟩
    obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvd
    have ha0 : a ≠ 0 := by omega
    have hw2 : w.2 = t * b := by
      have : a * (t * b) = a * w.2 := by rw [ht] at hD'; linarith
      exact (mul_left_cancel₀ ha0 this).symm
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hw0
      ext
      · simp [ht]
      · simp [hw2]
    have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
      have := Int.one_le_abs ht0
      have h' : (1 : ℤ) ≤ t ^ 2 := by nlinarith only [sq_abs t, this]
      exact_mod_cast h'
    have hn : (nsq w : ℝ) = ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
      have e1 : (w.1 : ℝ) = a * t := by exact_mod_cast ht
      have e2 : (w.2 : ℝ) = t * b := by exact_mod_cast hw2
      have : ((nsq w : ℤ) : ℝ) = (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 := by simp [nsq]
      rw [this, e1, e2]; ring
    have hab2 : 0 ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by positivity
    have h5 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ nsq w := by
      rw [hn]; linarith only [mul_le_mul_of_nonneg_left ht2 hab2]
    have h6 : (nsq w : ℝ) ≤ (P.Sskew : ℝ) ^ 2 * nsq w := by
      have h0 : (0 : ℝ) ≤ nsq w := by rw [hn]; positivity
      have hSS : (1 : ℝ) ≤ (P.Sskew : ℝ) ^ 2 := by nlinarith only [hS1]
      exact le_mul_of_one_le_left h0 hSS
    have h7 : (p : ℝ) ≤ y₁ := by exact_mod_cast hpy
    linarith

open Classical in
/-- Skewed primes in a dyadic block. -/
theorem skew_block_card {P : Params} (hP : P.Spec) (hL : LargeN P.N) {a b : ℤ} (ha : 1 ≤ a)
    (haN : a ≤ P.N) (hb1 : 1 ≤ b) (hbN : b ≤ P.N) (hab : Int.gcd a b = 1) {y₁ : ℕ}
    (hy : (y₁ : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2) (hyN : y₁ ≤ P.N) (i : ℕ) :
    (((P.Pskew a b y₁).filter fun p => Nat.log 2 p = i).card : ℝ) ≤
      36 * log (P.N : ℝ) * 2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2 := by
  have hS1 : (1 : ℝ) ≤ P.Sskew := (Sskew_facts hP hL).1
  have hS1n : 1 ≤ P.Sskew := by exact_mod_cast hS1
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by positivity
  have hL0 : (0 : ℝ) ≤ log (P.N : ℝ) := by
    have : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hL.logN
    linarith
  have hN4 : (4 : ℝ) ≤ P.N := by exact_mod_cast hP.four_le_N
  by_cases hne : ((P.Pskew a b y₁).filter fun p => Nat.log 2 p = i).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) (by positivity)) hS2.le
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨hp0S, hp0i⟩ := Finset.mem_filter.1 hp0
  obtain ⟨hp0I, -⟩ := Finset.mem_filter.1 hp0S
  have hBp0 : P.B < p0 := (Finset.mem_Ioc.1 hp0I).1
  have hp0p : p0 ≠ 0 := by
    have := (Finset.mem_Ioc.1 hp0I).1; omega
  have hp0lt : (p0 : ℝ) < 2 ^ (i + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p0
    rw [hp0i] at this
    exact_mod_cast this
  have hSB := Sskew_sq_le_B hP hL
  have hB0p : (P.B : ℝ) < p0 := by exact_mod_cast hBp0
  have hS2le : (P.Sskew : ℝ) ^ 2 ≤ 2 ^ (i + 1) := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sqrt ((2 : ℝ) ^ (i + 1)) / P.Sskew := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hS0, one_mul]
    exact (Real.le_sqrt' hS0).2 hS2le
  have hx2 : x ^ 2 = 2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2 := by
    rw [hx, div_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ⌊x⌋ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact Int.floor_nonneg.2 (by linarith)
  have hRx : (R : ℝ) ≤ x := by rw [hR]; exact Int.floor_le x
  -- the box
  have hcardI : ((Finset.Icc (-R) R).card : ℝ) = 2 * R + 1 := by
    rw [Int.card_Icc]
    have h0 : (0 : ℤ) ≤ R + 1 - -R := by omega
    have h' : (((R + 1 - -R).toNat : ℕ) : ℤ) = R + 1 - -R := Int.toNat_of_nonneg h0
    have h'' : (((R + 1 - -R).toNat : ℕ) : ℝ) = ((R + 1 - -R : ℤ) : ℝ) := by exact_mod_cast h'
    rw [h'']; push_cast; ring
  have hbox : (((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).card : ℝ) ≤
      9 * (2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2) := by
    rw [Finset.card_product]
    push_cast
    rw [hcardI]
    have : (2 * (R : ℝ) + 1) ≤ 3 * x := by linarith
    have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
    have h0 : (0 : ℝ) ≤ 2 * (R : ℝ) + 1 := by linarith
    calc (2 * (R : ℝ) + 1) * (2 * R + 1) ≤ (3 * x) * (3 * x) :=
        mul_le_mul this this h0 (by linarith)
      _ = 9 * x ^ 2 := by ring
      _ = _ := by rw [hx2]
  -- the candidate set of witnesses
  obtain ⟨W, hWd⟩ : ∃ W : Finset (ℤ × ℤ), W = ((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).filter
      (fun w => w.1 * b - a * w.2 ≠ 0 ∧ (w.1 * b - a * w.2).natAbs ≤ P.N ^ 2) := ⟨_, rfl⟩
  have hsub : ((P.Pskew a b y₁).filter fun p => Nat.log 2 p = i) ⊆
      W.biUnion (fun w => (w.1 * b - a * w.2).natAbs.primeFactors) := by
    intro p hp
    obtain ⟨hpS, hpi⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpI, hpr, hpb, hpn⟩ := Finset.mem_filter.1 hpS
    obtain ⟨hBp, hpy⟩ := Finset.mem_Ioc.1 hpI
    obtain ⟨w, hw0, hwn, hdvd, hD0⟩ := skew_witness hpr ha hab hy hpy hS1n hpb hpn
    have hplt : (p : ℝ) < 2 ^ (i + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rw [hpi] at this
      exact_mod_cast this
    have hnsq : (nsq w : ℝ) = (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 := by simp [nsq]
    have hSn : (P.Sskew : ℝ) ^ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) < 2 ^ (i + 1) := by
      rw [← hnsq]; linarith
    have hxw : ∀ z : ℝ, (P.Sskew : ℝ) ^ 2 * z ^ 2 ≤ 2 ^ (i + 1) → |z| ≤ x := by
      intro z hz
      rw [hx, le_div_iff₀ hS0]
      calc |z| * P.Sskew = sqrt ((|z| * P.Sskew) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ sqrt ((2 : ℝ) ^ (i + 1)) := Real.sqrt_le_sqrt (by
            rw [mul_pow, sq_abs]; linarith only [hz])
    have hw1 : |(w.1 : ℝ)| ≤ x := hxw _ (by
      linarith only [hSn, mul_nonneg (sq_nonneg (P.Sskew : ℝ)) (sq_nonneg (w.2 : ℝ))])
    have hw2 : |(w.2 : ℝ)| ≤ x := hxw _ (by
      linarith only [hSn, mul_nonneg (sq_nonneg (P.Sskew : ℝ)) (sq_nonneg (w.1 : ℝ))])
    have hmem : ∀ z : ℤ, |(z : ℝ)| ≤ x → z ∈ Finset.Icc (-R) R := by
      intro z hz
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      rw [Finset.mem_Icc, hR]
      constructor
      · have : (-z : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
        omega
      · exact Int.le_floor.2 h2
    -- size of `D`
    have hpN : (p : ℝ) ≤ P.N := by exact_mod_cast hpy.trans hyN
    have hnsqN : (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 < P.N := by
      have : (1 : ℝ) * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ≤
          (P.Sskew : ℝ) ^ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hS1]) (by positivity)
      have hwn2 : (P.Sskew : ℝ) ^ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) < p := by
        rw [← hnsq]; exact hwn
      linarith
    have hsum : |(w.1 : ℝ)| + |(w.2 : ℝ)| ≤ P.N := by
      by_contra h
      push Not at h
      have h2 : (P.N : ℝ) ^ 2 < (|(w.1 : ℝ)| + |(w.2 : ℝ)|) ^ 2 :=
        pow_lt_pow_left₀ h (by linarith) (by norm_num)
      have h3 : (|(w.1 : ℝ)| + |(w.2 : ℝ)|) ^ 2 ≤ 2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) := by
        linarith only [sq_nonneg (|(w.1 : ℝ)| - |(w.2 : ℝ)|), sq_abs (w.1 : ℝ), sq_abs (w.2 : ℝ)]
      have h4 := mul_le_mul_of_nonneg_left hN4 (by positivity : (0 : ℝ) ≤ P.N)
      linarith [hnsqN, h4, h2, h3]
    have hDle : ((w.1 * b - a * w.2).natAbs : ℝ) ≤ (P.N : ℝ) ^ 2 := by
      have e0 : (((w.1 * b - a * w.2).natAbs : ℕ) : ℝ) = |((w.1 * b - a * w.2 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [e0]
      push_cast
      have hbR : (b : ℝ) ≤ P.N := by exact_mod_cast hbN
      have haR : (a : ℝ) ≤ P.N := by exact_mod_cast haN
      have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast (by omega : (0 : ℤ) ≤ b)
      have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast (by omega : (0 : ℤ) ≤ a)
      calc |(w.1 : ℝ) * b - a * w.2| = |(w.1 : ℝ) * b + -((a : ℝ) * w.2)| := by
            rw [sub_eq_add_neg]
        _ ≤ |(w.1 : ℝ) * b| + |-((a : ℝ) * w.2)| := abs_add_le _ _
        _ = |(w.1 : ℝ)| * b + a * |(w.2 : ℝ)| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg ha0]
        _ ≤ |(w.1 : ℝ)| * P.N + P.N * |(w.2 : ℝ)| :=
            add_le_add (mul_le_mul_of_nonneg_left hbR (abs_nonneg _))
              (mul_le_mul_of_nonneg_right haR (abs_nonneg _))
        _ = (P.N : ℝ) * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) := by ring
        _ ≤ (P.N : ℝ) * P.N := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (P.N : ℝ) ^ 2 := by ring
    have hDle' : (w.1 * b - a * w.2).natAbs ≤ P.N ^ 2 := by
      have h' : (((w.1 * b - a * w.2).natAbs : ℕ) : ℝ) ≤ ((P.N ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact hDle
      exact Nat.cast_le.1 h'
    rw [Finset.mem_biUnion]
    refine ⟨w, ?_, ?_⟩
    · rw [hWd, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hmem _ hw1, hmem _ hw2⟩, hD0, hDle'⟩
    · exact Nat.mem_primeFactors.2 ⟨hpr, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hD0⟩
  -- the count
  have hωW : ∀ w ∈ W, (((w.1 * b - a * w.2).natAbs.primeFactors.card : ℕ) : ℝ) ≤
      4 * log (P.N : ℝ) := by
    intro w hw
    rw [hWd, Finset.mem_filter] at hw
    obtain ⟨-, hD0, hDN⟩ := hw
    have := omega_le_two_log (n := (w.1 * b - a * w.2).natAbs) (N := P.N ^ 2)
      (Int.natAbs_pos.2 hD0) hDN
    have hlog2 : log (((P.N ^ 2 : ℕ)) : ℝ) = 2 * log (P.N : ℝ) := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hlog2] at this
    linarith
  have hWbox : (W.card : ℝ) ≤ 9 * (2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2) := by
    refine le_trans ?_ hbox
    rw [hWd]
    exact_mod_cast Finset.card_filter_le _ _
  calc (((P.Pskew a b y₁).filter fun p => Nat.log 2 p = i).card : ℝ)
      ≤ ((W.biUnion (fun w => (w.1 * b - a * w.2).natAbs.primeFactors)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, (((w.1 * b - a * w.2).natAbs.primeFactors.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ w ∈ W, 4 * log (P.N : ℝ) := Finset.sum_le_sum hωW
    _ = W.card * (4 * log (P.N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2) * (4 * log (P.N : ℝ)) :=
        mul_le_mul_of_nonneg_right hWbox (by linarith)
    _ = 36 * log (P.N : ℝ) * 2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2 := by ring

open Classical in
/-- `∑_{p skewed} 1/p ≤ 144 (ln N + 1)² / S²`. -/
theorem skew_recip_sum {P : Params} (hP : P.Spec) (hL : LargeN P.N) {a b : ℤ} (ha : 1 ≤ a)
    (haN : a ≤ P.N) (hb1 : 1 ≤ b) (hbN : b ≤ P.N) (hab : Int.gcd a b = 1) {y₁ : ℕ}
    (hy : (y₁ : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2) (hyN : y₁ ≤ P.N) :
    ∑ p ∈ P.Pskew a b y₁, (1 : ℝ) / p ≤
      144 * (log (P.N : ℝ) + 1) ^ 2 / (P.Sskew : ℝ) ^ 2 := by
  have hS1 : (1 : ℝ) ≤ P.Sskew := (Sskew_facts hP hL).1
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by positivity
  have hL1 : (1 : ℝ) ≤ log (P.N : ℝ) := by
    have : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hL.logN
    linarith
  have hN0 : P.N ≠ 0 := by have := hP.four_le_N; omega
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℕ, Lg = Nat.log 2 P.N := ⟨_, rfl⟩
  have hLgR : (Lg : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have h1 : 2 ^ Lg ≤ P.N := by rw [hLg]; exact Nat.pow_log_le_self 2 hN0
    have h2 : (2 : ℝ) ^ Lg ≤ P.N := by exact_mod_cast h1
    have h3 : (Lg : ℝ) * log 2 ≤ log (P.N : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have h4 := Real.log_two_gt_d9
    have h5 := mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg Lg : (0 : ℝ) ≤ Lg)
    linarith
  have hmaps : ∀ p ∈ P.Pskew a b y₁, Nat.log 2 p ∈ Finset.range (Lg + 1) := by
    intro p hp
    obtain ⟨hpI, -⟩ := Finset.mem_filter.1 hp
    have hpy := (Finset.mem_Ioc.1 hpI).2
    rw [Finset.mem_range, hLg]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (hpy.trans hyN))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ i ∈ Finset.range (Lg + 1),
      ∑ p ∈ (P.Pskew a b y₁).filter (fun p => Nat.log 2 p = i), (1 : ℝ) / p ≤
        72 * log (P.N : ℝ) / (P.Sskew : ℝ) ^ 2 := by
    intro i _
    have hcard := skew_block_card hP hL ha haN hb1 hbN hab hy hyN i
    have hterm : ∀ p ∈ (P.Pskew a b y₁).filter (fun p => Nat.log 2 p = i),
        (1 : ℝ) / p ≤ 1 / 2 ^ i := by
      intro p hp
      obtain ⟨hpS, hpi⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpI, -⟩ := Finset.mem_filter.1 hpS
      have hp0 : p ≠ 0 := by have := (Finset.mem_Ioc.1 hpI).1; omega
      have h1 : 2 ^ i ≤ p := by rw [← hpi]; exact Nat.pow_log_le_self 2 hp0
      have h2 : (2 : ℝ) ^ i ≤ p := by exact_mod_cast h1
      exact one_div_le_one_div_of_le (by positivity) h2
    calc ∑ p ∈ (P.Pskew a b y₁).filter (fun p => Nat.log 2 p = i), (1 : ℝ) / p
        ≤ ∑ p ∈ (P.Pskew a b y₁).filter (fun p => Nat.log 2 p = i), (1 : ℝ) / 2 ^ i :=
          Finset.sum_le_sum hterm
      _ = (((P.Pskew a b y₁).filter fun p => Nat.log 2 p = i).card : ℝ) * (1 / 2 ^ i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (36 * log (P.N : ℝ) * 2 ^ (i + 1) / (P.Sskew : ℝ) ^ 2) * (1 / 2 ^ i) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 72 * log (P.N : ℝ) / (P.Sskew : ℝ) ^ 2 := by
          field_simp; ring
  calc _ ≤ ∑ i ∈ Finset.range (Lg + 1), 72 * log (P.N : ℝ) / (P.Sskew : ℝ) ^ 2 :=
        Finset.sum_le_sum hblock
    _ = (Lg + 1 : ℝ) * (72 * log (P.N : ℝ) / (P.Sskew : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * log (P.N : ℝ) + 1) * (72 * log (P.N : ℝ) / (P.Sskew : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 144 * (log (P.N : ℝ) + 1) ^ 2 / (P.Sskew : ℝ) ^ 2 := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hS2.le
        nlinarith

open Classical in
/-- The exceptional primes: `|P_exc| ≤ |Q_exc| + ω(b) + ω(Y_forb)`. -/
theorem Pexc_card_le (P : Params) (b : ℤ) (Yforb y₁ : ℕ) (hb : b ≠ 0) (hY : Yforb ≠ 0) :
    (P.Pexc b Yforb y₁).card ≤
      P.Qexc.card + b.natAbs.primeFactors.card + Yforb.primeFactors.card := by
  have hsub : P.Pexc b Yforb y₁ ⊆ P.Qexc ∪ b.natAbs.primeFactors ∪ Yforb.primeFactors := by
    intro p hp
    obtain ⟨-, hpr, h⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_union, Finset.mem_union]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Nat.mem_primeFactors.2 ⟨hpr, Int.natCast_dvd.1 h,
        Int.natAbs_ne_zero.2 hb⟩))
    · exact Or.inr (Nat.mem_primeFactors.2 ⟨hpr, h, hY⟩)
  calc (P.Pexc b Yforb y₁).card ≤ (P.Qexc ∪ b.natAbs.primeFactors ∪ Yforb.primeFactors).card :=
        Finset.card_le_card hsub
    _ ≤ (P.Qexc ∪ b.natAbs.primeFactors).card + Yforb.primeFactors.card :=
        Finset.card_union_le _ _
    _ ≤ P.Qexc.card + b.natAbs.primeFactors.card + Yforb.primeFactors.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- `c eᵘ ≤ eʷ/2` when `2c ≤ e^{w−u}`. -/
theorem exp_helper {c u w : ℝ} (h : 2 * c ≤ exp (w - u)) : c * exp u ≤ exp w / 2 := by
  have := mul_le_mul_of_nonneg_right h (exp_pos u).le
  rw [← Real.exp_add, sub_add_cancel] at this
  linarith

open Classical in
/-- **L3.6(3), reciprocal sum**, for a fixed parameter record. -/
theorem recip_main {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hp3 : (log (P.N : ℝ) + 1) ^ 3 ≤ exp (0.01 * Lambda13 P.N))
    (hp2 : (log (P.N : ℝ) + 1) ^ 2 ≤ exp (0.01 * Lambda13 P.N))
    (hQb : (P.Qexc.card : ℝ) ≤ L13 P.N 1.49) {y₁ u₀ : ℕ} {a b : ℤ} {Yforb : ℕ}
    (hA : P.Admissible y₁ u₀) (ha1 : 1 ≤ a) (haN : a ≤ P.N) (hb1 : 1 ≤ b) (hbN : b ≤ P.N)
    (hab : Int.gcd a b = 1) (hsq : sqrt y₁ ≤ max a b) (hY1 : 1 ≤ Yforb)
    (hYN : (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J)) :
    ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤ L13 P.N (-0.94) := by
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hLg : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hL.logN
  have hQN : P.Q0 ≤ P.N := Nat.findGreatest_le _
  have hyN : y₁ ≤ P.N := hA.2.1.trans hQN
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  -- `y₁ ≤ a² + b²`
  have hmaxsq : (y₁ : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have hsq2 : sqrt (y₁ : ℝ) ≤ ((max a b : ℤ) : ℝ) := by
      first | exact hsq | (rw [Int.cast_max]; exact hsq)
    have h0 : (y₁ : ℝ) ≤ ((max a b : ℤ) : ℝ) ^ 2 :=
      calc (y₁ : ℝ) = (sqrt (y₁ : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq2 2
    rcases le_total a b with h | h
    · rw [max_eq_right h] at h0; nlinarith [sq_nonneg (a : ℝ)]
    · rw [max_eq_left h] at h0; nlinarith [sq_nonneg (b : ℝ)]
  -- union bound
  have hsub := Pbad_subset P a b Yforb y₁
  have hnn : ∀ p ∈ P.Pexc b Yforb y₁ ∪ P.Pskew a b y₁, 0 ≤ (1 : ℝ) / p :=
    fun p _ => by positivity
  have hU : ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤
      ∑ p ∈ P.Pexc b Yforb y₁, (1 : ℝ) / p + ∑ p ∈ P.Pskew a b y₁, (1 : ℝ) / p := by
    have h1 : ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤
        ∑ p ∈ P.Pexc b Yforb y₁ ∪ P.Pskew a b y₁, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
    have h2 := Finset.sum_union_inter (s₁ := P.Pexc b Yforb y₁) (s₂ := P.Pskew a b y₁)
      (f := fun p : ℕ => (1 : ℝ) / p)
    have h3 : 0 ≤ ∑ p ∈ P.Pexc b Yforb y₁ ∩ P.Pskew a b y₁, (1 : ℝ) / p :=
      Finset.sum_nonneg fun p _ => by positivity
    linarith
  -- the exceptional primes
  have hL1 : (1 : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hb0 : b ≠ 0 := by omega
  have hY0 : Yforb ≠ 0 := by omega
  have hcardE := Pexc_card_le P b Yforb y₁ hb0 hY0
  have hcardER : ((P.Pexc b Yforb y₁).card : ℝ) ≤
      P.Qexc.card + b.natAbs.primeFactors.card + Yforb.primeFactors.card := by
    exact_mod_cast hcardE
  have hωb : (b.natAbs.primeFactors.card : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have e1 : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (by omega)
    exact omega_le_two_log (by omega) (by omega)
  have hJ := Params.J_le hP hL
  have hJ0 : (0 : ℝ) ≤ P.J := Nat.cast_nonneg _
  have hlnln : log (log (P.N : ℝ)) ≤ log (P.N : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < log (P.N : ℝ)); linarith
  have hJL : (P.J : ℝ) ≤ 1.2 * log (P.N : ℝ) := by linarith
  have hJ2 : (P.J : ℝ) ^ 2 + 2 * P.J ≤ 4 * log (P.N : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hJ0 hJL 2
    linarith only [this, hJL, hL1, mul_nonneg (by linarith : (0 : ℝ) ≤ log (P.N : ℝ))
      (by linarith : (0 : ℝ) ≤ log (P.N : ℝ) - 1)]
  have hYpos : (0 : ℝ) < Yforb := by exact_mod_cast (by omega : 0 < Yforb)
  have hωY : (Yforb.primeFactors.card : ℝ) ≤ 8 * log (P.N : ℝ) ^ 3 := by
    have h1 := omega_le_two_log (n := Yforb) (N := Yforb) (by omega) le_rfl
    have h2 : log (Yforb : ℝ) ≤ ((P.J : ℝ) ^ 2 + 2 * P.J) * log (P.N : ℝ) := by
      calc log (Yforb : ℝ) ≤ log ((P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J)) :=
            Real.log_le_log hYpos hYN
        _ = (((P.J ^ 2 + 2 * P.J : ℕ)) : ℝ) * log (P.N : ℝ) := Real.log_pow _ _
        _ = _ := by push_cast; ring
    have h3 := mul_le_mul_of_nonneg_right hJ2 (by linarith : (0 : ℝ) ≤ log (P.N : ℝ))
    linarith only [h1, h2, h3]
  have hcardE2 : ((P.Pexc b Yforb y₁).card : ℝ) ≤ 11 * exp (1.49 * Lambda13 (P.N : ℝ)) := by
    have hq : (P.Qexc.card : ℝ) ≤ exp (1.49 * Lambda13 (P.N : ℝ)) := hQb
    have hp3' : (log (P.N : ℝ)) ^ 3 ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
      refine le_trans ?_ hp3
      exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hex : exp (0.01 * Lambda13 (P.N : ℝ)) ≤ exp (1.49 * Lambda13 (P.N : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have h1 : log (P.N : ℝ) ≤ log (P.N : ℝ) ^ 3 := by
      linarith only [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ log (P.N : ℝ))
        (by linarith : (0 : ℝ) ≤ log (P.N : ℝ) - 1)) (by linarith : (0 : ℝ) ≤ log (P.N : ℝ) + 1)]
    linarith
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hBexp : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ P.B := by
    calc _ ≤ exp (log (P.B : ℝ)) := Real.exp_le_exp.2 hB1
      _ = P.B := Real.exp_log hB0
  have hsumE : ∑ p ∈ P.Pexc b Yforb y₁, (1 : ℝ) / p ≤
      11 * exp (1.49 * Lambda13 (P.N : ℝ) + (20 - 18 * Lambda13 (P.N : ℝ))) := by
    have hterm : ∀ p ∈ P.Pexc b Yforb y₁, (1 : ℝ) / p ≤ exp (20 - 18 * Lambda13 (P.N : ℝ)) := by
      intro p hp
      obtain ⟨hpI, -⟩ := Finset.mem_filter.1 hp
      have hBp : (P.B : ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.1 hpI).1
      calc (1 : ℝ) / p ≤ 1 / exp (18 * Lambda13 (P.N : ℝ) - 20) :=
            one_div_le_one_div_of_le (exp_pos _) (hBexp.trans hBp.le)
        _ = exp (20 - 18 * Lambda13 (P.N : ℝ)) := by
            rw [one_div, ← Real.exp_neg]; congr 1; ring
    calc ∑ p ∈ P.Pexc b Yforb y₁, (1 : ℝ) / p
        ≤ ∑ p ∈ P.Pexc b Yforb y₁, exp (20 - 18 * Lambda13 (P.N : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((P.Pexc b Yforb y₁).card : ℝ) * exp (20 - 18 * Lambda13 (P.N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 11 * exp (1.49 * Lambda13 (P.N : ℝ)) * exp (20 - 18 * Lambda13 (P.N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardE2 (exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]
  -- the skewed primes
  have hsk := skew_recip_sum hP hL ha1 haN hb1 hbN hab hmaxsq hyN
  have hSge := Sskew_sq_ge hP hL
  have hsumS : ∑ p ∈ P.Pskew a b y₁, (1 : ℝ) / p ≤
      144 * exp (0.01 * Lambda13 (P.N : ℝ) + (5 - Lambda13 (P.N : ℝ))) := by
    refine hsk.trans ?_
    have h1 : 1 / (P.Sskew : ℝ) ^ 2 ≤ exp (5 - Lambda13 (P.N : ℝ)) := by
      calc 1 / (P.Sskew : ℝ) ^ 2 ≤ 1 / exp ((P.Λ13h : ℝ) - 4) :=
            one_div_le_one_div_of_le (exp_pos _) hSge
        _ = exp (4 - (P.Λ13h : ℝ)) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
        _ ≤ exp (5 - Lambda13 (P.N : ℝ)) := Real.exp_le_exp.2 (by linarith)
    have h2 : 144 * (log (P.N : ℝ) + 1) ^ 2 / (P.Sskew : ℝ) ^ 2 =
        144 * (log (P.N : ℝ) + 1) ^ 2 * (1 / (P.Sskew : ℝ) ^ 2) := by ring
    rw [h2, Real.exp_add]
    have h3 : 144 * (log (P.N : ℝ) + 1) ^ 2 ≤ 144 * exp (0.01 * Lambda13 (P.N : ℝ)) :=
      mul_le_mul_of_nonneg_left hp2 (by norm_num)
    calc 144 * (log (P.N : ℝ) + 1) ^ 2 * (1 / (P.Sskew : ℝ) ^ 2)
        ≤ 144 * exp (0.01 * Lambda13 (P.N : ℝ)) * exp (5 - Lambda13 (P.N : ℝ)) :=
          mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = _ := by ring
  -- conclusion
  have e1 : exp (-0.94 * Lambda13 (P.N : ℝ)) / 2 ≥
      11 * exp (1.49 * Lambda13 (P.N : ℝ) + (20 - 18 * Lambda13 (P.N : ℝ))) := by
    refine exp_helper ?_
    have e : -0.94 * Lambda13 (P.N : ℝ) -
        (1.49 * Lambda13 (P.N : ℝ) + (20 - 18 * Lambda13 (P.N : ℝ)))
        = 15.57 * Lambda13 (P.N : ℝ) - 20 := by ring
    rw [e]
    have := Real.add_one_le_exp (15.57 * Lambda13 (P.N : ℝ) - 20)
    linarith
  have e2 : exp (-0.94 * Lambda13 (P.N : ℝ)) / 2 ≥
      144 * exp (0.01 * Lambda13 (P.N : ℝ) + (5 - Lambda13 (P.N : ℝ))) := by
    refine exp_helper ?_
    have e : -0.94 * Lambda13 (P.N : ℝ) - (0.01 * Lambda13 (P.N : ℝ) + (5 - Lambda13 (P.N : ℝ)))
        = 0.05 * Lambda13 (P.N : ℝ) - 5 := by ring
    rw [e]
    have := Real.add_one_le_exp (0.05 * Lambda13 (P.N : ℝ) - 5)
    linarith
  have hL13 : L13 P.N (-0.94) = exp (-0.94 * Lambda13 (P.N : ℝ)) := rfl
  rw [hL13]
  linarith

/-- **L3.6(3), core**: the proof of L3.5(4)(b) with an excluded set `S` of primes `p ∈ (B, y₁]`
(the paper's proof of (3), Cases (A) and (B), final line): the average of `w̃` over the `t` with a
prime of `S` dividing `z₀ + m_AP t` is at most
`(3(u'+1) ln y₁)^{u'} · 80 u₀^{3/2} (2 ln y₁) · (∑_{p∈S} 1/p) · ν(z₀)`; we state it with the
(eventually larger) polylogarithmic factor `(ln N)³`. -/
theorem avg_wt_dvd_prime_le_sum_inv (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (y₁ u₀ : ℕ) (S : Finset ℕ) (z₀ R mAP u' : ℕ), P.Admissible y₁ u₀ →
      (∀ p ∈ S, p.Prime ∧ P.B < p ∧ p ≤ y₁) →
      (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) →
      |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 →
      1 ≤ mAP → 1 ≤ R → (2 * mAP * R : ℝ) ≤ z₀ / 2 →
      1 ≤ u' → u' ≤ 2 * u₀ → 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u' →
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (if ∃ p ∈ S, (p : ℤ) ∣ z₀ + mAP * t then (wt y₁ u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
        (3 * (u' + 1) * log y₁) ^ u' * (log P.N) ^ 3 * (∑ p ∈ S, (1 : ℝ) / p) *
          nu z₀ y₁ u₀ := by
  obtain ⟨y₀, hy₀⟩ := ZP_lower hC.pnt
  refine ((nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ log (max y₀ 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_Lambda13_ge (log (max y₀ 1))]
        with N hL hΛ P hPN _
      subst hPN; exact ⟨hL, hΛ⟩))).mono ?_
  rintro P hP ⟨hb, hL, hΛ⟩ y₁ u₀ S z₀ R mAP u' hA hS hg hlog hm hR hH hu1 hu2 hw
  obtain ⟨hexp, h2y, hu10, -⟩ := Params.Admissible.facts hP hL hA
  have h5 := Params.Admissible.five_u_log_le hP hL hA
  have hy0 : (0 : ℝ) < y₁ := lt_of_lt_of_le (by positivity) h2y
  have hy2 : 2 ^ 100 ≤ y₁ := by exact_mod_cast h2y
  have hy4 : 4 ≤ y₁ := le_trans (by norm_num) hy2
  have hLy : 10 ^ 4 ≤ log (y₁ : ℝ) := by
    have : Lambda13 (P.N : ℝ) ≤ log (y₁ : ℝ) := (Real.le_log_iff_exp_le hy0).2 hexp
    linarith [hL.lam]
  have hy₀y : y₀ ≤ (y₁ : ℝ) := by
    have hmx : (0 : ℝ) < max y₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc y₀ ≤ max y₀ 1 := le_max_left _ _
      _ = exp (log (max y₀ 1)) := (exp_log hmx).symm
      _ ≤ exp (Lambda13 (P.N : ℝ)) := exp_le_exp.2 hΛ
      _ ≤ y₁ := hexp
  have hZ := hy₀ y₁ hy₀y
  have hz0 : (0 : ℝ) < z₀ := by
    have h1 : (1 : ℝ) ≤ mAP := by exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have : (0 : ℝ) < 2 * mAP * R := by positivity
    linarith
  have hgy : 2 * Nat.gcd z₀ mAP < y₁ := by
    have h1 : (Nat.gcd z₀ mAP : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) := hg.trans (min_le_right _ _)
    have h2 : (2 : ℝ) ^ 70 ≤ (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      calc (2 : ℝ) ^ 70 = ((2 : ℝ) ^ 100) ^ ((7 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (2 : ℝ) 100, ← Real.rpow_mul (by norm_num),
              show ((100 : ℕ) : ℝ) * (7 / 10) = ((70 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h2y (by norm_num)
    have h3 : (y₁ : ℝ) = (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      rw [← Real.rpow_add hy0]; norm_num
    have h4 : (0 : ℝ) < (y₁ : ℝ) ^ ((3 : ℝ) / 10) := Real.rpow_pos_of_pos hy0 _
    have h5' : (2 * Nat.gcd z₀ mAP : ℝ) < y₁ := by
      have h6 : (2 : ℝ) < (y₁ : ℝ) ^ ((7 : ℝ) / 10) := lt_of_lt_of_le (by norm_num) h2
      have h7 : 2 * (y₁ : ℝ) ^ ((3 : ℝ) / 10) <
          (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
        rw [mul_comm ((y₁ : ℝ) ^ ((3 : ℝ) / 10))]
        exact mul_lt_mul_of_pos_right h6 h4
      push_cast
      linarith only [h1, h3, h7]
    exact_mod_cast h5'
  have hS' : ∀ p ∈ S, p.Prime ∧ Nat.gcd z₀ mAP < p ∧ p ≤ y₁ := by
    intro p hp
    obtain ⟨hpp, hBp, hpy⟩ := hS p hp
    refine ⟨hpp, ?_, hpy⟩
    have : (Nat.gcd z₀ mAP : ℝ) < p :=
      lt_of_le_of_lt (hg.trans (min_le_left _ _)) (by exact_mod_cast hBp)
    exact_mod_cast this
  have hcs := core_sum hy4 hgy hm hR hH hw hu2 (by omega) S hS'
  have hbnd := (hb y₁ u₀ hA z₀ hz0 hlog).1
  have hnum := core_numeric u₀ u' R (ZP y₁) (log y₁) (∑ p ∈ S, (1 : ℝ) / p) (nu z₀ y₁ u₀)
    ((4 * u₀).factorial : ℝ) (log P.N) (by omega) hu2 (by exact_mod_cast hR)
    (by linarith) hZ (by positivity) (Finset.sum_nonneg fun p _ => by positivity) hbnd
    (by linarith) (by linarith [hL.logN])
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans hnum

/-- **L3.6(3), reciprocal sum**: `∑_{p ∈ P_bad(a, Y_forb; y₁)} 1/p ≤ L_N(1/3, −0.94)`
(the paper's proof of (3), first paragraph; uses `lemma_3_6_1` for `|Q_exc|`). -/
theorem sum_inv_Pbad_le (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb : ℕ), P.Admissible y₁ u₀ →
      1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
      1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤ L13 P.N (-0.94) := by
  have h1 := lemma_3_6_1 hC.largeSieve hC.pnt
  have h2 : EvParams fun P : Params => LargeN P.N ∧
      (log (P.N : ℝ) + 1) ^ 3 ≤ exp (0.01 * Lambda13 P.N) ∧
      (log (P.N : ℝ) + 1) ^ 2 ≤ exp (0.01 * Lambda13 P.N) := by
    apply EvParams.of_eventually
    filter_upwards [eventually_LargeN, polylog_le_L13 1 3 (show (0 : ℝ) < 0.01 by norm_num),
      polylog_le_L13 1 2 (show (0 : ℝ) < 0.01 by norm_num)] with N hL h3 h2 P hPN hP
    subst hPN
    rw [one_mul] at h3 h2
    exact ⟨hL, h3, h2⟩
  refine (h1.and h2).mono ?_
  rintro P hP ⟨h361, hL, hp3, hp2⟩ hN y₁ u₀ a b Yforb hA ha1 haN hb1 hbN hab hsq hY1 hYN
  obtain ⟨-, hQb, -⟩ := h361 hN
  exact recip_main hP hL hp3 hp2 hQb hA ha1 haN hb1 hbN hab hsq hY1 hYN

open Classical in
/-- **L3.6(3)** bad-child rarity in arithmetic progressions. -/
theorem lemma_3_6_3 (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ), P.Admissible y₁ u₀ →
      1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
      1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) →
      |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 →
      1 ≤ mAP → 1 ≤ R → (2 * mAP * R : ℝ) ≤ z₀ / 2 →
      1 ≤ u' → u' ≤ 2 * u₀ → 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u' →
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (if ∃ p ∈ P.Pbad a b Yforb y₁, (p : ℤ) ∣ z₀ + mAP * t then
            (wt y₁ u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
        (3 * (u' + 1) * log y₁) ^ u' * L13 P.N (-0.93) * nu z₀ y₁ u₀ := by
  have h1 := avg_wt_dvd_prime_le_sum_inv hC
  have h2 := sum_inv_Pbad_le hC
  have h3 : EvParams fun P : Params => LargeN P.N ∧
      1 * (log (P.N : ℝ) + 1) ^ 3 ≤ exp (0.01 * Lambda13 P.N) := by
    apply EvParams.of_eventually
    filter_upwards [eventually_LargeN, polylog_le_L13 1 3 (show (0 : ℝ) < 0.01 by norm_num)]
      with N hL hpoly P hPN hP
    subst hPN
    exact ⟨hL, hpoly⟩
  refine ((h1.and h2).and h3).mono ?_
  rintro P hP ⟨⟨hcore, hrec⟩, hL, hpoly⟩ hN y₁ u₀ a b Yforb z₀ R mAP u' hA ha1 haN hb1 hbN hab hsq
    hY1 hYN hg hlog hm hR hH hu1 hu2 hw
  have hS : ∀ p ∈ P.Pbad a b Yforb y₁, p.Prime ∧ P.B < p ∧ p ≤ y₁ := by
    intro p hp
    unfold Params.Pbad at hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.1, hp.1.1, hp.1.2⟩
  have hc := hcore y₁ u₀ (P.Pbad a b Yforb y₁) z₀ R mAP u' hA hS hg hlog hm hR hH hu1 hu2 hw
  have hr := hrec hN y₁ u₀ a b Yforb hA ha1 haN hb1 hbN hab hsq hY1 hYN
  refine hc.trans ?_
  have hB1 : (1 : ℝ) ≤ P.B := by
    have : 2 ^ 100 ≤ P.B := Params.B_ge hP hL
    exact_mod_cast le_trans Nat.one_le_two_pow this
  have hy1 : (1 : ℝ) ≤ y₁ := le_trans (Real.one_le_rpow hB1 (by norm_num)) hA.1
  have hlogy : 0 ≤ log (y₁ : ℝ) := Real.log_nonneg hy1
  have hL0 : (0 : ℝ) ≤ log (P.N : ℝ) := by
    have : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hL.logN
    linarith
  have hA0 : 0 ≤ (3 * ((u' : ℝ) + 1) * log (y₁ : ℝ)) ^ u' :=
    pow_nonneg (mul_nonneg (by positivity) hlogy) _
  have hν := nu_nonneg (z₀ : ℝ) y₁ u₀
  have hS0' : 0 ≤ ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p :=
    Finset.sum_nonneg fun p _ => by positivity
  have hlog3 : (log (P.N : ℝ)) ^ 3 ≤ exp (0.01 * Lambda13 P.N) :=
    calc (log (P.N : ℝ)) ^ 3 ≤ (log (P.N : ℝ) + 1) ^ 3 :=
          pow_le_pow_left₀ hL0 (by linarith) 3
      _ = 1 * (log (P.N : ℝ) + 1) ^ 3 := (one_mul _).symm
      _ ≤ _ := hpoly
  have hX : (log (P.N : ℝ)) ^ 3 * ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤ L13 P.N (-0.93) :=
    calc (log (P.N : ℝ)) ^ 3 * ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p
        ≤ exp (0.01 * Lambda13 P.N) * L13 P.N (-0.94) := mul_le_mul hlog3 hr hS0' (exp_pos _).le
      _ = L13 P.N (-0.93) := by
          rw [show exp (0.01 * Lambda13 (P.N : ℝ)) = L13 P.N 0.01 from rfl, L13_mul]; norm_num
  calc (3 * ((u' : ℝ) + 1) * log (y₁ : ℝ)) ^ u' * (log (P.N : ℝ)) ^ 3 *
        (∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p) * nu z₀ y₁ u₀
      = (3 * ((u' : ℝ) + 1) * log (y₁ : ℝ)) ^ u' *
        ((log (P.N : ℝ)) ^ 3 * ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p) * nu z₀ y₁ u₀ := by ring
    _ ≤ (3 * ((u' : ℝ) + 1) * log (y₁ : ℝ)) ^ u' * L13 P.N (-0.93) * nu z₀ y₁ u₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hA0) hν

/-! ### Lemma 3.6(4) -/

/-- Data of Lemma 3.6(4): the special prime `q`, the residue `r_q`, the ancestors `a*_t` and
the ancestor values `y*_t` (`t < r`). -/
structure AncestorData where
  q : ℕ
  rq : ℕ
  r : ℕ
  astar : Fin r → ℤ × ℤ
  ystar : Fin r → ℕ

namespace AncestorData

variable (D : AncestorData)

/-- `R_anc = ∏_{t₁ < t₂} |b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}|`. -/
def Ranc : ℕ :=
  ∏ t₁ : Fin D.r, ∏ t₂ : Fin D.r,
    if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2).natAbs
    else 1

/-- `Δ_t(a) = |b*_t a − a*_t b|`. -/
def Δ (t : Fin D.r) (w : ℤ × ℤ) : ℕ := ((D.astar t).2 * w.1 - (D.astar t).1 * w.2).natAbs

/-- The prime-to-`q` part `Δ'_t(a) = Δ_t(a) / q^{v_q(Δ_t(a))}`. -/
def Δ' (t : Fin D.r) (w : ℤ × ℤ) : ℕ := D.Δ t w / D.q ^ ((D.Δ t w).factorization D.q)

end AncestorData

namespace Params

variable (P : Params)

open Classical in
/-- `A_alg`: primitive `a ∈ Λ_{q,r_q} ∩ B_q` with `gcd(a g₁ − b g₀, N) = 1` and (i), (ii),
(iii′). -/
noncomputable def Aalg (g₀ g₁ : ℕ) (D : AncestorData) : Finset (ℤ × ℤ) :=
  (P.latBoxPrim D.q D.rq).filter fun w =>
    Int.gcd (w.1 * g₁ - w.2 * g₀) P.N = 1 ∧ ∀ t : Fin D.r,
      -- (i)
      (D.astar t).1 * P.Efun D.q ≤ P.Mwed * D.Δ t w ∧
      -- (ii)
      Nat.gcd (D.Δ' t w) (D.ystar t) ≤ P.Egcd ∧
      (∏ p ∈ (Nat.gcd (D.Δ' t w) D.Ranc).primeFactors, p) ≤ P.Egcd ∧
      -- (iii′)
      (∏ p ∈ (D.Δ' t w).primeFactors.filter
          (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
        p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) ≤ P.K0

open Classical in
/-- `A⁰_clean`: no prime power `p^e > H₀` dividing an element of `S_bad` divides any `Δ'_t(a)`. -/
noncomputable def A0clean (g₀ g₁ : ℕ) (D : AncestorData) : Finset (ℤ × ℤ) :=
  (P.Aalg g₀ g₁ D).filter fun w => ∀ t : Fin D.r, ∀ f ∈ P.Sbad, ∀ p e : ℕ, p.Prime →
    P.H0 < p ^ e → p ^ e ∣ f → ¬ p ^ e ∣ D.Δ' t w

/-- `m_AP(a₁, a₂) = 3q (∏_t Δ_t(a₁)) |b₂ a₁ − a₂ b₁| / q`. -/
def mAP (D : AncestorData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  3 * D.q * (∏ t, D.Δ t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q)

/-- `(a₁, a₂)` is AP-admissible. -/
def APAdmissible (D : AncestorData) (w₁ w₂ : ℤ × ℤ) : Prop :=
  w₁ ≠ w₂ ∧ (P.Efun D.q : ℝ) ^ 2 / Mpair P.N ≤ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs ∧
    ∀ f ∈ P.Sbad, ¬ f ∣ mAP D w₁ w₂

end Params

open Classical in
/-- The conclusion of Lemma 3.6(4) for a candidate set `Aclean` (Lemma 4.4 is stated for every
such set). -/
def Params.CleanSet (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (Aclean : Finset (ℤ × ℤ)) :
    Prop :=
  Aclean ⊆ P.A0clean g₀ g₁ D ∧
    (1 - exp (-34 * P.llN ^ 2)) * (P.latBoxPrim D.q D.rq).card ≤ Aclean.card ∧
    ((P.Aalg g₀ g₁ D \ Aclean).card : ℝ) ≤ 5 * L13 P.N 1.50 ∧
    (∀ w₁ ∈ Aclean, ∃ w₂ ∈ Aclean, P.APAdmissible D w₁ w₂) ∧
    ∀ w₂ ∈ Aclean,
      -- (a)
      (((Aclean.erase w₂).filter fun w₁ => ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂).card : ℝ) ≤
        L13 P.N 1.50 ∧
      -- (b)
      (((Aclean.erase w₂).filter fun w₁ =>
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card :
          ℝ) ≤ L13 P.N (-0.14) * Aclean.card

/-- Hypotheses of Lemma 3.6(4) on the special prime and the ancestors. -/
def Params.AncestorHyp (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) : Prop :=
  BaseHyp P g₀ g₁ ∧ D.q.Prime ∧ P.B < D.q ∧ D.q ≤ P.Q0 ∧ D.q ∉ P.Qexc ∧ D.rq < D.q ∧
    P.NonSkewed D.q D.rq ∧ D.r ≤ (P.J + 1) / 2 ∧ Function.Injective D.astar ∧
    (∀ t, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ P.N ∧ 1 ≤ (D.astar t).2 ∧
      (D.astar t).2 ≤ P.N ∧ Int.gcd (D.astar t).1 (D.astar t).2 = 1 ∧
      4 * (P.Efun D.q : ℤ) < (D.astar t).1) ∧
    (∀ t, 1 ≤ D.ystar t ∧ D.ystar t ≤ P.N ^ 2)

end IntegerFactorization
