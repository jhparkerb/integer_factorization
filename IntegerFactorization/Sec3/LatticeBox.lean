import IntegerFactorization.Sec3.APAsymptotic
import IntegerFactorization.Lattice2

/-!
# Lemma 3.6 — lattice-box sampling, skewness excision, bad-conductor geometry
(`paper.txt:1937–2277`) — items L3.6(1)–(4)

The algorithmic half of L3.6(2) (non-skewness test, exact rejection sampler) is
`lemma_3_6_2_alg` in `Sec3/Algorithms.lean`. The statement and proof of L3.6(4) (`lemma_3_6_4`)
are in `Sec3/Lemma364.lean`; the objects it is stated with are here.
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

open Classical in
/-- `S_bad = ⋃ F_bad(y_{k,ℓ}, u₀)` over `2 ≤ k ≤ J`, `0 ≤ ℓ ≤ L_grid`, admissible `(y_{k,ℓ}, u₀)`. -/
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
  obtain ⟨-, -, -, hQr, -⟩ := Params.core_2_8_1 hP hU40 hL.pow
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
  have hsq : sqrt (P.N : ℝ) ≤ P.N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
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
      _ ≤ ((y ^ u : ℕ) : ℝ) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      _ ≤ sqrt P.N / 2 := hxle
      _ ≤ P.N := by linarith
  exact_mod_cast hQ

/-- Every element of `S_bad` lies in `[1, N]`. -/
theorem Sbad_mem_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {f : ℕ}
    (hf : f ∈ P.Sbad) : 0 < f ∧ f ≤ P.N := by
  unfold Params.Sbad at hf
  simp only [Finset.mem_biUnion, Finset.mem_filter] at hf
  obtain ⟨k, -, ℓ, -, u, ⟨-, hA⟩, hfF⟩ := hf
  unfold Fbad at hfF
  rw [Finset.mem_filter, Finset.mem_Ioc] at hfF
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) hfF.1.1, hfF.1.2.trans (QAP_le_N hP hL hA)⟩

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
      nlinarith [mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ 4 * log (P.N : ℝ) + 6 by linarith),
        pow_pos hL0 2, pow_pos hL0 3]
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
          nlinarith [mul_le_mul_of_nonneg_left hS1 hL0.le]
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
  have hF := lemma_3_5_2_fbad hLS hPNT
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

/-- **L3.6(2)** non-skewed special-q box counts. -/
theorem lemma_3_6_2 : ∃ C : ℝ, EvParams fun P =>
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      (P.Efun q : ℝ) ^ 2 / (33 * q) ≤ (P.latBox q rq).card ∧
      ((P.latBox q rq).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) ∧
      |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
        C * L13 P.N (-1 / 2) := by
  sorry

open Classical in
/-- `P_bad(a, Y_forb; y₁)`: primes `p ∈ (B, y₁]` with `p ∈ Q_exc`, `p ∣ b`, `p ∣ Y_forb`, or
(`p ∤ b` and `(p, a b⁻¹ mod p)` skewed). -/
noncomputable def Params.Pbad (P : Params) (a b : ℤ) (Yforb y₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc P.B y₁).filter fun p => p.Prime ∧
    (p ∈ P.Qexc ∨ (p : ℤ) ∣ b ∨ p ∣ Yforb ∨
      (¬ (p : ℤ) ∣ b ∧ ¬ P.NonSkewed p ((a : ZMod p) * (b : ZMod p)⁻¹).val))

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
  sorry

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
/-- `A_alg`: primitive `a ∈ Λ_{q,r_q} ∩ B_q` with `gcd(a g₁ − b g₀, N) = 1` and (i), (ii), (iii′). -/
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
