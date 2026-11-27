import IntegerFactorization.Sec3.APAsymptotic
import IntegerFactorization.Lattice2
import IntegerFactorization.Prop22Box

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

/-! ### Proof of L3.6(2)

Following the paper: a Lagrange–Gauss reduced basis `(v₁, v₂)` of `Λ_{q,r_q}` (`exists_redBasis`);
non-skewness bounds `‖v₂‖² ≤ 4 q S_skew²` (`RedBasis.nsq_v₂_le`), i.e. the fundamental tile has
diameter `≤ ρ := 2 √q S_skew ≤ E_q L_N(1/3,−1.49)` (`rho_le_E`); the tiling argument
(`latBox_tile_bounds`, from the tiling lemma of `Prop22Box.lean`) gives `|Λ ∩ box| = area/q + O(ρ·perimeter/q + ρ²/q)`;
`latBox_two_sided` is the first two claims; the primitive count is Möbius inversion
(`latBoxPrim_asymp`). -/

/-- A Lagrange–Gauss reduced basis `(v₁, v₂)` of `Λ_{q,r_q}`: `|det| = q`. -/
structure RedBasis (q rq : ℕ) (v₁ v₂ : ℤ × ℤ) : Prop where
  red : LGReduced v₁ v₂
  span : ∀ w, Params.InLam q rq w ↔ InSpan v₁ v₂ w
  det : det2 v₁ v₂ ^ 2 = (q : ℤ) ^ 2

/-- `Λ_{q,r_q}` has a Lagrange–Gauss reduced basis (Prop. 2.3(1) applied to `(q,0), (r_q,1)`). -/
theorem exists_redBasis (q rq : ℕ) (hq : 0 < q) : ∃ v₁ v₂, RedBasis q rq v₁ v₂ := by
  have hdq : det2 ((q : ℤ), 0) ((rq : ℤ), 1) = q := by simp [det2]
  have hdet : det2 ((q : ℤ), 0) ((rq : ℤ), 1) ≠ 0 := by
    rw [hdq]; exact_mod_cast hq.ne'
  have hlam : ∀ w : ℤ × ℤ, Params.InLam q rq w ↔ InSpan ((q : ℤ), 0) ((rq : ℤ), 1) w := by
    rintro ⟨w1, w2⟩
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
  obtain ⟨hred, hspan, hd⟩ := lagrangeGauss_spec ((q : ℤ), 0) ((rq : ℤ), 1) hdet
  exact ⟨_, _, ⟨hred, fun w => (hlam w).trans (hspan w).symm, by rw [hd, hdq]⟩⟩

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
  have hdet := hb.red.det_sq_bounds.1
  rw [hb.det] at hdet
  have hdet' : (3 : ℝ) * ((nsq v₁ : ℝ) * nsq v₂) ≤ 4 * (q : ℝ) ^ 2 := by exact_mod_cast hdet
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
/-- **Tiling argument** (`paper.txt` proof of (2)), from the `n`-dimensional version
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
    · exact (inLambda2_iff q rq v₁.1 v₁.2).2 ((hb.span v₁).2 (by unfold InSpan; exact ⟨1, 0, by simp⟩))
    · exact (inLambda2_iff q rq v₂.1 v₂.2).2 ((hb.span v₂).2 (by unfold InSpan; exact ⟨0, 1, by simp⟩))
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
  have hW : ∀ i : Fin 2, 2 * ρ ≤ (((![a₁, b₁] : Fin 2 → ℤ) i : ℤ) : ℝ) - ((![a₀, b₀] : Fin 2 → ℤ) i : ℤ) := by
    intro i; fin_cases i
    · simpa using hwa
    · simpa using hwb
  obtain ⟨hlo, hup⟩ := box_count_bounds (n := 2) (q : ℤ) (-(rq : ℤ)) 0 (by exact_mod_cast hq) (by norm_num)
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
        rw [← hc2]; exact hd)
      exact this
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
      obtain ⟨⟨h0, h1⟩, hd⟩ := hw
      simp only [boxCoset, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc, Fin.forall_fin_two]
      refine ⟨⟨by simpa using h0, by simpa using h1⟩, ?_⟩
      exact (inLambda2_iff q rq w.1 w.2).2 hd
    · intro c hc; funext s; fin_cases s <;> rfl
    · intro w hw; rfl
  rw [hcard] at hlo hup
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hlo hup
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
    nlinarith [sq_nonneg (P.Efun q : ℝ)]
  · rw [le_div_iff₀ (by linarith)]
    have := (le_div_iff₀ hq0).1 kup
    nlinarith [sq_nonneg (P.Efun q : ℝ)]

/-- **L3.6(2)**, third claim (primitive count, Möbius inversion; `paper.txt` proof of (2)):
`#{primitive points of Λ ∩ B_q} = Σ_{e ≤ E_q} μ(e) |Λ ∩ e⁻¹B_q|` (`gcd(e, q) = 1` since `E_q < q`),
each term by `box_count_bounds` with error `O(ρ E_q / (e q) + ρ² / q)`, and
`Σ_{e ≤ E} μ(e)/e² = 6/π² + O(1/E)`; the total relative error is
`O(L_N(1/3, −1.49) · ln N + 1/E_q) ≤ C · L_N(1/3, −1/2)`.

Plan found while attempting this (simpler than the paper's `E₁` split): for `e` prime to `q` (all
`e ≤ E_q < q`), a point of `Λ ∩ e⁻¹B_q` is a nonzero lattice vector of norm² `< 2E_q²/e²`, so
non-skewness forces `e² q < 2 E_q² S²`; hence `N(e) = 0` for `e > g* = √2 E_q S/√q ≈ L_N(1/3, 2.5)`.
For `e ≤ g*` use `latBox_tile_bounds` (enlarging the box to width `2ρ` when `E/(4e) < 2ρ`, which
costs `O(ρ²/q) = O(S²)` per `e`), so `∑_{e ≤ g*} error ≤ O(S² g*) ≈ (E²/q) L_N(1/3, −1/2)`, and
`∑_{e ≤ g*} μ(e)/e² = 6/π² + O(1/g*)`. The Möbius identity is `BoxCount.moeb_sum`. -/
theorem latBoxPrim_asymp : ∃ C : ℝ, EvParams fun P =>
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
        C * L13 P.N (-1 / 2) := by
  sorry

/-- **L3.6(2)** non-skewed special-q box counts. -/
theorem lemma_3_6_2 : ∃ C : ℝ, EvParams fun P =>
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
* `lemma_3_6_3_recip` — `∑_{p ∈ P_bad} 1/p ≤ L_N(1/3, −0.94)` (skewed primes in a dyadic block
  `(P₁/2, P₁]` are at most `8 log₂N · P₁ S_skew^{-2}`, since each yields `(u,v) ≠ 0` of norm
  `< √y₁ ≤ max(a,b)` with `p ∣ ub − va ≠ 0`; plus `|Q_exc| ≤ L_N(1/3,1.49)` (L3.6(1)),
  `ω(b) ≤ log₂N`, `ω(Y_forb) ≤ 4 ln N (ln ln N)²`; then dyadic summation);
* `lemma_3_6_3_core` — the proof of L3.5(4)(b) repeated with the excluded prime set (cases (A)
  `p = pᵢ` and (B) `p ∣ m₁'`), giving a bound by `∑_{p∈S} 1/p` times a polylogarithmic factor. -/

/-- **L3.6(3), core**: the proof of L3.5(4)(b) with an excluded set `S` of primes `p ∈ (B, y₁]`
(`paper.txt` proof of (3), Cases (A) and (B), final line): the average of `w̃` over the `t` with a
prime of `S` dividing `z₀ + m_AP t` is at most
`(3(u'+1) ln y₁)^{u'} · 80 u₀ (2 ln y₁)^{3/2} · (∑_{p∈S} 1/p) · ν(z₀)`; we state it with the
(eventually larger) polylogarithmic factor `(ln N)³`. -/
theorem lemma_3_6_3_core (hC : ClassicalInputs) : EvParams fun P =>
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
  sorry

/-- **L3.6(3), reciprocal sum**: `∑_{p ∈ P_bad(a, Y_forb; y₁)} 1/p ≤ L_N(1/3, −0.94)`
(`paper.txt` proof of (3), first paragraph; uses `lemma_3_6_1` for `|Q_exc|`). -/
theorem lemma_3_6_3_recip (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb : ℕ), P.Admissible y₁ u₀ →
      1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
      1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤ L13 P.N (-0.94) := by
  sorry

/-- `ν ≥ 0`. -/
theorem nu_nonneg (X₀ : ℝ) (y₁ u₀ : ℕ) : 0 ≤ nu X₀ y₁ u₀ := by
  unfold nu
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · positivity
  · exact le_rfl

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
  have h1 := lemma_3_6_3_core hC
  have h2 := lemma_3_6_3_recip hC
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
  have hΣ0 : 0 ≤ ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p :=
    Finset.sum_nonneg fun p _ => by positivity
  have hlog3 : (log (P.N : ℝ)) ^ 3 ≤ exp (0.01 * Lambda13 P.N) :=
    calc (log (P.N : ℝ)) ^ 3 ≤ (log (P.N : ℝ) + 1) ^ 3 :=
          pow_le_pow_left₀ hL0 (by linarith) 3
      _ = 1 * (log (P.N : ℝ) + 1) ^ 3 := (one_mul _).symm
      _ ≤ _ := hpoly
  have hX : (log (P.N : ℝ)) ^ 3 * ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p ≤ L13 P.N (-0.93) :=
    calc (log (P.N : ℝ)) ^ 3 * ∑ p ∈ P.Pbad a b Yforb y₁, (1 : ℝ) / p
        ≤ exp (0.01 * Lambda13 P.N) * L13 P.N (-0.94) := mul_le_mul hlog3 hr hΣ0 (exp_pos _).le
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
