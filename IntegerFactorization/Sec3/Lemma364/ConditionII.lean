module

public import IntegerFactorization.Sec3.Lemma364.SubLemmas

@[expose] public section

/-!
# Lemma 3.6(4), part 4: condition (ii) counting lemmas.
-/

namespace IntegerFactorization

open Real

/-! ### Condition (ii): counting lemmas (PDF p. 27) -/

/-- `∏_{p ∈ s} p^r = (∏_{p ∈ s} p)^r` for real exponents. -/
theorem prod_cast_rpow (s : Finset ℕ) (r : ℝ) :
    ∏ p ∈ s, (p : ℝ) ^ r = (((∏ p ∈ s, p : ℕ)) : ℝ) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- `∑_{p ∈ PY} 1/p ≤ ln W + 2` for a set of at most `W` primes. -/
theorem sum_inv_prime_le (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) {W : ℕ} (hW1 : 1 ≤ W)
    (hPYW : PY.card ≤ W) : ∑ p ∈ PY, (1 : ℝ) / p ≤ Real.log W + 2 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not PY (fun p => p ≤ W) (fun p => (1 : ℝ) / p)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have h1 : ∑ p ∈ PY.filter (fun p => p ≤ W), (1 : ℝ) / p ≤
      ∑ p ∈ Finset.Icc 1 W, (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_Icc.2 ⟨(hPYp p hp1).one_lt.le, hp2⟩
    · intro p _ _; positivity
  have h2 : ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / p ≤ 1 := by
    have h2a : ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / p ≤
        ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / W := by
      apply Finset.sum_le_sum
      intro p hp
      have hpW : W < p := not_le.1 (Finset.mem_filter.1 hp).2
      have : (W : ℝ) ≤ p := by exact_mod_cast hpW.le
      exact one_div_le_one_div_of_le hW0 this
    rw [Finset.sum_const, nsmul_eq_mul] at h2a
    have h2b : ((PY.filter (fun p => ¬ p ≤ W)).card : ℝ) ≤ W := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hPYW
    have h2c : ((PY.filter (fun p => ¬ p ≤ W)).card : ℝ) * (1 / W) ≤ W * (1 / W) :=
      mul_le_mul_of_nonneg_right h2b (by positivity)
    have h2d : (W : ℝ) * (1 / W) = 1 := by field_simp
    linarith
  have h3 : ∑ p ∈ Finset.Icc 1 W, (1 : ℝ) / p ≤ 1 + Real.log W := by
    have := harmonic_le_one_add_log W
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  linarith

/-- Rankin's trick: for `QQ ⊆ 𝒫(PY)` with `∏Q > Kth` for `Q ∈ QQ`,
`∑_Q 1/∏Q ≤ Kth^{-θ} ∏_{p ∈ PY}(1 + p^{θ−1}) ≤ Kth^{-θ} e^{e(ln W + 2)}`, `θ = 1/ln K₀`. -/
theorem rankin_sum (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) {K0 W Kth : ℕ}
    (hPYK : ∀ p ∈ PY, p ≤ K0) (hK0 : 3 ≤ K0) (hW1 : 1 ≤ W) (hPYW : PY.card ≤ W)
    (hKth : 1 ≤ Kth) (QQ : Finset (Finset ℕ)) (hQQ : QQ ⊆ PY.powerset)
    (hbig : ∀ Q ∈ QQ, Kth < ∏ p ∈ Q, p) :
    ∑ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      (Kth : ℝ) ^ (-(1 / Real.log K0)) * Real.exp (Real.exp 1 * (Real.log W + 2)) := by
  classical
  have hK03 : (3 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hlog1 : 1 < Real.log K0 := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hK03)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / Real.log K0 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact one_div_pos.2 (by linarith)
  have hKth0 : (0 : ℝ) < Kth := by exact_mod_cast hKth
  rw [← hθ]
  -- termwise bound
  have hterm : ∀ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) := by
    intro Q hQ
    have hs : (Kth : ℝ) < ((∏ p ∈ Q, p : ℕ) : ℝ) := by exact_mod_cast hbig Q hQ
    have hs0 : (0 : ℝ) < ((∏ p ∈ Q, p : ℕ) : ℝ) := lt_trans hKth0 hs
    rw [prod_cast_rpow, Real.rpow_sub_one hs0.ne', Real.rpow_neg hKth0.le]
    have h1 : (Kth : ℝ) ^ θ ≤ ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow hKth0.le hs.le hθ0.le
    have h2 : (0 : ℝ) < (Kth : ℝ) ^ θ := Real.rpow_pos_of_pos hKth0 _
    have h3 : 1 ≤ ((Kth : ℝ) ^ θ)⁻¹ * ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ := by
      rw [inv_mul_eq_div, le_div_iff₀ h2]; linarith
    calc (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ)
        ≤ (((Kth : ℝ) ^ θ)⁻¹ * ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ) / ((∏ p ∈ Q, p : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h3 hs0.le
      _ = ((Kth : ℝ) ^ θ)⁻¹ * (((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ / ((∏ p ∈ Q, p : ℕ) : ℝ)) :=
          mul_div_assoc _ _ _
  have hnn : ∀ Q ∈ PY.powerset, 0 ≤ (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) :=
    fun Q _ => by positivity
  have hA : ∑ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      ∑ Q ∈ PY.powerset, (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQQ (fun Q hQ _ => hnn Q hQ))
  rw [← Finset.mul_sum, ← Finset.prod_one_add] at hA
  have hf : ∀ p ∈ PY, (p : ℝ) ^ (θ - 1) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPYp p hp).pos
    rw [Real.rpow_sub_one hp0.ne']
    have h1 : (p : ℝ) ^ θ ≤ (K0 : ℝ) ^ θ :=
      Real.rpow_le_rpow hp0.le (by exact_mod_cast hPYK p hp) hθ0.le
    have h2 : (K0 : ℝ) ^ θ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith), hθ, mul_one_div_cancel (by linarith)]
    rw [h2] at h1
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h1 hp0.le
  have hprod : ∏ p ∈ PY, (1 + (p : ℝ) ^ (θ - 1)) ≤
      Real.exp (Real.exp 1 * (Real.log W + 2)) := by
    calc ∏ p ∈ PY, (1 + (p : ℝ) ^ (θ - 1)) ≤ ∏ p ∈ PY, Real.exp ((p : ℝ) ^ (θ - 1)) := by
          apply Finset.prod_le_prod₀ (fun p _ => by positivity)
          intro p _
          have := Real.add_one_le_exp ((p : ℝ) ^ (θ - 1))
          linarith
      _ = Real.exp (∑ p ∈ PY, (p : ℝ) ^ (θ - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.exp 1 * (Real.log W + 2)) := by
          apply Real.exp_le_exp.2
          calc ∑ p ∈ PY, (p : ℝ) ^ (θ - 1) ≤ ∑ p ∈ PY, Real.exp 1 * (1 / (p : ℝ)) :=
                Finset.sum_le_sum hf
            _ = Real.exp 1 * ∑ p ∈ PY, (1 : ℝ) / p := by rw [Finset.mul_sum]
            _ ≤ Real.exp 1 * (Real.log W + 2) :=
                mul_le_mul_of_nonneg_left (sum_inv_prime_le PY hPYp hW1 hPYW)
                  (Real.exp_pos 1).le
  have hK0nn : (0 : ℝ) ≤ (Kth : ℝ) ^ (-θ) := by positivity
  exact hA.trans (mul_le_mul_of_nonneg_left hprod hK0nn)

open Classical in
/-- The number of points of `A` with `s ∣ δ` (3.2). -/
theorem count_dvd_delta {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (s : ℕ) (hs : 0 < s) :
    (((A.filter fun w => s ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * s : ℕ) : ℝ) := by
  by_cases hqs : q ∣ s
  · have h0 : (A.filter fun w => s ∣ δ w) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro w hw hsw
      exact H3 w hw (hqs.trans hsw)
    rw [h0, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * s : ℕ) : ℝ) := by positivity
    linarith
  · have hcop : Nat.Coprime s q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqs).symm
    refine Params.box_count_dvd _
      ((Finset.filter_subset (fun w => s ∣ δ w) A).trans hA) (q * s) (Nat.mul_pos hq.pos hs) ?_
    intro w hw w' hw'
    obtain ⟨hwA, hsw⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', hsw'⟩ := Finset.mem_filter.1 hw'
    have hqd := Params.q_dvd_cross (hA hwA) (hA hwA')
    have hcopZ : IsCoprime (q : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
    push_cast
    exact hcopZ.mul_dvd hqd (H1 s hcop w hwA w' hwA' hsw hsw')

open Classical in
/-- (E1): a prime `p > K₀` dividing `Y` and `Δ'_t(a)`; `≤ ω(Y)(1 + 5E²/(24 q K₀))` points. -/
theorem condII_E1 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (Y K0 W : ℕ) (hY : Y ≠ 0) (hK0 : 0 < K0)
    (hW : Y.primeFactors.card ≤ W) :
    (((A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w).card : ℕ) : ℝ) ≤
      W * (1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ)) := by
  have hqpos : 0 < q := hq.pos
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Y.primeFactors.filter (fun p => K0 < p) := ⟨_, rfl⟩
  have hsub : (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w) ⊆
      T.biUnion (fun p => A.filter fun w => p ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, p, hp, hpY, hKp, hpd⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_biUnion.2 ⟨p, ?_, Finset.mem_filter.2 ⟨hwA, hpd⟩⟩
    rw [hT]
    exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpY, hY⟩, hKp⟩
  have hterm : ∀ p ∈ T, (((A.filter fun w => p ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ) := by
    intro p hp
    rw [hT] at hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp1).pos
    refine (count_dvd_delta hq A hA δ H1 H3 p hp0).trans ?_
    have hle : ((q * K0 : ℕ) : ℝ) ≤ ((q * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left q hp2.le
    have hpos : (0 : ℝ) < ((q * K0 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqpos hK0
    have h5 : (0 : ℝ) ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 := by positivity
    have := div_le_div_of_nonneg_left h5 hpos hle
    linarith
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w).card : ℕ) : ℝ) ≤
      ∑ p ∈ T, (((A.filter fun w => p ∣ δ w).card : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hTW : (T.card : ℝ) ≤ W := by
    rw [hT]; exact_mod_cast (Finset.card_filter_le _ _).trans hW
  have hnn : 0 ≤ 1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ) := by positivity
  exact h1'.trans (h2.trans (mul_le_mul_of_nonneg_right hTW hnn))

open Classical in
/-- (E2): a prime `p ≤ K₀` with `p^{e_{H₀}(p)+1} ∣ Δ'_t(a)`; `≤ K₀ + 1` points (3.2 second half). -/
theorem condII_E2 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (δ : ℤ × ℤ → ℕ)
    (H2 : ∀ s : ℕ, Nat.Coprime s q → 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * s : ℕ) →
      ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' → w = w')
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (Y K0 : ℕ) (eH : ℕ → ℕ)
    (hbig : ∀ p, p.Prime → 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * p ^ (eH p + 1) : ℕ)) :
    (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ K0 ∧ p ^ (eH p + 1) ∣ δ w).card ≤ K0 + 1 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range (K0 + 1)).filter Nat.Prime := ⟨_, rfl⟩
  have hsub : (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ K0 ∧ p ^ (eH p + 1) ∣ δ w) ⊆
      T.biUnion (fun p => A.filter fun w => p ^ (eH p + 1) ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, p, hp, hpY, hKp, hpd⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_biUnion.2 ⟨p, ?_, Finset.mem_filter.2 ⟨hwA, hpd⟩⟩
    rw [hT]
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hKp), hp⟩
  have hterm : ∀ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ 1 := by
    intro p hp
    rw [hT] at hp
    have hpp : p.Prime := (Finset.mem_filter.1 hp).2
    apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨haA, had⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbA, hbd⟩ := Finset.mem_filter.1 hb
    have hcop : Nat.Coprime (p ^ (eH p + 1)) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => H3 a haA (h.trans had))).symm
    exact H2 _ hcop (hbig p hpp) a haA b hbA had hbd
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ T.card := by
    calc ∑ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ ∑ _p ∈ T, 1 :=
          Finset.sum_le_sum hterm
      _ = T.card := by simp
  have h3 : T.card ≤ K0 + 1 := by
    rw [hT]; exact (Finset.card_filter_le _ _).trans (by simp)
  exact h1.trans (h2.trans h3)

open Classical in
/-- (E3): the product of the primes of `PY` dividing `Δ'_t(a)` exceeds `Kth`; by Rankin's trick
`≤ Kth·K₀ + (5E²/(24q)) Kth^{-θ} e^{e(ln W+2)}` points (PDF p. 27). -/
theorem condII_E3 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (K0 Kth W : ℕ) (hK0 : 3 ≤ K0) (hKth : 1 ≤ Kth) (hW1 : 1 ≤ W)
    (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) (hPYK : ∀ p ∈ PY, p ≤ K0)
    (hPYW : PY.card ≤ W) :
    (((A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p).card : ℕ) : ℝ) ≤
      ((Kth * K0 : ℕ) : ℝ) + 5 / 24 * (P.Efun q : ℝ) ^ 2 / q *
        ((Kth : ℝ) ^ (-(1 / Real.log K0)) * Real.exp (Real.exp 1 * (Real.log W + 2))) := by
  obtain ⟨QQ, hQQ⟩ : ∃ QQ : Finset (Finset ℕ), QQ = PY.powerset.filter
      (fun Q => Kth < ∏ p ∈ Q, p ∧ ∏ p ∈ Q, p ≤ Kth * K0) := ⟨_, rfl⟩
  have hQQsub : QQ ⊆ PY.powerset := by rw [hQQ]; exact Finset.filter_subset _ _
  have hQQbig : ∀ Q ∈ QQ, Kth < ∏ p ∈ Q, p := by
    intro Q hQ; rw [hQQ] at hQ; exact (Finset.mem_filter.1 hQ).2.1
  have hQQle : ∀ Q ∈ QQ, ∏ p ∈ Q, p ≤ Kth * K0 := by
    intro Q hQ; rw [hQQ] at hQ; exact (Finset.mem_filter.1 hQ).2.2
  have hsub : (A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p) ⊆
      QQ.biUnion (fun Q => A.filter fun w => ∏ p ∈ Q, p ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, hgt⟩ := Finset.mem_filter.1 hw
    obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt (PY.filter (fun p => p ∣ δ w))
      (fun p => p) Kth K0 hKth (fun p hp => hPYK p (Finset.mem_filter.1 hp).1) hgt
    refine Finset.mem_biUnion.2 ⟨U, ?_, Finset.mem_filter.2 ⟨hwA, ?_⟩⟩
    · rw [hQQ]
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hUT.trans (Finset.filter_subset _ _)),
        hU1, hU2⟩
    · exact Finset.prod_primes_dvd (δ w)
        (fun p hp => (hPYp p (Finset.filter_subset _ _ (hUT hp))).prime)
        (fun p hp => (Finset.mem_filter.1 (hUT hp)).2)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hcardQ : ∀ Q ∈ QQ, (((A.filter fun w => ∏ p ∈ Q, p ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / q * (1 / ((∏ p ∈ Q, p : ℕ) : ℝ)) := by
    intro Q hQ
    have hs : 0 < ∏ p ∈ Q, p := by have := hQQbig Q hQ; omega
    refine (count_dvd_delta hq A hA δ H1 H3 _ hs).trans (le_of_eq ?_)
    push_cast
    rw [mul_one_div, div_div]
  -- the number of subsets
  have hQQcard : QQ.card ≤ Kth * K0 := by
    have hmaps : Set.MapsTo (fun Q : Finset ℕ => ∏ p ∈ Q, p) (QQ : Set (Finset ℕ))
        ((Finset.Icc 1 (Kth * K0) : Finset ℕ) : Set ℕ) := by
      intro Q hQ
      have hQ' : Q ∈ QQ := hQ
      have h1 := hQQbig Q hQ'
      have h2 := hQQle Q hQ'
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by show 1 ≤ ∏ p ∈ Q, p; omega, h2⟩)
    have hinj : Set.InjOn (fun Q : Finset ℕ => ∏ p ∈ Q, p) (QQ : Set (Finset ℕ)) := by
      intro Q₁ h₁ Q₂ h₂ heq
      have h₁' : Q₁ ∈ QQ := h₁
      have h₂' : Q₂ ∈ QQ := h₂
      have hp₁ : ∀ p ∈ Q₁, p.Prime := fun p hp => hPYp p (Finset.mem_powerset.1 (hQQsub h₁') hp)
      have hp₂ : ∀ p ∈ Q₂, p.Prime := fun p hp => hPYp p (Finset.mem_powerset.1 (hQQsub h₂') hp)
      calc Q₁ = (∏ p ∈ Q₁, p).primeFactors := (Nat.primeFactors_prod hp₁).symm
        _ = (∏ p ∈ Q₂, p).primeFactors := by
          rw [show ∏ p ∈ Q₁, p = ∏ p ∈ Q₂, p from heq]
        _ = Q₂ := Nat.primeFactors_prod hp₂
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using this
  have hrank := rankin_sum PY hPYp hPYK hK0 hW1 hPYW hKth QQ hQQsub hQQbig
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p).card : ℕ) : ℝ) ≤
      ∑ Q ∈ QQ, (((A.filter fun w => ∏ p ∈ Q, p ∣ δ w).card : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 := Finset.sum_le_sum hcardQ
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h2
  have hnn : 0 ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / q := by positivity
  have h3 : (QQ.card : ℝ) ≤ ((Kth * K0 : ℕ) : ℝ) := by exact_mod_cast hQQcard
  have h4 := mul_le_mul_of_nonneg_left hrank hnn
  linarith

/-- Pure number theory for condition (ii) (PDF p. 27): if `n = Δ'_t(a)` has no prime
`> K₀` dividing `Y`, no `p^{e(p)+1} ∣ n` for `p ∣ Y`, obeys (iii′), and the product `M` of the
primes `≤ K₀` of `Y` dividing `n` is `≤ Kth`, then `gcd(n, Y) ≤ K₀ Kth` and
`rad gcd(n, Y) ≤ Kth`. -/
theorem condII_small_part (n Y K0 H0 Kth : ℕ) (eH : ℕ → ℕ) (hn : n ≠ 0)
    (hspec : ∀ p, p.Prime → p ^ eH p ≤ H0)
    (h1 : ∀ p, p.Prime → p ∣ Y → p ∣ n → p ≤ K0)
    (h2 : ∀ p, p.Prime → p ∣ Y → p ≤ K0 → ¬ p ^ (eH p + 1) ∣ n)
    (hIII : ∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ n.factorization p),
        p ^ min (n.factorization p) (eH p) ≤ K0)
    (hM : ∏ p ∈ ((Finset.range (K0 + 1)).filter fun p => p.Prime ∧ p ∣ Y).filter
        (fun p => p ∣ n), p ≤ Kth) :
    Nat.gcd n Y ≤ K0 * Kth ∧ ∏ p ∈ (Nat.gcd n Y).primeFactors, p ≤ Kth := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd n Y := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : g ≠ 0 := by rw [hg]; exact (Nat.gcd_pos_of_pos_left _ hnpos).ne'
  have hgn : g ∣ n := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgY : g ∣ Y := by rw [hg]; exact Nat.gcd_dvd_right _ _
  obtain ⟨M, hMdef⟩ : ∃ M : Finset ℕ, M = ((Finset.range (K0 + 1)).filter
      fun p => p.Prime ∧ p ∣ Y).filter (fun p => p ∣ n) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have hpf : ∀ p ∈ g.primeFactors, p.Prime ∧ p ∈ M ∧ g.factorization p ≤ n.factorization p ∧
      n.factorization p ≤ eH p := by
    intro p hp
    obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp
    have hpn : p ∣ n := hpg.trans hgn
    have hpY : p ∣ Y := hpg.trans hgY
    have hpK : p ≤ K0 := h1 p hpp hpY hpn
    refine ⟨hpp, ?_, ?_, ?_⟩
    · rw [hMdef]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpK), hpp, hpY⟩, hpn⟩
    · have hd : p ^ g.factorization p ∣ n := (Nat.ordProj_dvd g p).trans hgn
      exact (hpp.pow_dvd_iff_le_factorization hn).1 hd
    · by_contra hlt
      push Not at hlt
      exact h2 p hpp hpY hpK ((hpp.pow_dvd_iff_le_factorization hn).2 hlt)
  have hsplit : g = (∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
      p ^ g.factorization p) *
      ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p), p ^ g.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hg0
  have hMn : ∀ p ∈ M, p ∣ n := by
    intro p hp; rw [hMdef] at hp; exact (Finset.mem_filter.1 hp).2
  have hMpos : 0 < ∏ p ∈ M, p := by
    apply Finset.prod_pos
    intro p hp
    rw [hMdef] at hp
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1.pos
  -- the powerful part is at most `K₀`
  have hA : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
      p ^ g.factorization p ≤ K0 := by
    refine le_trans (Nat.le_of_dvd ?_ ?_) hIII
    · apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _
    · have h1' : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
          p ^ g.factorization p ∣ ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
            p ^ min (n.factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨-, -, hle, hle2⟩ := hpf p hp1
        exact pow_dvd_pow p (le_min hle (hle.trans hle2))
      have h2' : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
          p ^ min (n.factorization p) (eH p) ∣
          ∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ n.factorization p),
            p ^ min (n.factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hpM, hle, hle2⟩ := hpf p hp1
        have hpn : p ∣ n := hMn p hpM
        have hv2 : 2 ≤ n.factorization p := hp2.trans hle
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpn, hn⟩, ?_, hv2⟩
        exact (pow_le_pow_right₀ hpp.one_lt.le (hv2.trans hle2)).trans (hspec p hpp)
      exact h1'.trans h2'
  -- the squarefree part divides the product over `M`
  have hB : ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p),
      p ^ g.factorization p ≤ Kth := by
    refine le_trans (Nat.le_of_dvd hMpos ?_) hM
    have e : ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p),
        p ^ g.factorization p = ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p),
            p := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp1
      have h0 : 0 < g.factorization p := hpp.factorization_pos_of_dvd hg0 hpg
      have : g.factorization p = 1 := by omega
      rw [this, pow_one]
    rw [e]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact (hpf p (Finset.mem_filter.1 hp).1).2.1
  have hrad : ∏ p ∈ g.primeFactors, p ≤ Kth := by
    refine le_trans (Nat.le_of_dvd hMpos ?_) hM
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact (hpf p hp).2.1
  refine ⟨?_, hrad⟩
  rw [hsplit]
  exact Nat.mul_le_mul hA hB

namespace Params

variable {P : Params}

/-- `Δ_t(a) ≠ 0` for `a ∈ Λ_{q,r_q} ∩ B_q` (`a ≤ E_q < a*_t`, PDF p. 26). -/
theorem Delta_ne_zero {D : AncestorData} {w : ℤ × ℤ} (hw : w ∈ P.latBoxPrim D.q D.rq)
    (t : Fin D.r) (h1 : 1 ≤ (D.astar t).1) (h2 : 1 ≤ (D.astar t).2)
    (hg : Int.gcd (D.astar t).1 (D.astar t).2 = 1) (h4 : 4 * (P.Efun D.q : ℤ) < (D.astar t).1) :
    D.Δ t w ≠ 0 := by
  intro h0
  have hz : (D.astar t).2 * w.1 - (D.astar t).1 * w.2 = 0 := Int.natAbs_eq_zero.1 h0
  obtain ⟨hB, -, hp⟩ := mem_latBoxPrim hw
  obtain ⟨b1, b2, b3, b4⟩ := Bq_bounds hB
  obtain ⟨n1, n2⟩ := Bq_nonneg hB
  have heq := eq_of_cross_eq_zero (w := D.astar t) (w' := w) (by linarith) (by linarith) n1 n2
    hg hp (by linarith)
  have h5 : (D.astar t).1 = w.1 := by rw [heq]
  have hE : (0 : ℤ) ≤ (P.Efun D.q : ℤ) := by positivity
  linarith

/-- `R_anc ≠ 0` (`a*_t` are pairwise distinct primitive points). -/
theorem Ranc_ne_zero (D : AncestorData) (hinj : Function.Injective D.astar)
    (hast : ∀ t, 1 ≤ (D.astar t).1 ∧ 1 ≤ (D.astar t).2 ∧
      Int.gcd (D.astar t).1 (D.astar t).2 = 1) : D.Ranc ≠ 0 := by
  unfold AncestorData.Ranc
  refine Finset.prod_ne_zero_iff.2 fun t₁ _ => Finset.prod_ne_zero_iff.2 fun t₂ _ => ?_
  by_cases h : t₁ < t₂
  · rw [ite_eq_left h]
    intro h0
    have hz := Int.natAbs_eq_zero.1 h0
    obtain ⟨a1, a2, a3⟩ := hast t₁
    obtain ⟨b1, b2, b3⟩ := hast t₂
    have heq := eq_of_cross_eq_zero (w := D.astar t₁) (w' := D.astar t₂) (by linarith)
      (by linarith) (by linarith) (by linarith) a3 b3 (by linarith)
    exact (ne_of_lt h) (hinj heq)
  · rw [ite_eq_right h]; exact one_ne_zero

end Params

/-- `R_anc ≤ (N²)^{r²}` (each `|b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}| ≤ N²`). -/
theorem AncestorData.Ranc_le (D : AncestorData) (N : ℕ)
    (hast : ∀ t, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ N ∧ 1 ≤ (D.astar t).2 ∧
      (D.astar t).2 ≤ N) : D.Ranc ≤ (N ^ 2) ^ (D.r * D.r) := by
  unfold AncestorData.Ranc
  have hterm : ∀ t₁ t₂ : Fin D.r, (if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ≤ N ^ 2 := by
    intro t₁ t₂
    obtain ⟨a1, a2, a3, a4⟩ := hast t₁
    obtain ⟨b1, b2, b3, b4⟩ := hast t₂
    have hN : 1 ≤ N := by omega
    split_ifs
    · have e1 : (D.astar t₁).2 * (D.astar t₂).1 ≤ (N : ℤ) ^ 2 := by nlinarith
      have e2 : (D.astar t₁).1 * (D.astar t₂).2 ≤ (N : ℤ) ^ 2 := by nlinarith
      have e3 : 0 ≤ (D.astar t₁).2 * (D.astar t₂).1 := by nlinarith
      have e4 : 0 ≤ (D.astar t₁).1 * (D.astar t₂).2 := by nlinarith
      have h : (((D.astar t₁).2 * (D.astar t₂).1 -
          (D.astar t₁).1 * (D.astar t₂).2).natAbs : ℤ) ≤ (N : ℤ) ^ 2 := by
        rw [Int.natCast_natAbs]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact_mod_cast h
    · exact Nat.one_le_pow _ _ (by omega)
  have hinner : ∀ t₁ : Fin D.r, (∏ t₂ : Fin D.r, if t₁ < t₂ then ((D.astar t₁).2 *
      (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ≤ (N ^ 2) ^ D.r := by
    intro t₁
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin D.r))
      (fun t₂ => if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
        (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) (N ^ 2) (fun t₂ _ => hterm t₁ t₂)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin D.r))
    (fun t₁ => ∏ t₂ : Fin D.r, if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ((N ^ 2) ^ D.r) (fun t₁ _ => hinner t₁)
  rw [Finset.card_univ, Fintype.card_fin, ← pow_mul] at this
  exact this

/-- Numerics of step (ii) (PDF p. 27), with `K_th = ⌊E_gcd / K₀⌋` and
`W = ⌈(ln N)²⌉` (a bound for `ω(y*_t)`, `ω(R_anc)`): every one of the six exceptional sets is
`≤ ½ e^{−39(ln ln N)²}|A₀|`. -/
theorem condII_numeric : EvParams fun P =>
    3 ≤ P.K0 ∧ 1 ≤ P.Egcd / P.K0 ∧ 1 ≤ ⌈(log (P.N : ℝ)) ^ 2⌉₊ ∧
    ∀ a Qv : ℝ, L13 P.N 3.99 ≤ a → 0 ≤ Qv → Qv ≤ 110 * a →
      ((⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) * (1 + 5 / 24 * Qv / P.K0) ≤
          exp (-39 * P.llN ^ 2) / 2 * a) ∧
      ((P.K0 : ℝ) + 1 ≤ exp (-39 * P.llN ^ 2) / 2 * a) ∧
      (((P.Egcd / P.K0 * P.K0 : ℕ) : ℝ) + 5 / 24 * Qv *
          (((P.Egcd / P.K0 : ℕ) : ℝ) ^ (-(1 / log (P.K0 : ℝ))) *
            exp (exp 1 * (log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) + 2))) ≤
        exp (-39 * P.llN ^ 2) / 2 * a) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_ge ((10 : ℝ) ^ 10),
    eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num)]
    with N hL hx0 hcube P hPN hP
  subst hPN
  unfold Params.llN
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = log (log (P.N : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Lambda13 (P.N : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hx, ← hΛ, ← hE] at hcube
  rw [← hx] at hx0 ⊢
  have hlam2 : 10 ^ 5 * (x + 1) ^ 2 ≤ Λ := by rw [hΛ, hx]; exact hL.lamloglog
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogN4 := hL.logN
  have hlogpos : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hlogN : log (P.N : ℝ) = exp x := by rw [hx, exp_log hlogpos]
  have hL13 : L13 P.N 3.99 = exp (3.99 * Λ) := by rw [hΛ]; rfl
  have hε0 : 0 < exp (-39 * x ^ 2) := exp_pos _
  -- constants
  have hx2 : (10 : ℝ) ^ 20 ≤ x ^ 2 := by nlinarith only [hx0]
  have hx4 : x ^ 2 ≤ x ^ 4 := by
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.2 (show (1 : ℝ) ≤ x ^ 2 by linarith))]
  have hexp1000 : (1001 : ℝ) ≤ exp 1000 := by linarith [add_one_le_exp (1000 : ℝ)]
  have hexp7 : (8 : ℝ) ≤ exp 7 := by linarith [add_one_le_exp (7 : ℝ)]
  have hexp3 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
  have hexpm1000 : exp (-1000) ≤ 1 / 1001 := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp1000
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hlam2
  have hlamsq : 10 ^ 5 * x ^ 2 ≤ Λ := by
    have e : (10 : ℝ) ^ 5 * (x + 1) ^ 2 = 10 ^ 5 * x ^ 2 + 10 ^ 5 * (2 * x + 1) := by ring
    linarith
  have hxsq : x ≤ x ^ 2 := by
    rw [sq]
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left hx1 (by linarith)
  have hxxl : 10 ^ 10 * x ≤ x ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hx0 (by linarith)
  -- `K₀`
  obtain ⟨hK0lo, hK0hi⟩ := Params.K0_bounds hP hL
  rw [← hx] at hK0lo hK0hi
  have hK0ge3 : (3 : ℝ) ≤ P.K0 := by linarith only [add_one_le_exp (159 * x ^ 2), hK0lo, hx2]
  have hK0one : (1 : ℝ) ≤ P.K0 := by linarith
  have hK0nat : 3 ≤ P.K0 := by exact_mod_cast hK0ge3
  have hlogK0 : Real.log (P.K0 : ℝ) ≤ 161 * x ^ 2 := by
    have := Real.log_le_log (by linarith) hK0hi
    rwa [Real.log_exp] at this
  have hlogK0pos : 0 < Real.log (P.K0 : ℝ) := Real.log_pos (by linarith)
  -- `E_gcd` from above
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  have hLq := abs_le.1 hP.L1qh_err
  have hL1 := abs_le.1 hP.L1h_near
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ E := by
    rw [hE]; exact rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
    one_le_rpow (by linarith) (by norm_num)
  have hEg' : (P.Egcd : ℝ) ≤ exp (E + 3) := by
    refine hEg.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEΛ : E + 3 ≤ Λ := by
    have h3 : 1 ≤ (x + 2) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 165 * (E + 1) ≤ 165 * (x + 2) ^ 3 * (E + 1) := by
      linarith only [mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ E + 1 by linarith)]
    have hΛ3 : (3 : ℝ) ≤ Λ := by linarith only [hlam2, hx2, hx1]
    linarith
  have hEgΛ : (P.Egcd : ℝ) ≤ exp Λ := hEg'.trans (exp_le_exp.2 hEΛ)
  -- `E_gcd` from below
  have hEglo := (Params.expWin_bounds hP.Egcd_win).1
  have hexp5 : x ^ 5 / 122880 ≤ exp (x / 4) := by
    have h := Real.pow_div_factorial_le_exp (x / 4) (show 0 ≤ x / 4 by linarith) 5
    have e : (((5 : ℕ).factorial : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [e] at h
    have e2 : (x / 4) ^ 5 / 120 = x ^ 5 / 122880 := by ring
    linarith
  have hY : 26000 * x ^ 4 ≤ exp (x / 4) := by
    have h5 : x ^ 5 = x * x ^ 4 := by ring
    have h6 := mul_le_mul_of_nonneg_right hx0 (show (0 : ℝ) ≤ x ^ 4 by positivity)
    linarith only [hexp5, h5, h6, (by positivity : (0 : ℝ) ≤ x ^ 4)]
  have hLqlo : exp (x / 4) / 2 - 1 ≤ (P.L1qh : ℝ) := by
    have h1 : log (P.N : ℝ) / 2 ≤ (P.L1h : ℝ) := by linarith
    have h2 : (log (P.N : ℝ) / 2) ^ ((1 : ℝ) / 4) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
      rpow_le_rpow (by linarith) h1 (by norm_num)
    have h3 : (log (P.N : ℝ) / 2) ^ ((1 : ℝ) / 4) =
        log (P.N : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hlogpos.le (by norm_num) _
    have h4 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h5 : log (P.N : ℝ) ^ ((1 : ℝ) / 4) = exp (x / 4) := by
      rw [rpow_def_of_pos hlogpos, hx]; congr 1; ring
    have h6 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := rpow_pos_of_pos (by norm_num) _
    have h7 : exp (x / 4) / 2 ≤ log (P.N : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [h5]; exact div_le_div_of_nonneg_left (exp_pos _).le h6 h4
    linarith
  have hEgexp : exp (exp (x / 4) / 2 - 4) ≤ (P.Egcd : ℝ) := by
    have h1 : exp (exp (x / 4) / 2 - 1 - 3) ≤ exp ((P.L1qh : ℝ) - 3) :=
      exp_le_exp.2 (by linarith)
    have h2 : exp ((P.L1qh : ℝ) - 3) ≤ exp (P.L1qh : ℝ) / 4 := by
      rw [sub_eq_add_neg, exp_add]
      have h' : exp (-3 : ℝ) ≤ 1 / 4 := by
        rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp3
      have := mul_le_mul_of_nonneg_left h' (exp_pos (P.L1qh : ℝ)).le
      linarith
    have h3 : exp (P.L1qh : ℝ) / 4 ≤ exp (P.L1qh : ℝ) / 2 - 1 := by
      have h4e : (4 : ℝ) ≤ exp (P.L1qh : ℝ) :=
        hexp3.trans (exp_le_exp.2 (show (3 : ℝ) ≤ P.L1qh by linarith [hLqlo, hY, hx4, hx2]))
      have key : ∀ e : ℝ, 4 ≤ e → e / 4 ≤ e / 2 - 1 := fun e he => by linarith
      exact key _ h4e
    have h4 : exp (exp (x / 4) / 2 - 4) = exp (exp (x / 4) / 2 - 1 - 3) := by
      congr 1; ring
    rw [h4]
    exact h1.trans (h2.trans (h3.trans hEglo))
  -- `K_th = E_gcd / K₀`
  have hEgK : (P.K0 : ℝ) ≤ P.Egcd := by
    have h1 : exp (161 * x ^ 2) ≤ exp (exp (x / 4) / 2 - 4) :=
      exp_le_exp.2 (by linarith [hY, hx4, hx2])
    linarith
  have hKth1 : 1 ≤ P.Egcd / P.K0 :=
    Nat.div_pos (by exact_mod_cast hEgK) (by omega)
  obtain ⟨Kth, hKth⟩ : ∃ Kth : ℕ, Kth = P.Egcd / P.K0 := ⟨_, rfl⟩
  rw [← hKth] at hKth1 ⊢
  have hKthlo : exp (exp (x / 4) / 4) ≤ (Kth : ℝ) := by
    have h1 : (P.Egcd : ℝ) ≤ P.K0 * (Kth + 1) := by
      have := Nat.lt_mul_div_succ P.Egcd (show 0 < P.K0 by omega)
      rw [← hKth] at this
      exact_mod_cast this.le
    have h2 : (1 : ℝ) ≤ Kth := by exact_mod_cast hKth1
    have h3 : (P.Egcd : ℝ) ≤ P.K0 * (2 * Kth) := by
      have := mul_le_mul_of_nonneg_left (show (Kth : ℝ) + 1 ≤ 2 * Kth by linarith)
        (Nat.cast_nonneg P.K0)
      linarith
    have h4 : exp (exp (x / 4) / 2 - 4) ≤ exp (161 * x ^ 2) * (2 * Kth) := by
      calc exp (exp (x / 4) / 2 - 4) ≤ P.Egcd := hEgexp
        _ ≤ P.K0 * (2 * Kth) := h3
        _ ≤ exp (161 * x ^ 2) * (2 * Kth) := by
          apply mul_le_mul_of_nonneg_right hK0hi; positivity
    have h5 : exp (exp (x / 4) / 4) * (exp (161 * x ^ 2) * 2) ≤ exp (exp (x / 4) / 2 - 4) := by
      rw [← mul_assoc, ← exp_add]
      have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h6 : exp (exp (x / 4) / 4 + 161 * x ^ 2) * 2 ≤
          exp (exp (x / 4) / 4 + 161 * x ^ 2) * exp 1 :=
        mul_le_mul_of_nonneg_left this (exp_pos _).le
      rw [← exp_add] at h6
      refine h6.trans (exp_le_exp.2 ?_)
      linarith [hY, hx4, hx2]
    have h7 : 0 < exp (161 * x ^ 2) * 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  -- the key bound on `Kth^{-θ}`
  have hW1 : (1 : ℝ) ≤ (log (P.N : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ log (P.N : ℝ) := hlogN ▸ one_le_exp (by linarith)
    nlinarith only [h1]
  have hWle : (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * exp (2 * x) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 2 by positivity)
    have h2 : (log (P.N : ℝ)) ^ 2 = exp (2 * x) := by
      rw [hlogN, ← exp_nat_mul]; congr 1
    have h3 : 1 ≤ exp (2 * x) := one_le_exp (by linarith)
    linarith
  have hWge1 : (1 : ℝ) ≤ (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := by
    have := Nat.le_ceil ((log (P.N : ℝ)) ^ 2)
    linarith
  have hlogW : Real.log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * x + 1 := by
    have h1 := Real.log_le_log (by linarith) hWle
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h1
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlogW0 : 0 ≤ Real.log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := Real.log_nonneg hWge1
  have hKthpow : (Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) ≤ exp (-(40 * x ^ 2)) := by
    have hKpos : (0 : ℝ) < Kth := by exact_mod_cast hKth1
    rw [rpow_def_of_pos hKpos]
    apply exp_le_exp.2
    have h1 : exp (x / 4) / 4 ≤ Real.log (Kth : ℝ) := by
      have := Real.log_le_log (exp_pos _) hKthlo
      rwa [Real.log_exp] at this
    have h2 : 40 * x ^ 2 * Real.log (P.K0 : ℝ) ≤ Real.log (Kth : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogK0 (show (0 : ℝ) ≤ 40 * x ^ 2 by positivity)
      linarith only [this, h1, hY, (by positivity : (0 : ℝ) ≤ x ^ 4)]
    rw [show Real.log (Kth : ℝ) * (-(1 / Real.log (P.K0 : ℝ))) =
        -(Real.log (Kth : ℝ) / Real.log (P.K0 : ℝ)) by ring, neg_le_neg_iff,
      le_div_iff₀ hlogK0pos]
    linarith
  -- assemble
  refine ⟨hK0nat, hKth1, by exact_mod_cast hWge1, ?_⟩
  intro a Qv ha hQ0 hQa
  rw [hL13] at ha
  obtain ⟨Wr, hWr⟩ : ∃ Wr : ℝ, Wr = (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := ⟨_, rfl⟩
  rw [← hWr] at hWle hWge1 hlogW hlogW0 ⊢
  have ha0 : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  have hε : exp (-39 * x ^ 2) * exp (39 * x ^ 2) = 1 := by
    rw [← exp_add]; simp
  have hεa : exp (-39 * x ^ 2) * exp (3.99 * Λ) ≤ exp (-39 * x ^ 2) * a :=
    mul_le_mul_of_nonneg_left ha hε0.le
  have hεapos : 0 < exp (-39 * x ^ 2) * a := mul_pos hε0 ha0
  have hbig : ∀ c : ℝ, c + 39 * x ^ 2 + 7 ≤ 3.99 * Λ →
      8 * exp c ≤ exp (-39 * x ^ 2) * exp (3.99 * Λ) := by
    intro c hc
    have h1 : exp c * exp (39 * x ^ 2) * exp 7 ≤ exp (3.99 * Λ) := by
      rw [← exp_add, ← exp_add]; exact exp_le_exp.2 hc
    have h2 : exp c * exp (39 * x ^ 2) * 8 ≤ exp c * exp (39 * x ^ 2) * exp 7 :=
      mul_le_mul_of_nonneg_left hexp7 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hε0.le
    have h4 : exp (-39 * x ^ 2) * (exp c * exp (39 * x ^ 2) * 8) = 8 * exp c := by
      have : exp (-39 * x ^ 2) * (exp c * exp (39 * x ^ 2) * 8) =
          (exp (-39 * x ^ 2) * exp (39 * x ^ 2)) * (exp c * 8) := by ring
      rw [this, hε]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- B1
    have hK0inv : 1 / (P.K0 : ℝ) ≤ 4 * exp (-(159 * x ^ 2)) := by
      rw [div_le_iff₀ (by linarith)]
      have e : exp (-(159 * x ^ 2)) * exp (159 * x ^ 2) = 1 := by rw [← exp_add]; simp
      have := mul_le_mul_of_nonneg_left hK0lo (exp_pos (-(159 * x ^ 2))).le
      linarith only [this, e]
    have h1 : Wr ≤ exp (-39 * x ^ 2) / 4 * a := by
      have := hbig (2 * x) (by linarith [hlamsq, hxsq, hx2])
      linarith
    have h2 : Wr * (5 / 24 * Qv / P.K0) ≤ exp (-39 * x ^ 2) / 4 * a := by
      have e1 : 5 / 24 * Qv / (P.K0 : ℝ) = 5 / 24 * Qv * (1 / P.K0) := by ring
      have e2 : 5 / 24 * Qv ≤ 23 * a := by linarith
      have e3 : 5 / 24 * Qv * (1 / (P.K0 : ℝ)) ≤ 23 * a * (4 * exp (-(159 * x ^ 2))) :=
        mul_le_mul e2 hK0inv (by positivity) (by positivity)
      have e4 : Wr * (5 / 24 * Qv / P.K0) ≤
          2 * exp (2 * x) * (23 * a * (4 * exp (-(159 * x ^ 2)))) := by
        rw [e1]; exact mul_le_mul hWle e3 (by positivity) (by positivity)
      have e5 : 2 * exp (2 * x) * (23 * a * (4 * exp (-(159 * x ^ 2)))) =
          184 * a * exp (2 * x - 159 * x ^ 2) := by
        rw [sub_eq_add_neg, exp_add]; ring
      have e6 : exp (2 * x - 159 * x ^ 2) =
          exp (-39 * x ^ 2) * exp (2 * x - 120 * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have e7 : exp (2 * x - 120 * x ^ 2) ≤ 1 / 1001 := by
        refine le_trans (exp_le_exp.2 ?_) hexpm1000; linarith [hxxl, hx2]
      calc Wr * (5 / 24 * Qv / P.K0) ≤ 184 * a * exp (2 * x - 159 * x ^ 2) :=
            e4.trans (le_of_eq e5)
        _ = 184 * a * (exp (-39 * x ^ 2) * exp (2 * x - 120 * x ^ 2)) := by rw [e6]
        _ ≤ 184 * a * (exp (-39 * x ^ 2) * (1 / 1001)) := by gcongr
        _ ≤ exp (-39 * x ^ 2) / 4 * a := by linarith [hεapos]
    have e : Wr * (1 + 5 / 24 * Qv / P.K0) = Wr + Wr * (5 / 24 * Qv / P.K0) := by ring
    rw [e]
    linarith
  · -- B2
    have hc := hbig (161 * x ^ 2) (by linarith [hlamsq, hxsq, hx2])
    have h1 : (P.K0 : ℝ) + 1 ≤ 2 * exp (161 * x ^ 2) := by
      have := one_le_exp (show (0 : ℝ) ≤ 161 * x ^ 2 by positivity)
      linarith
    linarith
  · -- B3
    have hnat : ((Kth * P.K0 : ℕ) : ℝ) ≤ P.Egcd := by
      have : Kth * P.K0 ≤ P.Egcd := by rw [hKth]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hA : exp Λ ≤ exp (-39 * x ^ 2) / 4 * a := by
      have := hbig Λ (by linarith [hlamsq, hxsq, hx2])
      linarith
    have hT : (Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) *
        exp (exp 1 * (Real.log Wr + 2)) ≤ exp (-39 * x ^ 2) / 1001 := by
      have h1 : exp 1 * (Real.log Wr + 2) ≤ 3 * (2 * x + 3) :=
        mul_le_mul (by linarith [exp_one_lt_d9]) (by linarith) (by linarith) (by norm_num)
      have h2 : exp (exp 1 * (Real.log Wr + 2)) ≤ exp (6 * x + 9) :=
        exp_le_exp.2 (by linarith)
      have h3 := mul_le_mul hKthpow h2 (exp_pos _).le (exp_pos _).le
      have h4 : exp (-(40 * x ^ 2)) * exp (6 * x + 9) =
          exp (-39 * x ^ 2) * exp (-(x ^ 2) + 6 * x + 9) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have h5 : exp (-(x ^ 2) + 6 * x + 9) ≤ 1 / 1001 := by
        refine le_trans (exp_le_exp.2 ?_) hexpm1000; linarith [hxxl, hx2]
      have h6 := mul_le_mul_of_nonneg_left h5 hε0.le
      calc _ ≤ exp (-(40 * x ^ 2)) * exp (6 * x + 9) := h3
        _ = exp (-39 * x ^ 2) * exp (-(x ^ 2) + 6 * x + 9) := h4
        _ ≤ exp (-39 * x ^ 2) * (1 / 1001) := h6
        _ = exp (-39 * x ^ 2) / 1001 := by ring
    have hB : 5 / 24 * Qv * ((Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) *
        exp (exp 1 * (Real.log Wr + 2))) ≤ exp (-39 * x ^ 2) / 4 * a := by
      have e2 : 5 / 24 * Qv ≤ 23 * a := by linarith
      have := mul_le_mul e2 hT (by positivity) (by positivity)
      linarith [hεapos]
    linarith [hnat, hEgΛ, hA, hB]

end IntegerFactorization
