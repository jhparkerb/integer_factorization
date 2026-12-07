module

public import IntegerFactorization.Sec3.Lemma364.ConditionIIb

@[expose] public section

namespace IntegerFactorization

open Real

namespace Params

variable {P : Params}

open Classical in
/-- One large prime power `p^β > H₀`: at most `|ι|` points (PDF p. 27). -/
theorem flat_case_one {q rq : ℕ} {ι : Type*} [Fintype ι] (vec : ι → ℤ × ℤ)
    (hvec : ∀ i, IsCoprime (vec i).2 (vec i).1) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (m : ℕ) (hmq : Nat.Coprime m q)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ))
    (hline : ∀ w ∈ A, ∃ i, (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) :
    A.card ≤ Fintype.card ι := by
  have hsub : A ⊆ Finset.univ.biUnion
      (fun i => A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) := by
    intro w hw
    obtain ⟨i, hi⟩ := hline w hw
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hw, hi⟩⟩
  have h1 : ∀ i, (A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2).card ≤ 1 := by
    intro i
    apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨haA, had⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbA, hbd⟩ := Finset.mem_filter.1 hb
    exact latBoxPrim_eq_of_dvd_isCoprime (hA haA) (hA hbA) hmq (hvec i) had hbd hbig
  have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h4 : ∑ i : ι, (A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2).card ≤
      ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h1 i
  simpa using h2.trans h4

open Classical in
/-- A prefix `f♭₀ = ∏_{p ∈ U} p^{E_p} > H₀`: the points are determined by the map
`U → ι` choosing the line for each prime (PDF p. 27). -/
theorem flat_case_two {q rq : ℕ} (hqp : q.Prime) {ι : Type*} [Fintype ι] [Nonempty ι]
    (vec : ι → ℤ × ℤ) (hvec : ∀ i, IsCoprime (vec i).2 (vec i).1) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (U : Finset ℕ) (E : ℕ → ℕ) (hU : ∀ p ∈ U, p.Prime)
    (hUq : ∀ p ∈ U, p ≠ q)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * ∏ p ∈ U, p ^ E p : ℕ))
    (hline : ∀ w ∈ A, ∀ p ∈ U, ∃ i,
      ((p ^ E p : ℕ) : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) :
    A.card ≤ Fintype.card ι ^ U.card := by
  choose! φ hφ using hline
  have hmq : Nat.Coprime (∏ p ∈ U, p ^ E p) q :=
    Nat.Coprime.prod_left fun p hp =>
      Nat.Coprime.pow_left _ ((Nat.coprime_primes (hU p hp) hqp).2 (hUq p hp))
  have hinj : Set.InjOn (fun w : ℤ × ℤ => fun p : U => φ w p.1) (A : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    have hwA : w ∈ A := hw
    have hwA' : w' ∈ A := hw'
    have hdv : ∀ p ∈ U, ((p ^ E p : ℕ) : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
      intro p hp
      have e1 : φ w p = φ w' p := congrFun heq ⟨p, hp⟩
      have hd := hφ w hwA p hp
      have hd' := hφ w' hwA' p hp
      rw [← e1] at hd'
      exact cross_dvd_of_line (hvec _) hd hd'
    have hnat : ∏ p ∈ U, p ^ E p ∣ (w'.2 * w.1 - w.2 * w'.1).natAbs :=
      prod_primePow_dvd _ E U hU fun p hp => Int.natCast_dvd.1 (hdv p hp)
    have hm : ((∏ p ∈ U, p ^ E p : ℕ) : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 :=
      Int.natCast_dvd.2 hnat
    exact latBoxPrim_eq_of_cross_dvd (hA hwA) (hA hwA') hmq hm hbig
  have hmaps : Set.MapsTo (fun w : ℤ × ℤ => fun p : U => φ w p.1) (A : Set (ℤ × ℤ))
      ((Finset.univ : Finset (U → ι)) : Set (U → ι)) := fun w _ =>
          Finset.mem_coe.2 (Finset.mem_univ _)
  calc A.card ≤ (Finset.univ : Finset (U → ι)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Fintype.card ι ^ U.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

end Params

open Classical in
/-- **L3.6(4) `f♭ > H₀`, one `f`** (PDF p. 27): with `V = {a*_0, …, a*_{r−1}, a₂}`,
pigeonhole puts each `p^{⌈α/V⌉}` on some `|b_v a₁ − a_v b₁|`. Either some `p^β ∥ f♭` exceeds
`H₀ > E_q²/q` (at most `V` points by (3.2)), or a prefix `f♭₀ ∈ (H₀, H₀²]` with
`V^{ω(f♭₀)} = L_N(1/3, o(1))` maps `{p ∣ f♭₀} → V`, each a congruence modulo `f♭₀` hitting at
most one point. -/
theorem flat_large_per_f : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D, ∀ f ∈ P.Sbad,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f).card : ℝ) ≤
        L13 P.N 0.01 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_ge ((10 : ℝ) ^ 9)]
    with N hL hℓ P hPN hP
  subst hPN
  intro g₀ g₁ D hD w₂ hw₂ f hf
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  have hqf : ∀ f ∈ P.Sbad, ¬ D.q ∣ f := by
    intro f hf hqf; apply hqexc
    simp only [Params.Qexc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, hqf⟩⟩
  -- `H₀ ≥ e^{4Λ̂}`
  have hH0 : exp (4 * (P.Λ13h : ℝ)) ≤ P.H0 := by
    have := (Params.expWin_bounds hP.H0_win).1
    have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) =
        exp (4 * (P.Λ13h : ℝ)) * exp (1 / 5 * (P.Λ13h : ℝ)) := by
      rw [← exp_add]; ring_nf
    have h2 : 4 ≤ exp (1 / 5 * (P.Λ13h : ℝ)) := by
      have : (3 : ℝ) ≤ 1 / 5 * (P.Λ13h : ℝ) := by linarith
      linarith [add_one_le_exp (1 / 5 * (P.Λ13h : ℝ))]
    have h3 : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
    nlinarith
  have hH01 : 1 ≤ P.H0 := by
    have : (1 : ℝ) ≤ P.H0 := le_trans (one_le_exp (by linarith)) hH0
    exact_mod_cast this
  have hL13pos : 0 < L13 P.N 0.01 := exp_pos _
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), S = ((P.A0clean g₀ g₁ D).erase w₂).filter
      (fun w₁ => f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f) := ⟨_, rfl⟩
  rw [← hS]
  by_cases hFb : P.H0 < Params.fflat (D.r + 1) f
  swap
  · have h0 : S.card = 0 := by
      rw [hS]
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ h => hFb h.2)
    rw [h0, Nat.cast_zero]; exact hL13pos.le
  -- numerics
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have hJ := Params.J_le hP hL
    have hl := hL.loglog
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := by
    have := hL.logN
    linarith [exp_one_lt_d9]
  have hΛ3 : exp (log (log (P.N : ℝ)) / 3) ≤ Lambda13 (P.N : ℝ) := by
    have h1 := rpow_third_le_Lambda13 hexp1
    have h2 : log (P.N : ℝ) ^ ((1 : ℝ) / 3) = exp (log (log (P.N : ℝ)) / 3) := by
      rw [rpow_def_of_pos (by linarith [hL.logN])]; congr 1; ring
    rwa [h2] at h1
  have hsq : L13 P.N 2.1 ^ 2 = exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    unfold L13; rw [← exp_nat_mul]; congr 1; push_cast; linarith
  have hH0sq : (P.H0 : ℝ) * P.H0 ≤ exp (9 * Lambda13 (P.N : ℝ)) := by
    have hx := hL.lam
    have hH0le := Params.H0_le hP hL
    have h1 : (P.H0 : ℝ) ≤ 625 * exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← hsq]; exact hH0le
    have h2 : (390625 : ℝ) ≤ exp (3 / 5 * Lambda13 (P.N : ℝ)) := by
      have e : exp (3 / 5 * Lambda13 (P.N : ℝ)) =
          exp (3 / 10 * Lambda13 (P.N : ℝ)) * exp (3 / 10 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; congr 1; ring
      have h := add_one_le_exp (3 / 10 * Lambda13 (P.N : ℝ))
      have hX : (3001 : ℝ) ≤ exp (3 / 10 * Lambda13 (P.N : ℝ)) := by linarith
      rw [e]
      linarith only [mul_le_mul hX hX (by norm_num) (by positivity)]
    have e2 : exp (9 * Lambda13 (P.N : ℝ)) = exp (21 / 5 * Lambda13 (P.N : ℝ)) *
        exp (21 / 5 * Lambda13 (P.N : ℝ)) * exp (3 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e2]
    have hp : 0 < exp (21 / 5 * Lambda13 (P.N : ℝ)) := exp_pos _
    have h3 : (P.H0 : ℝ) * P.H0 ≤
        (625 * exp (21 / 5 * Lambda13 (P.N : ℝ))) * (625 * exp (21 / 5 * Lambda13 (P.N : ℝ))) :=
      mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
    linarith only [h3, mul_le_mul_of_nonneg_left h2 (mul_pos hp hp).le]
  have hSsub : S ⊆ P.latBoxPrim D.q D.rq := by
    intro w hw
    rw [hS] at hw
    exact Params.A0clean_subset g₀ g₁ D
      (Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1)
  have hlat₂ := Params.A0clean_subset g₀ g₁ D hw₂
  -- the index type and lines
  obtain ⟨vec, hv0, hvs⟩ : ∃ vec : Option (Fin D.r) → ℤ × ℤ,
      vec none = w₂ ∧ ∀ t, vec (some t) = D.astar t :=
    ⟨fun o => o.elim w₂ D.astar, rfl, fun _ => rfl⟩
  have hvec : ∀ i, IsCoprime (vec i).2 (vec i).1 := by
    intro i
    cases i with
    | none =>
      rw [hv0]
      exact (Int.isCoprime_iff_gcd_eq_one.2 (Params.mem_latBoxPrim hlat₂).2.2).symm
    | some t =>
      rw [hvs]
      exact (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
  have hcardι : Fintype.card (Option (Fin D.r)) = D.r + 1 := by simp
  -- `F = f''` and its exponents
  have hF0 : Params.fpp f ≠ 0 := by
    intro h0
    have h1 : Params.fflat (D.r + 1) f = 1 := by
      unfold Params.fflat; rw [h0]; simp
    rw [h1] at hFb
    omega
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hpq : ∀ p ∈ (Params.fpp f).primeFactors, p ≠ D.q := by
    intro p hp hpq'
    obtain ⟨-, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    exact hqf f hf (hpq' ▸ hpd.trans hFf)
  -- the pigeonhole step, for each point of `S`
  have hline : ∀ w₁ ∈ S, ∀ p ∈ (Params.fpp f).primeFactors, ∃ i : Option (Fin D.r),
      ((p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) : ℕ) : ℤ) ∣
        (vec i).2 * w₁.1 - (vec i).1 * w₁.2 := by
    intro w₁ hw₁ p hp
    rw [hS] at hw₁
    obtain ⟨hw₁e, hdvd, -⟩ := Finset.mem_filter.1 hw₁
    obtain ⟨hw₁ne, hw₁A⟩ := Finset.mem_erase.1 hw₁e
    obtain ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0', hqf', hFPC⟩ :=
      fpp_basic P g₀ g₁ D hD' w₁ hw₁A w₂ hw₂ hw₁ne f hf hdvd
    have hlat₁ := Params.A0clean_subset g₀ g₁ D hw₁A
    have hqdvd : D.q ∣ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs :=
      Int.natCast_dvd.1 (Params.q_dvd_cross hlat₁ hlat₂)
    obtain ⟨T, hT0', hTs⟩ : ∃ T : Option (Fin D.r) → ℕ,
        T none = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q ∧ ∀ t, T (some t) = D.Δ' t w₁ :=
      ⟨fun o => o.elim ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) (fun t => D.Δ' t w₁),
        rfl, fun _ => rfl⟩
    have hT0 : ∀ i, T i ≠ 0 := by
      intro i
      cases i with
      | none => rw [hT0']; exact hCpos.ne'
      | some t => rw [hTs]; exact hΔ'pos t
    have hprod : ∏ i, T i =
        (∏ t, D.Δ' t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
      rw [Fintype.prod_option, hT0']
      simp only [hTs]
      exact mul_comm _ _
    have hpd : p ^ (Params.fpp f).factorization p ∣ ∏ i, T i := by
      rw [hprod]
      exact (Nat.ordProj_dvd _ _).trans hFPC
    obtain ⟨hpp, -, -⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨i, hi⟩ := exists_pow_dvd_of_prod T hT0 hpp hpd
    refine ⟨i, ?_⟩
    rw [hcardι] at hi
    apply Int.natCast_dvd.2
    cases i with
    | none =>
      rw [hT0'] at hi
      have h1 : p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) ∣
          (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs := hi.trans (Nat.div_dvd_of_dvd hqdvd)
      have h2 : (w₂.2 * w₁.1 - w₂.1 * w₁.2) = (w₂.2 * w₁.1 - w₁.2 * w₂.1) := by ring
      rw [hv0, h2]
      exact h1
    | some t =>
      rw [hTs] at hi
      rw [hvs]
      exact hi.trans (hΔ'dvd t)
  -- case split
  by_cases hbig1 : ∃ p ∈ (Params.fpp f).primeFactors,
      P.H0 < p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))
  · -- one large prime power
    obtain ⟨p, hp, hpH⟩ := hbig1
    have hmq : Nat.Coprime (p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) /
        (D.r + 1))) D.q :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) hqp).2
        (hpq p hp))
    have hbig : 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q *
        (p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) : ℕ) :=
      Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ
        (m := p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
        (le_trans hH0 (by exact_mod_cast hpH.le))
    have hc := Params.flat_case_one vec hvec S hSsub _ hmq hbig
      (fun w hw => hline w hw p hp)
    rw [hcardι] at hc
    have hc' : (S.card : ℝ) ≤ (D.r : ℝ) + 1 := by exact_mod_cast hc
    have hlam2 := hL.lamloglog
    have hl := hL.loglog
    have h1 := add_one_le_exp (1 / 100 * Lambda13 (P.N : ℝ))
    have : L13 P.N 0.01 = exp (1 / 100 * Lambda13 (P.N : ℝ)) := by
      unfold L13; congr 1; norm_num
    rw [this]
    nlinarith [sq_nonneg (log (log (P.N : ℝ)))]
  · -- all prime powers are `≤ H₀`: a prefix `f♭₀ ∈ (H₀, H₀²]`
    push Not at hbig1
    have hw : ∀ p ∈ (Params.fpp f).primeFactors,
        p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) ≤ P.H0 := hbig1
    have hFb' : P.H0 < ∏ p ∈ (Params.fpp f).primeFactors,
        p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) := hFb
    obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt _
      (fun p => p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
      P.H0 P.H0 hH01 hw hFb'
    have hUp : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hUT hp)
    have hUq : ∀ p ∈ U, p ≠ D.q := fun p hp => hpq p (hUT hp)
    have hbig : 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q *
        (∏ p ∈ U, p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) : ℕ) :=
      Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ
        (m := ∏ p ∈ U, p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
        (le_trans hH0 (by exact_mod_cast hU1.le))
    have hc := Params.flat_case_two hqp vec hvec S hSsub U
      (fun p => (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) hUp hUq hbig
      (fun w hw p hp => hline w hw p (hUT hp))
    rw [hcardι] at hc
    -- `ω ≤ 26 Υ`: `(|U|+1)! ≤ ∏ p ≤ f♭₀ ≤ H₀²`
    have hfac : (U.card + 1).factorial ≤ P.H0 * P.H0 := by
      refine (factorial_le_prod_finset U fun p hp => (hUp p hp).two_le).trans ?_
      refine le_trans ?_ hU2
      apply Nat.le_of_dvd
      · exact lt_of_le_of_lt (Nat.zero_le _) hU1
      · refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨hpp, hpdF, -⟩ := Nat.mem_primeFactors.1 (hUT hp)
        have h1 : 0 < (Params.fpp f).factorization p :=
          hpp.factorization_pos_of_dvd hF0 hpdF
        have h2 : 1 ≤ ((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos D.r)).2 (by omega)
        exact dvd_pow_self p (Nat.one_le_iff_ne_zero.1 h2)
    have hfacR : (((U.card + 1).factorial : ℕ) : ℝ) ≤ exp (9 * Lambda13 (P.N : ℝ)) := by
      have : (((U.card + 1).factorial : ℕ) : ℝ) ≤ ((P.H0 * P.H0 : ℕ) : ℝ) := by
        exact_mod_cast hfac
      push_cast at this
      exact this.trans hH0sq
    have hVle : ((D.r + 1 : ℕ) : ℝ) ≤ 2 * log (log (P.N : ℝ)) := by
      have hl := hL.loglog
      push_cast
      linarith
    have hnum := pow_le_exp_aux hℓ hΛ3 hVle hfacR
    have : L13 P.N 0.01 = exp (1 / 100 * Lambda13 (P.N : ℝ)) := by
      unfold L13; congr 1; norm_num
    rw [this]
    refine le_trans ?_ hnum
    exact_mod_cast hc

theorem Params.flatNum : EvParams fun P =>
    L13 P.N 1.48 * L13 P.N 0.01 ≤ L13 P.N 1.50 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_L13_mono (show (1.48 + 0.01 : ℝ) ≤ 1.50 by norm_num)]
    with N h P hPN hP
  subst hPN
  rw [L13_mul]; exact h

open Classical in
/-- **L3.6(4) step (`f♭ > H₀`)** (PDF p. 27): with `V = {a*_0, …, a*_{r−1}, a₂}`,
pigeonhole puts each `p^{⌈α/V⌉}` on some `|b_v a₁ − a_v b₁|`. Either some `p^β ∥ f♭` exceeds
`H₀ > E_q²/q` (at most `V` points by (3.2)), or a prefix `f♭₀ ∈ (H₀, H₀²]` with
`V^{ω(f♭₀)} = L_N(1/3, o(1))` maps `{p ∣ f♭₀} → V`, each a congruence modulo `f♭₀` hitting at
most one point. Summing over `|S_bad| ≤ L_N(1/3,1.48)`. -/
theorem card_A0clean_flat_large_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f).card : ℝ) ≤
        L13 P.N 1.50 := by
  have H := (lemma_3_6_1 hC.largeSieve hC.pnt).and (flat_large_per_f.and Params.flatNum)
  refine H.mono fun P hP ⟨h1, hper, hnum⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  obtain ⟨hSbad, -, -⟩ := h1 hD.1.1
  have hcnt := card_filter_exists_mem_le ((P.A0clean g₀ g₁ D).erase w₂) P.Sbad
    (fun f w₁ => f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f) (L13 P.N 0.01)
    (fun f hf => hper g₀ g₁ D hD w₂ hw₂ f hf)
  calc _ ≤ P.Sbad.card * L13 P.N 0.01 := hcnt
    _ ≤ L13 P.N 1.48 * L13 P.N 0.01 := mul_le_mul_of_nonneg_right hSbad (exp_pos _).le
    _ ≤ L13 P.N 1.50 := hnum

/-- `|b₂a₁ − a₂b₁|/q ≤ L_N(1/3, 4.01)` on `B_q`. -/
theorem Params.cross_div_q_le : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
    ∀ w ∈ P.latBoxPrim q rq, ∀ w' ∈ P.latBoxPrim q rq,
      (((w'.2 * w.1 - w.2 * w'.1).natAbs / q : ℕ) : ℝ) ≤ L13 P.N 4.01 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Lambda13_ge 2,
    eventually_const_mul_L13_le (exp 4) (a := 4) (b := 4.01) (by norm_num)]
    with N hΛ hK P hPN hP
  subst hPN
  intro q rq hqp hBq hqQ w hw w' hw'
  have hΛh := abs_le.1 hP.Λ13h_near
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
  have hdet := Params.Bq_det_bound (Params.mem_latBoxPrim hw).1 (Params.mem_latBoxPrim hw').1
  have hd' : (32 : ℝ) * |((w'.2 : ℝ) * w.1 - w.2 * w'.1)| ≤ 5 * (P.Efun q : ℝ) ^ 2 := by
    exact_mod_cast hdet
  have hc1 : (((w'.2 * w.1 - w.2 * w'.1).natAbs / q : ℕ) : ℝ) ≤
      ((w'.2 * w.1 - w.2 * w'.1).natAbs : ℝ) / q := Nat.cast_div_le
  rw [Nat.cast_natAbs, Int.cast_abs] at hc1
  push_cast at hc1
  -- `E² ≤ q e^{4Λ̂}/8 + 2`
  set L := (P.Λ13h : ℝ) with hLdef
  have hLg1 : 1 ≤ L := by linarith
  have hE := (Params.E_sqrt_bounds hP hLg1 hBq hqQ).2
  have hsq2 : sqrt (q : ℝ) ^ 2 = q := sq_sqrt hq0.le
  have hE0 : (0 : ℝ) ≤ P.Efun q := by positivity
  have he4 : exp (2 * L) ^ 2 = exp (4 * L) := by rw [← exp_nat_mul]; ring_nf
  have hEsq : ((P.Efun q : ℝ)) ^ 2 ≤ 25 / 4 * (q * exp (4 * L)) := by
    have := pow_le_pow_left₀ hE0 hE 2
    calc _ ≤ (5 / 2 * (sqrt (q : ℝ) * exp (2 * L))) ^ 2 := this
      _ = 25 / 4 * (sqrt (q : ℝ) ^ 2 * exp (2 * L) ^ 2) := by ring
      _ = _ := by rw [hsq2, he4]
  have hL4 : exp (4 * L) ≤ exp 4 * L13 P.N 4 := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have hL1 : 1 ≤ L13 P.N 4 := one_le_exp (by linarith)
  have he1 : 1 ≤ exp (4 : ℝ) := one_le_exp (by norm_num)
  -- the quotient
  set X := |((w'.2 : ℝ) * w.1 - w.2 * w'.1)| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hXq : X / q ≤ 5 * (P.Efun q : ℝ) ^ 2 / 32 / q := by
    apply div_le_div_of_nonneg_right _ hq0.le; linarith
  have hEq : 5 * (P.Efun q : ℝ) ^ 2 / 32 / q ≤ exp 4 * L13 P.N 4 := by
    rw [div_div, div_le_iff₀ (mul_pos (by norm_num) hq0)]
    have h1 : (q : ℝ) * exp (4 * L) ≤ q * (exp 4 * L13 P.N 4) :=
      mul_le_mul_of_nonneg_left hL4 hq0.le
    have h2 : (1 : ℝ) ≤ exp 4 * L13 P.N 4 := one_le_mul_of_one_le_of_one_le he1 hL1
    nlinarith [mul_le_mul_of_nonneg_left h2 hq0.le]
  linarith

open Classical in
/-- **L3.6(4) step (upper bound on `f''`), core** (PDF pp. 27–28): `f''` is prime to `q`
(`q ∉ Q_exc`) and divides `(∏_t Δ'_t(a₁)) · |b₂a₁ − a₂b₁|/q`. The prime-power factors of
`∏_t gcd(f'', Δ'_t(a₁))` split into (a) `γ_t(p) ≥ 2` (at most `K₀^r`, by (iii′) and
`A⁰_clean`), (b) `γ_t(p) = 1` at `≥ 2` indices (at most `E_gcd^r`, as `p ∣ R_anc`, by (ii)),
(c) `γ_t(p) = 1` at one index (dividing `f♭`). -/
theorem fpp_core : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      w₁ ≠ w₂ → ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ →
        Params.fpp f ≤ Params.fflat (D.r + 1) f * P.K0 ^ D.r * P.Egcd ^ D.r *
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  refine ⟨0, fun P _ _ => ?_⟩
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  exact fpp_core_aux P g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd

open Classical in
/-- **L3.6(4) step (upper bound on `f''`)** (PDF pp. 27–28): `f''` is prime to `q`
(`q ∉ Q_exc`) and divides `(∏_t Δ'_t(a₁)) · |b₂a₁ − a₂b₁|/q`. The prime-power factors of
`∏_t gcd(f'', Δ'_t(a₁))` split into (a) `γ_t(p) ≥ 2` (at most `K₀^r`, by (iii′) and
`A⁰_clean`), (b) `γ_t(p) = 1` at `≥ 2` indices (at most `E_gcd^r`, as `p ∣ R_anc`, by (ii)),
(c) `γ_t(p) = 1` at one index (dividing `f♭`); and `|b₂a₁ − a₂b₁|/q ≤ L_N(1/3,4.01)`. -/
theorem fpp_le_fflat_mul : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      w₁ ≠ w₂ → ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ →
        (Params.fpp f : ℝ) ≤
          Params.fflat (D.r + 1) f * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 := by
  have H := fpp_core.and Params.cross_div_q_le
  refine H.mono fun P hP ⟨hcore, hcross⟩ => ?_
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  have h1 := hcore g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  obtain ⟨hbase, hqp, hBq, hqQ, -⟩ := hD
  have h2 := hcross D.q D.rq hqp hBq hqQ w₁ (Params.A0clean_subset g₀ g₁ D hw₁) w₂
    (Params.A0clean_subset g₀ g₁ D hw₂)
  have h1' : (Params.fpp f : ℝ) ≤ (Params.fflat (D.r + 1) f : ℝ) * (P.K0 : ℝ) ^ D.r *
      (P.Egcd : ℝ) ^ D.r * (((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q : ℕ) : ℝ) := by
    exact_mod_cast h1
  exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

open Classical in
/-- **L3.6(4) step (condition (i))** (PDF p. 26): if `a*_t/b*_t ≥ 9`, (i) holds on
all of `B_q`; otherwise failure confines `(a, b)` to a strip of area `≤ 3E_q²/M_wed`, deleting at
most `3rE_q²/(qM_wed) ≤ e^{−44(ln ln N)²}|A₀|` points. -/
theorem card_not_CondI_le : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondI D t w).card : ℝ) ≤
      exp (-44 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := Params.latBoxPrim_card_ge_E.and (Params.stepI_num.and L13_le_card_latBoxPrim)
  refine H.mono fun P hP ⟨hE, ⟨hL, hnum⟩, hA0⟩ => ?_
  intro g₀ g₁ D hD
  have hA0' := hA0 g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hMw := Params.Mwed_ge hP hL
  have hl := hL.loglog
  have hJ := Params.J_le hP hL
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hMp : (0 : ℝ) < P.Mwed := lt_of_lt_of_le (by positivity) hMw
  have hM72 : 72 ≤ P.Mwed := by
    have h1 := add_one_le_exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2)
    have : (72 : ℝ) ≤ P.Mwed := by nlinarith
    exact_mod_cast this
  have hu : (0 : ℝ) < exp (44 * log (log (P.N : ℝ)) ^ 2) := exp_pos _
  have h8 := eight_thousand_le_exp hl
  have hMu : 2000 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤ P.Mwed := by
    have hexp : exp ((1 / 2) * log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) =
        exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) := by
      rw [← exp_add]; congr 1; ring
    calc 2000 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2)
        ≤ 2000 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) := by gcongr
      _ = (8000 * log (log (P.N : ℝ))) * exp (44 * log (log (P.N : ℝ)) ^ 2) / 4 := by ring
      _ ≤ exp ((1 / 2) * log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) / 4 := by
        gcongr
      _ = exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) / 4 := by rw [hexp]
      _ ≤ P.Mwed := hMw
  have hA2 : 2 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤
      ((P.latBoxPrim D.q D.rq).card : ℝ) :=
    calc 2 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2)
        ≤ 2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) := by gcongr
      _ ≤ L13 P.N 3.99 := hnum
      _ ≤ _ := hA0'
  have hE2 : (P.Efun D.q : ℝ) ^ 2 ≤ 110 * ((P.latBoxPrim D.q D.rq).card : ℝ) * D.q := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hq')] at hAE
    nlinarith
  have hcnt : ((((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondI D t w).card : ℕ) : ℝ) ≤
      D.r * (1 + 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed)) :=
    card_filter_exists_le (P.latBoxPrim D.q D.rq) D.r (fun t w => ¬ P.CondI D t w) _
      fun t => Params.condI_fail_card t hq hM72 (hast t).1 (hast t).2.2.1
  have hexpn : exp (-44 * P.llN ^ 2) = (exp (44 * log (log (P.N : ℝ)) ^ 2))⁻¹ := by
    rw [← exp_neg]; unfold Params.llN; congr 1; ring
  rw [hexpn]
  exact hcnt.trans (stepI_real hq' hMp hu hr0 hE2 hA2 hMu)

/-- **L3.6(4) step (`A_alg \ A⁰_clean`)** (PDF pp. 26–27): each prime `p` dividing some
`f ∈ S_bad` has `p ≠ q` and `p^{e_{H₀}(p)+1} > H₀ > E_q²/q`, so by (3.2) it deletes at most one
point per `(t, p)`: at most `r (log₂ N) |S_bad| ≤ L_N(1/3,1.50)` points (L3.6(1)). -/
theorem card_Aalg_sdiff_A0clean_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
      ((P.Aalg g₀ g₁ D \ P.A0clean g₀ g₁ D).card : ℝ) ≤ L13 P.N 1.50 := by
  classical
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  obtain ⟨N₁, h1⟩ := lemma_3_6_1 hC.largeSieve hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      (5 / log 2) * (log (P.N : ℝ) + 1) ^ 3 * L13 P.N 1.48 ≤ L13 P.N 1.50) (by
    filter_upwards [eventually_LargeN,
      eventually_polylog_mul_L13_le (5 / log 2) 3 (a := 1.48) (b := 1.50) (by norm_num)]
      with N hL hK P hPN _
    subst hPN; exact ⟨hL, hK⟩)
  refine ⟨max N₁ N₂, fun P hP hN g₀ g₁ D hD => ?_⟩
  obtain ⟨hL, hK⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, -, -, hrJ, -, hast, -⟩ := hD
  obtain ⟨hSbad, -, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hbase.1
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  -- `q` divides no element of `S_bad`
  have hqf : ∀ f ∈ P.Sbad, ¬ D.q ∣ f := by
    intro f hf hqf; apply hqexc
    simp only [Params.Qexc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, hqf⟩⟩
  -- `H₀ ≥ e^{4Λ̂}`
  have hH0 : exp (4 * (P.Λ13h : ℝ)) ≤ P.H0 := by
    have := (Params.expWin_bounds hP.H0_win).1
    have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) =
        exp (4 * (P.Λ13h : ℝ)) * exp (1 / 5 * (P.Λ13h : ℝ)) := by
      rw [← exp_add]; ring_nf
    have h2 : 4 ≤ exp (1 / 5 * (P.Λ13h : ℝ)) := by
      have : (3 : ℝ) ≤ 1 / 5 * (P.Λ13h : ℝ) := by linarith
      linarith [add_one_le_exp (1 / 5 * (P.Λ13h : ℝ))]
    have h3 : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
    nlinarith
  set bad := P.Aalg g₀ g₁ D \ P.A0clean g₀ g₁ D
  set T : Finset (ℕ × ℕ × ℕ) := Finset.range D.r ×ˢ
    (P.Sbad.biUnion fun f => f.primeFactors.image fun p => (f, p))
  have hpick : ∀ w ∈ bad, ∃ x ∈ T, ∃ t : Fin D.r, (t : ℕ) = x.1 ∧ ∃ e : ℕ, x.2.2.Prime ∧
      P.H0 < x.2.2 ^ e ∧ x.2.2 ^ e ∣ x.2.1 ∧ x.2.2 ^ e ∣ D.Δ' t w := by
    intro w hw
    obtain ⟨hwa, hwc⟩ := Finset.mem_sdiff.1 hw
    simp only [Params.A0clean, Finset.mem_filter, not_and, not_forall, not_not] at hwc
    obtain ⟨t, f, hf, p, e, hp, hH, hpf, hpd⟩ := hwc hwa
    have hf0 : f ≠ 0 := by rintro rfl; exact hqf 0 hf (dvd_zero _)
    refine ⟨(t, f, p), ?_, t, rfl, e, hp, hH, hpf, hpd⟩
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    have he : e ≠ 0 := by
      rintro rfl; rw [pow_zero] at hH
      have : (P.H0 : ℝ) < 1 := by exact_mod_cast hH
      linarith [one_le_exp (show (0 : ℝ) ≤ 4 * P.Λ13h by linarith)]
    exact ⟨t.2, f, hf, p, Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p he).trans hpf, hf0⟩, rfl⟩
  choose! φ hφT hφ using hpick
  have hinj : Set.InjOn φ (bad : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    obtain ⟨t, ht, e, hp, hH, hpf, hpd⟩ := hφ w hw
    obtain ⟨t', ht', e', -, hH', hpf', hpd'⟩ := hφ w' hw'
    rw [heq] at hp hH hpf hpd ht
    have htt : t = t' := Fin.ext (ht.trans ht'.symm)
    subst htt
    set p := (φ w').2.2
    -- the common modulus `m = p^{min(e,e')}`
    obtain ⟨k, hmH, hm, hm', hk⟩ : ∃ k : ℕ, P.H0 < p ^ k ∧ p ^ k ∣ D.Δ' t w ∧
        p ^ k ∣ D.Δ' t w' ∧ p ^ k ∣ (φ w').2.1 := by
      rcases le_total e e' with h | h
      · exact ⟨e, hH, hpd, (pow_dvd_pow p h).trans hpd', hpf⟩
      · exact ⟨e', hH', (pow_dvd_pow p h).trans hpd, hpd', hpf'⟩
    set m := p ^ k
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : (P.H0 : ℝ) < 1 := by simp only [m, pow_zero] at hmH; exact_mod_cast hmH
      linarith [one_le_exp (show (0 : ℝ) ≤ 4 * P.Λ13h by linarith)]
    have hfS : (φ w').2.1 ∈ P.Sbad := by
      have := hφT w' hw'
      simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_image] at this
      obtain ⟨-, f, hf, p', -, hpe⟩ := this
      rw [← hpe]; exact hf
    have hmq : Nat.Coprime m D.q := by
      refine Nat.Coprime.pow_left k ((Nat.coprime_primes hp hqp).2 fun hpq => ?_)
      exact hqf _ hfS (hpq ▸ (dvd_pow_self p hk0).trans hk)
    have hΔ : ∀ v, m ∣ D.Δ' t v → (m : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
      intro v hv
      apply Int.natCast_dvd.2
      exact hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))
    have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
      (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
    have hwB := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw).1).1
    have hwB' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw').1).1
    exact Params.latBoxPrim_eq_of_dvd_isCoprime hwB hwB' hmq huv (hΔ w hm) (hΔ w' hm')
      (Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ (le_trans hH0 (by exact_mod_cast hmH.le)))
  -- counting
  have hcard : bad.card ≤ T.card :=
    Finset.card_le_card_of_injOn φ (fun w hw => hφT w hw) hinj
  have hT : (T.card : ℝ) ≤ D.r * (P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2)) := by
    have h1 : T.card ≤ D.r * ∑ f ∈ P.Sbad, f.primeFactors.card := by
      rw [Finset.card_product, Finset.card_range]
      refine Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun f _ => Finset.card_image_le))
    have h2 : (∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ)) ≤
        P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun f hf => Params.omega_Sbad_le hP hL f hf
    have h1' : (T.card : ℝ) ≤ D.r * ∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hJ := Params.J_le hP hL
  have hr : (D.r : ℝ) ≤ log P.N + 1 := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    have h2 : log (log (P.N : ℝ)) ≤ log P.N - 1 := log_le_sub_one_of_pos (by linarith [hL.logN])
    linarith
  have hb : (bad.card : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ P.Sbad.card := by positivity
  have hl0 : (0 : ℝ) ≤ log P.N + 1 := by linarith [hL.logN]
  have hq : (0 : ℝ) ≤ 5 * (log P.N + 1) ^ 2 / log 2 := by positivity
  calc (bad.card : ℝ) ≤ D.r * (P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2)) := hb.trans hT
    _ ≤ (log P.N + 1) * (L13 P.N 1.48 * (5 * (log P.N + 1) ^ 2 / log 2)) := by
        gcongr
    _ = (5 / log 2) * (log (P.N : ℝ) + 1) ^ 3 * L13 P.N 1.48 := by ring
    _ ≤ L13 P.N 1.50 := hK


/-- **L3.6(4) step (lower bound on `f''`)** (PDF p. 27): `f ∈ F_bad(y, u₀)` has
`f > y^{3/5} ≥ (B^{0.99})^{3/5}`, so `f'' ≥ f/3 ≥ L_N(1/3,10.6)`. -/
theorem L13_le_fpp : EvParams fun P =>
    ∀ f ∈ P.Sbad, L13 P.N 10.6 ≤ Params.fpp f := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Lambda13_ge 1000,
    eventually_const_mul_L13_le 4 (a := 10.6) (b := 10.62) (by norm_num),
    eventually_const_mul_L13_le 2 (a := 17.9) (b := 17.95) (by norm_num),
    eventually_const_mul_L13_le (2 * exp 18) (a := 17.95) (b := 18) (by norm_num)]
    with N hΛ h3 h2 h18 P hPN hP f hf
  subst hPN
  simp only [Params.Sbad, Finset.mem_biUnion, Finset.mem_filter, Fbad, Finset.mem_Ioc] at hf
  obtain ⟨k, -, ℓ, -, u₀, ⟨-, hadm⟩, ⟨hlo, -⟩, -⟩ := hf
  set y := P.ygrid k ℓ
  have hBy : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y := hadm.1
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  have hΛh := abs_le.1 hP.Λ13h_near
  obtain ⟨hB1, -⟩ := Params.expWin_bounds hP.B_win
  have hL : ∀ c, L13 P.N c = exp (c * Λ) := fun c => rfl
  have hB : L13 P.N 17.9 ≤ P.B := by
    have e1 : exp 18 * (exp (18 * (P.Λ13h : ℝ))) ≥ L13 P.N 18 := by
      rw [hL, ← exp_add, ge_iff_le, exp_le_exp]; linarith
    have e2 : 1 ≤ L13 P.N 17.9 := one_le_exp (by positivity)
    have he : 0 < exp (18 : ℝ) := exp_pos _
    have e3 : 2 * L13 P.N 17.95 ≤ exp (18 * (P.Λ13h : ℝ)) := by
      have := h18.trans e1.le
      rw [mul_comm 2 (exp 18), mul_assoc] at this
      exact le_of_mul_le_mul_left this he
    linarith
  have hL0 : 0 ≤ L13 P.N 17.9 := (exp_pos _).le
  have hy : L13 P.N 10.62 ≤ (y : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : L13 P.N 17.9 ^ (0.99 : ℝ) ≤ y :=
      (rpow_le_rpow hL0 hB (by norm_num)).trans hBy
    have h2' : (L13 P.N 17.9 ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) ≤ (y : ℝ) ^ ((3 : ℝ) / 5) :=
      rpow_le_rpow (by positivity) h1 (by norm_num)
    refine le_trans ?_ h2'
    rw [hL, hL, ← exp_mul, ← exp_mul, exp_le_exp]
    nlinarith
  have hf1 : (y : ℝ) ^ ((3 : ℝ) / 5) < f := by
    have := Nat.lt_floor_add_one ((y : ℝ) ^ ((3 : ℝ) / 5))
    have h' : ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ + 1 : ℕ) : ℝ) ≤ f := by exact_mod_cast hlo
    push_cast at h'; linarith
  have hfpp : (f : ℝ) ≤ 3 * Params.fpp f + 2 := by
    have hg : Nat.gcd f 3 ≤ 3 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)
    have h1 : f / 3 ≤ Params.fpp f := by
      unfold Params.fpp
      rcases Nat.eq_zero_or_pos (Nat.gcd f 3) with h0 | h0
      · rw [Nat.gcd_eq_zero_iff] at h0; omega
      exact Nat.div_le_div_left hg h0
    have h2 : f ≤ 3 * (f / 3) + 2 := by omega
    have : f ≤ 3 * Params.fpp f + 2 := by omega
    exact_mod_cast this
  have hL2 : 2 ≤ L13 P.N 10.6 := by
    rw [hL]; linarith [add_one_le_exp (10.6 * Λ)]
  linarith


/-- Part of the L3.6(4) numerics: `H₀ K₀^r E_gcd^r L_N(1/3, 4.01) < L_N(1/3, 10.6)`. -/
theorem H0_K0_Egcd_prod_lt_L13 {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hcube : 165 * (log (log (P.N : ℝ)) + 2) ^ 3 * ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 1)
      ≤ Lambda13 P.N)
    (hK : 6 * exp 6.2 * L13 P.N 9.21 ≤ L13 P.N 10.6) :
    ∀ r ≤ (P.J + 1) / 2,
      (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 < L13 P.N 10.6 := by
  intro r hr
  have hJ := Params.J_le hP hL
  have hΛh := abs_le.1 hP.Λ13h_near
  have hL2 := abs_le.1 hP.L2h_near
  have hL1 := abs_le.1 hP.L1h_near
  have hLq := abs_le.1 hP.L1qh_err
  have hlogN := hL.logN
  have hloglog := hL.loglog
  have hlam := hL.lam
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hK0 := (Params.expWin_bounds hP.K0_win).2
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  set x := log (log (P.N : ℝ)) with hx
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  set E := (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) with hEdef
  have hx0 : 0 ≤ x := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hr' : (r : ℝ) ≤ x + 2 := by
    have : 2 * r ≤ P.J + 1 := by omega
    have : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast this
    linarith
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ E :=
    rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) := one_le_rpow (by linarith) (by norm_num)
  have hH' : (P.H0 : ℝ) ≤ exp (21 / 5 * Λ + 6.2) := by
    refine hH.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hK0' : (P.K0 : ℝ) ≤ exp (160 * (x + 1) ^ 2 + 2) := by
    refine hK0.trans ((two_exp_add_one_le (by positivity)).trans (exp_le_exp.2 ?_))
    have : (P.L2h : ℝ) ^ 2 ≤ (x + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hEg' : (P.Egcd : ℝ) ≤ exp (E + 3) := by
    refine hEg.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hb : 160 * (x + 1) ^ 2 + E + 5 ≤ 165 * (x + 2) ^ 2 * (E + 1) := by
    nlinarith only [mul_nonneg (sq_nonneg (x + 2)) hE0, sq_nonneg x, hx0,
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (x + 2) ^ 2 by nlinarith only [hx0]) hE0]
  have hb0 : 0 ≤ 160 * (x + 1) ^ 2 + E + 5 := by positivity
  have hexp : (r : ℝ) * (160 * (x + 1) ^ 2 + E + 5) ≤ Λ :=
    calc (r : ℝ) * (160 * (x + 1) ^ 2 + E + 5)
        ≤ (x + 2) * (165 * (x + 2) ^ 2 * (E + 1)) := mul_le_mul hr' hb hb0 (by linarith)
      _ = 165 * (x + 2) ^ 3 * (E + 1) := by ring
      _ ≤ Λ := hcube
  have hprod : (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r ≤ exp Λ := by
    rw [← mul_pow]
    calc ((P.K0 : ℝ) * P.Egcd) ^ r ≤ (exp (160 * (x + 1) ^ 2 + 2) * exp (E + 3)) ^ r :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul hK0' hEg' (by positivity)
            (by positivity)) r
      _ = exp (r * (160 * (x + 1) ^ 2 + E + 5)) := by
          rw [← exp_add, ← exp_nat_mul]; ring_nf
      _ ≤ exp Λ := exp_le_exp.2 hexp
  have hpos : 0 < exp (6.2 : ℝ) * L13 P.N 9.21 := by unfold L13; positivity
  have hL401 : 0 ≤ L13 P.N 4.01 := by unfold L13; positivity
  have hmain : (P.H0 : ℝ) * ((P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r) * L13 P.N 4.01 ≤
      exp (21 / 5 * Λ + 6.2) * exp Λ * L13 P.N 4.01 := by
    apply mul_le_mul_of_nonneg_right _ hL401
    exact mul_le_mul hH' hprod (by positivity) (by positivity)
  have heq : exp (21 / 5 * Λ + 6.2) * exp Λ * L13 P.N 4.01 = exp (6.2 : ℝ) * L13 P.N 9.21 := by
    unfold L13; rw [← exp_add, ← exp_add, ← exp_add, hΛdef]; ring_nf
  rw [show (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 =
    (P.H0 : ℝ) * ((P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r) * L13 P.N 4.01 by ring]
  linarith

/-- **L3.6(4) step (numerics)**. -/
theorem cleanSet_numeric : EvParams fun P =>
    (∀ r ≤ (P.J + 1) / 2,
      (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 < L13 P.N 10.6) ∧
    log P.N / log 2 + L13 P.N 1.50 ≤ exp (-36 * P.llN ^ 2) * L13 P.N 3.99 ∧
    exp (-44 * P.llN ^ 2) + exp (-78 * P.llN ^ 2) + exp (-38 * P.llN ^ 2) +
      exp (-36 * P.llN ^ 2) ≤ exp (-35 * P.llN ^ 2) ∧
    4 * L13 P.N 1.50 ≤ (exp (-34 * P.llN ^ 2) - exp (-35 * P.llN ^ 2)) * L13 P.N 3.99 ∧
    exp (-35 * P.llN ^ 2) ≤ 1 / 2 ∧ L13 P.N (-0.14) ≤ 1 / 2 ∧
    1 + 8 * L13 P.N 1.50 < L13 P.N 3.99 / 4 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num),
    eventually_const_mul_L13_le (6 * exp 6.2) (a := 9.21) (b := 10.6) (by norm_num),
    eventually_L13_le_exp_loglog_mul 36 (a := 3.5) (b := 3.99) (by norm_num),
    eventually_L13_le_exp_loglog_mul 34 (a := 3.5) (b := 3.99) (by norm_num),
    polylog_le_L13 (1 / log 2) 1 (δ := 1.50) (by norm_num),
    eventually_const_mul_L13_le 8 (a := 1.50) (b := 3.5) (by norm_num),
    eventually_const_mul_L13_le 40 (a := 1.50) (b := 3.99) (by norm_num),
    eventually_const_mul_exp_loglog_le 4 (a := 36) (b := 35) (by norm_num),
    eventually_const_mul_exp_loglog_le 2 (a := 35) (b := 34) (by norm_num),
    eventually_exp_loglog_le (a := 35) (η := 1 / 2) (by norm_num) (by norm_num),
    eventually_polylog_L13_le 1 0 (ε := 0.14) (η := 1 / 2) (by norm_num) (by norm_num)]
    with N hL hcube hK h36 h34 hlog h8 h40 h4e h2e h5 h6 P hPN hP
  subst hPN
  have hLam0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hloglog := hL.loglog
  set x := log (log (P.N : ℝ)) with hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hL15 : 1 ≤ L13 P.N 1.50 := one_le_exp (mul_nonneg (by norm_num) hLam0)
  unfold Params.llN
  refine ⟨?_, ?_, ?_, ?_, h5, by simpa using h6, ?_⟩
  · exact H0_K0_Egcd_prod_lt_L13 hP hL hcube hK
  · have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have : log (P.N : ℝ) / log 2 ≤ L13 P.N 1.50 := by
      refine le_trans ?_ (hlog : _ ≤ L13 P.N 1.50)
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
    linarith
  · have e1 : exp (-44 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    have e2 : exp (-78 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    have e3 : exp (-38 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    linarith
  · have h0 : 0 ≤ L13 P.N 3.99 := (exp_pos _).le
    have : exp (-34 * x ^ 2) * L13 P.N 3.99 ≤
        2 * ((exp (-34 * x ^ 2) - exp (-35 * x ^ 2)) * L13 P.N 3.99) := by
      nlinarith [mul_le_mul_of_nonneg_right h2e h0]
    linarith
  · linarith


end IntegerFactorization
