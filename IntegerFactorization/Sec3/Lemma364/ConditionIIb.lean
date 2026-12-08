module

public import IntegerFactorization.Sec3.Lemma364.ConditionII

@[expose] public section

namespace IntegerFactorization

open Real

open Classical in
/-- **L3.6(4) step (ii), one index `t`** (PDF p. 27): for `Y ∈ {y*_t, R_anc}`,
large prime factors and high prime powers delete `≤ e^{−150(ln ln N)²}|A₀|` points each; on the
remaining points obeying (iii′), the product of the small primes of `Y` dividing `Δ'_t(a)` is
bounded (Rankin's trick in place of the paper's `m`-th moment). -/
theorem condII_fail_card_le : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r,
      (((P.latBoxPrim D.q D.rq).filter fun w =>
          (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card : ℝ) ≤
        4 * exp (-39 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := Params.latBoxPrim_card_ge.and (Params.latBoxPrim_card_ge_E.and
    (condII_numeric.and Params.evLargeN))
  refine H.mono fun P hP ⟨hge, hE, ⟨hK3, hKth1, hW1, hnum⟩, hL⟩ => ?_
  intro g₀ g₁ D hD t
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, hinj, hast, hy⟩ := hD
  have hq0 : 0 < D.q := hqp.pos
  have hge' := hge D.q D.rq hqp hBq hqQ hrq hns
  have hE' := hE D.q D.rq hqp hBq hqQ hrq hns
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℤ × ℤ), A = P.latBoxPrim D.q D.rq := ⟨_, rfl⟩
  rw [← hA] at hge' hE' ⊢
  have hAsub : A ⊆ P.latBoxPrim D.q D.rq := by subst hA; exact Finset.Subset.refl _
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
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
  have hspec : ∀ p, p.Prime → p ^ P.eH0 p ≤ P.H0 := by
    intro p hp
    have := Nat.findGreatest_spec (P := fun e => p ^ e ≤ P.H0) (Nat.zero_le P.H0)
      (by rw [pow_zero]; exact hH01)
    exact this
  have hbigH : ∀ p, p.Prime →
      5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q * p ^ (P.eH0 p + 1) : ℕ) := by
    intro p hp
    have hlt : P.H0 < p ^ (P.eH0 p + 1) := by
      by_contra hle
      push Not at hle
      have h1 : P.eH0 p + 1 ≤ P.H0 := le_trans (Nat.lt_pow_self hp.one_lt).le hle
      have h2 : P.eH0 p + 1 ≤ P.eH0 p := by
        show P.eH0 p + 1 ≤ Nat.findGreatest (fun e => p ^ e ≤ P.H0) P.H0
        exact Nat.le_findGreatest h1 hle
      omega
    exact Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ (m := p ^ (P.eH0 p + 1))
      (le_trans hH0 (by exact_mod_cast hlt.le))
  -- geometry of `Δ'_t`
  have hΔne : ∀ w ∈ A, D.Δ t w ≠ 0 := by
    intro w hw
    rw [hA] at hw
    exact Params.Delta_ne_zero hw t (hast t).1 (hast t).2.2.1 (hast t).2.2.2.2.1
      (hast t).2.2.2.2.2
  have hΔ'ne : ∀ w ∈ A, D.Δ' t w ≠ 0 := fun w hw =>
    (Nat.ordCompl_pos D.q (hΔne w hw)).ne'
  have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
    (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
  have hdv : ∀ (s : ℕ) (v : ℤ × ℤ), s ∣ D.Δ' t v →
      (s : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
    intro s v hv
    exact Int.natCast_dvd.2 (hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)))
  have H3 : ∀ w ∈ A, ¬ D.q ∣ D.Δ' t w := fun w hw => Nat.not_dvd_ordCompl hqp (hΔne w hw)
  have H1 : ∀ s : ℕ, Nat.Coprime s D.q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ D.Δ' t w → s ∣ D.Δ' t w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
    intro s _ w _ w' _ h h'
    exact cross_dvd_of_line huv (hdv s w h) (hdv s w' h')
  have H2 : ∀ s : ℕ, Nat.Coprime s D.q → 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q * s : ℕ) →
      ∀ w ∈ A, ∀ w' ∈ A, s ∣ D.Δ' t w → s ∣ D.Δ' t w' → w = w' := by
    intro s hs hbig w hw w' hw' h h'
    rw [hA] at hw hw'
    exact Params.latBoxPrim_eq_of_dvd_isCoprime hw hw' hs huv (hdv s w h) (hdv s w' h') hbig
  -- the bounds `ω(Y) ≤ W`
  obtain ⟨Kth, hKth⟩ : ∃ Kth, Kth = P.Egcd / P.K0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ⌈(log (P.N : ℝ)) ^ 2⌉₊ := ⟨_, rfl⟩
  rw [← hKth] at hKth1
  rw [← hW] at hW1
  have hlogN := hL.logN
  have hWge : (log (P.N : ℝ)) ^ 2 ≤ W := by rw [hW]; exact Nat.le_ceil _
  have hy1 := hy t
  have hRanc0 : D.Ranc ≠ 0 := Params.Ranc_ne_zero D hinj
    (fun t => ⟨(hast t).1, (hast t).2.2.1, (hast t).2.2.2.2.1⟩)
  have hWy : (D.ystar t).primeFactors.card ≤ W := by
    have h1 := omega_le_two_log (n := D.ystar t) (N := P.N ^ 2) hy1.1 hy1.2
    push_cast at h1
    rw [Real.log_pow] at h1
    have h2 : ((D.ystar t).primeFactors.card : ℝ) ≤ W := by
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ log (P.N : ℝ) by linarith)
        (show (0 : ℝ) ≤ log (P.N : ℝ) by linarith)]
    exact_mod_cast h2
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have hJ := Params.J_le hP hL
    have hl := hL.loglog
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hWR : D.Ranc.primeFactors.card ≤ W := by
    have hRle := D.Ranc_le P.N (fun t => ⟨(hast t).1, (hast t).2.1, (hast t).2.2.1,
      (hast t).2.2.2.1⟩)
    have h1 := omega_le_two_log (n := D.Ranc) (N := (P.N ^ 2) ^ (D.r * D.r))
      (Nat.pos_of_ne_zero hRanc0) hRle
    push_cast at h1
    rw [Real.log_pow, Real.log_pow] at h1
    have hl := hL.loglog
    -- `4 r² ≤ ln N`
    have h4 : 4 * (D.r : ℝ) ^ 2 ≤ log (P.N : ℝ) := by
      have hx : 0 < log (log (P.N : ℝ)) := by linarith
      have h3 := Real.pow_div_factorial_le_exp _ hx.le 3
      rw [Real.exp_log (by linarith)] at h3
      have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
      have hr2 : (D.r : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      norm_num [Nat.factorial] at h3
      nlinarith [mul_nonneg (sq_nonneg (log (log (P.N : ℝ))))
        (show (0 : ℝ) ≤ log (log (P.N : ℝ)) - 24 by linarith)]
    have h2 : (D.Ranc.primeFactors.card : ℝ) ≤ W := by
      push_cast at h1
      have hr2 : (0 : ℝ) ≤ (D.r : ℝ) * D.r := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ log (P.N : ℝ) by linarith)]
    exact_mod_cast h2
  -- the six exceptional sets
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.ystar t ∧ P.K0 < p ∧ p ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.ystar t ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      Kth < ∏ p ∈ ((Finset.range (P.K0 + 1)).filter
        fun p => p.Prime ∧ p ∣ D.ystar t).filter (fun p => p ∣ D.Δ' t w), p := ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.Ranc ∧ P.K0 < p ∧ p ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.Ranc ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S6, hS6⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      Kth < ∏ p ∈ ((Finset.range (P.K0 + 1)).filter
        fun p => p.Prime ∧ p ∣ D.Ranc).filter (fun p => p ∣ D.Δ' t w), p := ⟨_, rfl⟩
  have hsub : (A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    intro w hw
    obtain ⟨hwA, hIIIall, hnII⟩ := Finset.mem_filter.1 hw
    by_contra hnot
    simp only [hS1, hS2, hS3, hS4, hS5, hS6, Finset.mem_union, Finset.mem_filter,
      not_or] at hnot
    obtain ⟨⟨⟨⟨⟨h1y, h2y⟩, h3y⟩, h1r⟩, h2r⟩, h3r⟩ := hnot
    have hIIIt : P.CondIII D t w := hIIIall t
    have hcons : ∀ Y : ℕ, (¬ ∃ p, p.Prime ∧ p ∣ Y ∧ P.K0 < p ∧ p ∣ D.Δ' t w) →
        (¬ ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w) →
        ∏ p ∈ ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ Y).filter
          (fun p => p ∣ D.Δ' t w), p ≤ Kth →
        Nat.gcd (D.Δ' t w) Y ≤ P.K0 * Kth ∧
          ∏ p ∈ (Nat.gcd (D.Δ' t w) Y).primeFactors, p ≤ Kth := by
      intro Y hE1 hE2 hM
      refine condII_small_part (D.Δ' t w) Y P.K0 P.H0 Kth P.eH0 (hΔ'ne w hwA) hspec ?_ ?_
        hIIIt hM
      · intro p hp hpY hpn
        by_contra hlt
        push Not at hlt
        exact hE1 ⟨p, hp, hpY, hlt, hpn⟩
      · intro p hp hpY hpK hdvd
        exact hE2 ⟨p, hp, hpY, hpK, hdvd⟩
    obtain ⟨g1, -⟩ := hcons (D.ystar t) (fun h => h1y ⟨hwA, h⟩) (fun h => h2y ⟨hwA, h⟩)
      (not_lt.1 (fun h => h3y ⟨hwA, h⟩))
    obtain ⟨-, g2⟩ := hcons D.Ranc (fun h => h1r ⟨hwA, h⟩) (fun h => h2r ⟨hwA, h⟩)
      (not_lt.1 (fun h => h3r ⟨hwA, h⟩))
    have hKE : P.K0 * Kth ≤ P.Egcd := by rw [hKth]; exact Nat.mul_div_le _ _
    have hK0pos : 0 < P.K0 := by omega
    apply hnII
    unfold Params.CondII
    exact ⟨g1.trans hKE, g2.trans ((Nat.le_mul_of_pos_left Kth hK0pos).trans hKE)⟩
  -- counting
  have hcardle := Finset.card_le_card hsub
  have a1 := Finset.card_union_le S1 S2
  have a2 := Finset.card_union_le (S1 ∪ S2) S3
  have a3 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
  have a4 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
  have a5 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
  have hcard6nat : (A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card ≤
      S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by omega
  have hcard6 : ((A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card : ℝ) ≤
      (S1.card : ℝ) + S2.card + S3.card + S4.card + S5.card + S6.card := by
    exact_mod_cast hcard6nat
  -- the numerics
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq0
  have hAE := Eq_div_q_le hq' hE'
  obtain ⟨hn1, hn2, hn3⟩ := hnum (A.card : ℝ) ((P.Efun D.q : ℝ) ^ 2 / D.q) hge'
    (by positivity) hAE
  have hK0r : (0 : ℝ) < P.K0 := by exact_mod_cast (by omega : 0 < P.K0)
  have hconv : 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * P.K0 : ℕ) : ℝ) =
      5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0 := by
    push_cast
    field_simp
  have hPYsub : ∀ Y : ℕ, Y ≠ 0 → (((Finset.range (P.K0 + 1)).filter
      fun p => p.Prime ∧ p ∣ Y)).card ≤ Y.primeFactors.card := by
    intro Y hY
    apply Finset.card_le_card
    intro p hp
    obtain ⟨-, hp2, hp3⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hp2, hp3, hY⟩
  have hy0 : D.ystar t ≠ 0 := by have := hy1.1; omega
  -- `ystar`
  have e1y := condII_E1 hqp A hAsub (fun w => D.Δ' t w) H1 H3 (D.ystar t) P.K0 W hy0
    (by omega) hWy
  have e2y := condII_E2 (rq := D.rq) hqp A (fun w => D.Δ' t w) H2 H3 (D.ystar t) P.K0 P.eH0 hbigH
  have e3y := condII_E3 hqp A hAsub (fun w => D.Δ' t w) H1 H3 P.K0 Kth W hK3 hKth1 hW1
    ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ D.ystar t)
    (fun p hp => (Finset.mem_filter.1 hp).2.1)
    (fun p hp => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1))
    ((hPYsub _ hy0).trans hWy)
  -- `Ranc`
  have e1r := condII_E1 hqp A hAsub (fun w => D.Δ' t w) H1 H3 D.Ranc P.K0 W hRanc0
    (by omega) hWR
  have e2r := condII_E2 (rq := D.rq) hqp A (fun w => D.Δ' t w) H2 H3 D.Ranc P.K0 P.eH0 hbigH
  have e3r := condII_E3 hqp A hAsub (fun w => D.Δ' t w) H1 H3 P.K0 Kth W hK3 hKth1 hW1
    ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ D.Ranc)
    (fun p hp => (Finset.mem_filter.1 hp).2.1)
    (fun p hp => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1))
    ((hPYsub _ hRanc0).trans hWR)
  rw [hconv] at e1y e1r
  have e1y' : (S1.card : ℝ) ≤ (W : ℝ) * (1 + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0) := by
    rw [hS1]; exact e1y
  have e1r' : (S4.card : ℝ) ≤ (W : ℝ) * (1 + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0) := by
    rw [hS4]; exact e1r
  have e2y' : (S2.card : ℝ) ≤ (P.K0 : ℝ) + 1 := by rw [hS2]; exact_mod_cast e2y
  have e2r' : (S5.card : ℝ) ≤ (P.K0 : ℝ) + 1 := by rw [hS5]; exact_mod_cast e2r
  have hmul : 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / D.q = 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) :=
    mul_div_assoc _ _ _
  have e3y' : (S3.card : ℝ) ≤ ((Kth * P.K0 : ℕ) : ℝ) + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) *
      ((Kth : ℝ) ^ (-(1 / log (P.K0 : ℝ))) * exp (exp 1 * (log (W : ℝ) + 2))) := by
    rw [hS3, ← hmul]; exact e3y
  have e3r' : (S6.card : ℝ) ≤ ((Kth * P.K0 : ℕ) : ℝ) + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) *
      ((Kth : ℝ) ^ (-(1 / log (P.K0 : ℝ))) * exp (exp 1 * (log (W : ℝ) + 2))) := by
    rw [hS6, ← hmul]; exact e3r
  rw [hKth] at e3y' e3r'
  rw [hW] at e1y' e1r' e3y' e3r'
  have hε : (0 : ℝ) ≤ exp (-39 * P.llN ^ 2) * (A.card : ℝ) := by positivity
  linarith [hn1, hn2, hn3]
open Classical in
/-- **L3.6(4) step (condition (ii))** (PDF p. 27): for `Y ∈ {y*_t, R_anc}`, large
prime factors and high prime powers delete `≤ e^{−150(ln ln N)²}|A₀|` points each; on the
remaining points obeying (iii′), Rankin's trick (in place of the paper's `m`-th moment of
`S(a) = ∑_{p ∈ P_Y, p ∣ Δ_t(a)} ln p`) bounds the product of small primes dividing `Δ_t(a)`
and deletes `≤ e^{−39(ln ln N)²}|A₀|` more. Summed over the `2r` choices of `(t, Y)`. -/
theorem card_not_CondII_le : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w =>
        (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w).card : ℝ) ≤
      exp (-38 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := condII_fail_card_le.and Params.evLargeN
  refine H.mono fun P hP ⟨hc, hL⟩ => ?_
  intro g₀ g₁ D hD
  have hc' := hc g₀ g₁ D hD
  have hrJ := hD.2.2.2.2.2.2.2.1
  have hJ := Params.J_le hP hL
  have hl := hL.loglog
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hcnt := card_filter_guard_exists_le (P.latBoxPrim D.q D.rq) D.r
    (fun w => ∀ t, P.CondIII D t w) (fun t w => ¬ P.CondII D t w) _ hc'
  have h8 := eight_thousand_le_exp hl
  have hx2 : (1 / 2) * log (log (P.N : ℝ)) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := by
    linarith only [sq_nonneg (log (log (P.N : ℝ)))]
  have h4r : 4 * (D.r : ℝ) ≤ exp (log (log (P.N : ℝ)) ^ 2) := by
    have := exp_le_exp.2 hx2
    linarith
  have hA : (0 : ℝ) ≤ (P.latBoxPrim D.q D.rq).card := Nat.cast_nonneg _
  have he : exp (-38 * P.llN ^ 2) =
      exp (log (log (P.N : ℝ)) ^ 2) * exp (-39 * P.llN ^ 2) := by
    rw [← exp_add]; unfold Params.llN; congr 1; ring
  refine hcnt.trans ?_
  rw [he]
  have h39 : 0 ≤ exp (-39 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card :=
    mul_nonneg (exp_pos _).le hA
  nlinarith [mul_le_mul_of_nonneg_right h4r h39]

/-- `gcd(n, ∏ x_i) ∣ ∏ gcd(n, x_i)`. -/
theorem gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (n : ℕ) (x : ι → ℕ) :
    Nat.gcd n (∏ i ∈ s, x i) ∣ ∏ i ∈ s, Nat.gcd n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd n (x a) (∏ i ∈ s, x i)).trans (mul_dvd_mul_left _ ih)

/-- Two indices `t₁ < t₂` with a prime `p` dividing both `Δ_{t₁}(a)` and `Δ_{t₂}(a)` for a
primitive `a`: `p ∣ b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}`, hence `p ∣ R_anc`
(PDF p. 27). -/
theorem AncestorData.dvd_Ranc_aux (D : AncestorData) {w : ℤ × ℤ} (hw : Int.gcd w.1 w.2 = 1)
    {t₁ t₂ : Fin D.r} (hlt : t₁ < t₂) {p : ℕ} (hp : p.Prime)
    (h₁ : p ∣ D.Δ t₁ w) (h₂ : p ∣ D.Δ t₂ w) : p ∣ D.Ranc := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h₁' : p ∣ ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2).natAbs := h₁
  have h₂' : p ∣ ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2).natAbs := h₂
  have d1 : (p : ℤ) ∣ (D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2 := Int.natCast_dvd.2 h₁'
  have d2 : (p : ℤ) ∣ (D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2 := Int.natCast_dvd.2 h₂'
  have hX : (p : ℤ) ∣
      (D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2 := by
    by_contra hX
    have e1 : (p : ℤ) ∣ w.1 *
        ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) := by
      have : w.1 * ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) =
          (D.astar t₂).1 * ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2) -
            (D.astar t₁).1 * ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
    have e2 : (p : ℤ) ∣ w.2 *
        ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) := by
      have : w.2 * ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) =
          (D.astar t₂).2 * ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2) -
            (D.astar t₁).2 * ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
    have a1 : (p : ℤ) ∣ w.1 := (hpz.dvd_or_dvd e1).resolve_right hX
    have a2 : (p : ℤ) ∣ w.2 := (hpz.dvd_or_dvd e2).resolve_right hX
    exact hpz.not_isUnit ((Int.isCoprime_iff_gcd_eq_one.2 hw).isUnit_of_dvd' a1 a2)
  have hX' : p ∣ ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs := Int.natCast_dvd.1 hX
  have hmem : (if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ∣ D.Ranc := by
    unfold AncestorData.Ranc
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t₁))
    exact Finset.dvd_prod_of_mem (fun t₂ => if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) (Finset.mem_univ t₂)
  rw [ite_eq_left hlt] at hmem
  exact hX'.trans hmem

/-- Pure number theory behind classes (a)–(c) of the `f♭ ≤ H₀` argument (PDF pp. 27–28):
if `F ≠ 0`, every prime power dividing `F` and some `Δ'_t` is `≤ H₀`, (iii′) and (ii) hold for
every `Δ'_t`, and a prime dividing two of the `Δ'_t` divides `R`, then
`∏_t gcd(F, Δ'_t) ≤ F♭ K₀^r E_gcd^r`. -/
theorem prod_gcd_le_core {r : ℕ} (F : ℕ) (hF : F ≠ 0) (Δ : Fin r → ℕ) (hΔ : ∀ t, Δ t ≠ 0)
    (H0 K0 Egcd R : ℕ) (eH : ℕ → ℕ)
    (hpow : ∀ t p e, p.Prime → p ^ e ∣ F → p ^ e ∣ Δ t → p ^ e ≤ H0)
    (heH : ∀ p e, p.Prime → p ^ e ≤ H0 → e ≤ eH p)
    (hIII : ∀ t, ∏ p ∈ (Δ t).primeFactors.filter
        (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ (Δ t).factorization p),
        p ^ min ((Δ t).factorization p) (eH p) ≤ K0)
    (hII : ∀ t, ∏ p ∈ (Nat.gcd (Δ t) R).primeFactors, p ≤ Egcd)
    (hR : ∀ t₁ t₂ p, t₁ ≠ t₂ → p.Prime → p ∣ Δ t₁ → p ∣ Δ t₂ → p ∣ R) :
    ∏ t, Nat.gcd F (Δ t) ≤
      (∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1))) *
        K0 ^ r * Egcd ^ r := by
  classical
  have hFpos : 0 < F := Nat.pos_of_ne_zero hF
  obtain ⟨g, hg⟩ : ∃ g : Fin r → ℕ, ∀ t, g t = Nat.gcd F (Δ t) := ⟨_, fun _ => rfl⟩
  have hprodg : ∏ t, Nat.gcd F (Δ t) = ∏ t, g t :=
    Finset.prod_congr rfl fun t _ => (hg t).symm
  rw [hprodg]
  have hg0 : ∀ t, g t ≠ 0 := fun t => by
    rw [hg]; exact (Nat.gcd_pos_of_pos_left _ hFpos).ne'
  have hgF : ∀ t, g t ∣ F := fun t => by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgΔ : ∀ t, g t ∣ Δ t := fun t => by rw [hg]; exact Nat.gcd_dvd_right _ _
  -- facts about a prime factor of `g t`
  have hpf : ∀ t p, p ∈ (g t).primeFactors →
      p.Prime ∧ p ∣ g t ∧ 1 ≤ (g t).factorization p ∧ p ^ (g t).factorization p ≤ H0 ∧
        (g t).factorization p ≤ (Δ t).factorization p := by
    intro t p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    have h1 : 0 < (g t).factorization p := hpp.factorization_pos_of_dvd (hg0 t) hpd
    have hd : p ^ (g t).factorization p ∣ g t := Nat.ordProj_dvd _ _
    refine ⟨hpp, hpd, h1, hpow t p _ hpp (hd.trans (hgF t)) (hd.trans (hgΔ t)), ?_⟩
    exact (hpp.pow_dvd_iff_le_factorization (hΔ t)).1 (hd.trans (hgΔ t))
  obtain ⟨SA, hSA⟩ : ∃ SA : Fin r → Finset ℕ, ∀ t, SA t =
      (g t).primeFactors.filter (fun p => 2 ≤ (g t).factorization p) := ⟨_, fun _ => rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ SB : Fin r → Finset ℕ, ∀ t, SB t =
      (g t).primeFactors.filter (fun p => (g t).factorization p = 1 ∧
        ∃ t', t' ≠ t ∧ p ∣ Δ t') := ⟨_, fun _ => rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ SC : Fin r → Finset ℕ, ∀ t, SC t =
      (g t).primeFactors.filter (fun p => (g t).factorization p = 1 ∧
        ∀ t', t' ≠ t → ¬ p ∣ Δ t') := ⟨_, fun _ => rfl⟩
  -- the factorisation of `g t` into the three classes
  have hsplit : ∀ t, g t = (∏ p ∈ SA t, p ^ (g t).factorization p) *
      ((∏ p ∈ SB t, p ^ (g t).factorization p) * (∏ p ∈ SC t, p ^ (g t).factorization p)) := by
    intro t
    have h0 := Nat.prod_primeFactors_pow_factorization (hg0 t)
    have hpt : ∀ p ∈ (g t).primeFactors, p ^ (g t).factorization p =
        (if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1) *
        ((if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
            p ^ (g t).factorization p else 1) *
          (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
            p ^ (g t).factorization p else 1)) := by
      intro p hp
      obtain ⟨-, -, h1, -, -⟩ := hpf t p hp
      by_cases h2 : 2 ≤ (g t).factorization p
      · have h3 : (g t).factorization p ≠ 1 := by omega
        have e1 : ¬ ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') := fun h => h3 h.1
        have e2 : ¬ ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') :=
          fun h => h3 h.1
        rw [ite_eq_left h2, ite_eq_right e1, ite_eq_right e2]; simp
      · have h3 : (g t).factorization p = 1 := by omega
        rw [ite_eq_right h2]
        by_cases hex : ∃ t', t' ≠ t ∧ p ∣ Δ t'
        · have hnc : ¬ ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') := by
            intro h; obtain ⟨t', h4, h5⟩ := hex; exact h.2 t' h4 h5
          rw [ite_eq_left ⟨h3, hex⟩, ite_eq_right hnc]; simp
        · have hc : ∀ t', t' ≠ t → ¬ p ∣ Δ t' := by
            intro t' h4 h5; exact hex ⟨t', h4, h5⟩
          have hnb : ¬ ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') :=
            fun h => hex h.2
          rw [ite_eq_right hnb, ite_eq_left ⟨h3, hc⟩]; simp
    calc g t = ∏ p ∈ (g t).primeFactors, p ^ (g t).factorization p := h0
      _ = ∏ p ∈ (g t).primeFactors,
          ((if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1) *
          ((if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
              p ^ (g t).factorization p else 1) *
            (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
              p ^ (g t).factorization p else 1))) := Finset.prod_congr rfl hpt
      _ = (∏ p ∈ (g t).primeFactors,
            (if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1)) *
          ((∏ p ∈ (g t).primeFactors,
            (if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
              p ^ (g t).factorization p else 1)) *
          (∏ p ∈ (g t).primeFactors,
            (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
              p ^ (g t).factorization p else 1))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = _ := by
        rw [hSA t, hSB t, hSC t, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter]
  -- class (a): at most `K₀` per index
  have hAle : ∀ t, ∏ p ∈ SA t, p ^ (g t).factorization p ≤ K0 := by
    intro t
    refine le_trans (Nat.le_of_dvd ?_ ?_) (hIII t)
    · exact Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _
    · have h1 : ∏ p ∈ SA t, p ^ (g t).factorization p ∣
          ∏ p ∈ SA t, p ^ min ((Δ t).factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        rw [hSA] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, -, -, hle, hle2⟩ := hpf t p hp1
        exact pow_dvd_pow p (le_min hle2 (heH p _ hpp hle))
      have h2 : ∏ p ∈ SA t, p ^ min ((Δ t).factorization p) (eH p) ∣
          ∏ p ∈ (Δ t).primeFactors.filter
            (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ (Δ t).factorization p),
            p ^ min ((Δ t).factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hp
        rw [hSA] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hpd, -, hle, hle2⟩ := hpf t p hp1
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpd.trans (hgΔ t), hΔ t⟩, ?_,
          hp2.trans hle2⟩
        exact (pow_le_pow_right₀ hpp.one_lt.le hp2).trans hle
      exact h1.trans h2
  -- class (b): at most `E_gcd` per index
  have hBle : ∀ t, ∏ p ∈ SB t, p ^ (g t).factorization p ≤ Egcd := by
    intro t
    have e : ∏ p ∈ SB t, p ^ (g t).factorization p = ∏ p ∈ SB t, p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hSB] at hp
      rw [(Finset.mem_filter.1 hp).2.1, pow_one]
    rw [e]
    refine le_trans (Nat.le_of_dvd ?_ ?_) (hII t)
    · exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      rw [hSB] at hp
      obtain ⟨hp1, -, t', hne, hdv⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t p hp1
      have hpd' : p ∣ Δ t := hpd.trans (hgΔ t)
      have hpR : p ∣ R := hR t t' p (Ne.symm hne) hpp hpd' hdv
      have hgc : Nat.gcd (Δ t) R ≠ 0 :=
        (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hΔ t))).ne'
      exact Nat.mem_primeFactors.2 ⟨hpp, Nat.dvd_gcd hpd' hpR, hgc⟩
  -- class (c): the product over all indices divides `F♭`
  have hCdvd : ∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p ∣
      ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) := by
    have e : ∀ t, ∏ p ∈ SC t, p ^ (g t).factorization p = ∏ p ∈ SC t, p := by
      intro t
      apply Finset.prod_congr rfl
      intro p hp
      rw [hSC] at hp
      rw [(Finset.mem_filter.1 hp).2.1, pow_one]
    have e2 : ∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p = ∏ t, ∏ p ∈ SC t, p :=
      Finset.prod_congr rfl fun t _ => e t
    have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint SC := by
      intro t1 _ t2 _ hne
      show Disjoint (SC t1) (SC t2)
      refine Finset.disjoint_left.2 ?_
      intro p hp1 hp2
      rw [hSC] at hp1 hp2
      obtain ⟨hp1', -, hc⟩ := Finset.mem_filter.1 hp1
      obtain ⟨hp2', -, -⟩ := Finset.mem_filter.1 hp2
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t2 p hp2'
      exact hc t2 (Ne.symm hne) (hpd.trans (hgΔ t2))
    have hbu : ∏ t, ∏ p ∈ SC t, p = ∏ p ∈ Finset.univ.biUnion SC, p :=
      (Finset.prod_biUnion hdisj).symm
    rw [e2, hbu]
    have hsub : Finset.univ.biUnion SC ⊆ F.primeFactors := by
      intro p hp
      obtain ⟨t, -, hpt⟩ := Finset.mem_biUnion.1 hp
      rw [hSC] at hpt
      obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hpt
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t p hp1
      exact Nat.mem_primeFactors.2 ⟨hpp, hpd.trans (hgF t), hF⟩
    have hdv : ∀ p ∈ Finset.univ.biUnion SC,
        p ∣ p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) := by
      intro p hp
      obtain ⟨hpp, hpdF, -⟩ := Nat.mem_primeFactors.1 (hsub hp)
      have h1 : 0 < F.factorization p := hpp.factorization_pos_of_dvd hF hpdF
      have h2 : 1 ≤ (F.factorization p + (r + 1) - 1) / (r + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos r)).2 (by omega)
      exact dvd_pow_self p (Nat.one_le_iff_ne_zero.1 h2)
    have h3 : ∏ p ∈ Finset.univ.biUnion SC, p ∣
        ∏ p ∈ Finset.univ.biUnion SC, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) :=
      Finset.prod_dvd_prod_of_dvd _ _ hdv
    exact h3.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hpos : 0 < ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hCle := Nat.le_of_dvd hpos hCdvd
  have hAprod : ∏ t, ∏ p ∈ SA t, p ^ (g t).factorization p ≤ K0 ^ r := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin r))
      (fun t => ∏ p ∈ SA t, p ^ (g t).factorization p) K0 (fun t _ => hAle t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hBprod : ∏ t, ∏ p ∈ SB t, p ^ (g t).factorization p ≤ Egcd ^ r := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin r))
      (fun t => ∏ p ∈ SB t, p ^ (g t).factorization p) Egcd (fun t _ => hBle t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hgprod : ∏ t, g t = (∏ t, ∏ p ∈ SA t, p ^ (g t).factorization p) *
      ((∏ t, ∏ p ∈ SB t, p ^ (g t).factorization p) *
        (∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => hsplit t
  rw [hgprod]
  calc _ ≤ K0 ^ r * (Egcd ^ r *
        ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1))) :=
        Nat.mul_le_mul hAprod (Nat.mul_le_mul hBprod hCle)
    _ = _ := by ring

open Classical in
/-- Basic facts for a point `a₁ ∈ A⁰_clean`, `a₂ ∈ A⁰_clean \ {a₁}` and `f ∈ S_bad` with
`f ∣ m_AP(a₁, a₂)` (PDF p. 27): `Δ'_t(a₁) ≠ 0`, `Δ'_t ∣ Δ_t`, the quotient
`C = |b₂a₁ − a₂b₁|/q` is positive, `f ≠ 0`, `f'' ≠ 0`, `q ∤ f`, and
`f'' ∣ (∏_t Δ'_t(a₁)) · C`. -/
theorem fpp_basic (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (hD : P.AncestorHyp g₀ g₁ D)
    (w₁ : ℤ × ℤ) (hw₁ : w₁ ∈ P.A0clean g₀ g₁ D) (w₂ : ℤ × ℤ) (hw₂ : w₂ ∈ P.A0clean g₀ g₁ D)
    (hne : w₁ ≠ w₂) (f : ℕ) (hf : f ∈ P.Sbad) (hdvd : f ∣ Params.mAP D w₁ w₂) :
    (∀ t, D.Δ' t w₁ ≠ 0) ∧ (∀ t, D.Δ' t w₁ ∣ D.Δ t w₁) ∧
      0 < (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q ∧ f ≠ 0 ∧ Params.fpp f ≠ 0 ∧ ¬ D.q ∣ f ∧
      Params.fpp f ∣ (∏ t, D.Δ' t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hq : 0 < D.q := hqp.pos
  obtain ⟨hw1A, hclean⟩ := Finset.mem_filter.1 hw₁
  obtain ⟨hlat₁, -, hall⟩ := Params.mem_Aalg.1 hw1A
  have hlat₂ := Params.A0clean_subset g₀ g₁ D hw₂
  have hE : 0 < P.Efun D.q := Params.Efun_pos_of_mem hlat₁
  -- `Δ_t(a₁) > 0`
  have hΔpos : ∀ t, D.Δ t w₁ ≠ 0 := by
    intro t h0
    have h1 := (hall t).1
    unfold Params.CondI at h1
    have h2 : (0 : ℤ) < (D.astar t).1 * (P.Efun D.q : ℤ) :=
      mul_pos (by linarith [(hast t).1]) (by exact_mod_cast hE)
    have h3 : (D.astar t).1 * (P.Efun D.q : ℤ) ≤ 0 := by simpa [h0] using h1
    linarith
  have hΔeq : ∀ t, D.Δ t w₁ = D.q ^ (D.Δ t w₁).factorization D.q * D.Δ' t w₁ := by
    intro t
    unfold AncestorData.Δ'
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hΔ'pos : ∀ t, D.Δ' t w₁ ≠ 0 := by
    intro t h0
    apply hΔpos t
    have := hΔeq t
    rw [h0, mul_zero] at this
    exact this
  have hΔ'dvd : ∀ t, D.Δ' t w₁ ∣ D.Δ t w₁ := fun t => Dvd.intro_left _ (hΔeq t).symm
  -- the quotient
  have hcross_ne : (w₂.2 * w₁.1 - w₁.2 * w₂.1) ≠ 0 := Params.cross_ne_zero hlat₁ hlat₂ hne
  have hqdvd : D.q ∣ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs :=
    Int.natCast_dvd.1 (Params.q_dvd_cross hlat₁ hlat₂)
  have hCpos : 0 < (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q :=
    Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.2 hcross_ne) hqdvd) hq
  obtain ⟨C, hC⟩ : ∃ C, C = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q := ⟨_, rfl⟩
  rw [← hC] at hCpos ⊢
  have hPpos : (∏ t, D.Δ t w₁) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hΔpos t
  have hmAP : Params.mAP D w₁ w₂ = 3 * (D.q * ((∏ t, D.Δ t w₁) * C)) := by
    unfold Params.mAP; rw [← hC]; ring
  have hMne : Params.mAP D w₁ w₂ ≠ 0 := by
    rw [hmAP]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hq.ne' (mul_ne_zero hPpos hCpos.ne'))
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hdvd; exact hMne (zero_dvd_iff.1 hdvd)
  have hdvd' : f ∣ 3 * (D.q * ((∏ t, D.Δ t w₁) * C)) := by rw [← hmAP]; exact hdvd
  have hqf : ¬ D.q ∣ f := by
    intro h
    apply hqexc
    unfold Params.Qexc
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, h⟩⟩
  -- `f'' ∣ ∏ Δ'_t · C`
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hF0 : Params.fpp f ≠ 0 := by
    unfold Params.fpp
    exact (Nat.div_pos (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hf0))
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hf0))).ne'
  have hFM : Params.fpp f ∣ D.q * ((∏ t, D.Δ t w₁) * C) := by
    by_cases h3 : 3 ∣ f
    · have hg3 : Nat.gcd f 3 = 3 := Nat.gcd_eq_right h3
      obtain ⟨k, hk⟩ := h3
      have hF3 : Params.fpp f = k := by
        unfold Params.fpp
        rw [hg3, hk]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hF3]
      rw [hk] at hdvd'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd'
    · have hcop3 : Nat.Coprime f 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
      have hg1 : Nat.gcd f 3 = 1 := hcop3
      have hF3 : Params.fpp f = f := by unfold Params.fpp; rw [hg1, Nat.div_one]
      rw [hF3]
      exact hcop3.dvd_of_dvd_mul_left hdvd'
  have hcopF : Nat.Coprime (Params.fpp f) D.q :=
    Nat.Coprime.coprime_dvd_left hFf ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqf).symm
  have hFPC : Params.fpp f ∣ (∏ t, D.Δ t w₁) * C := hcopF.dvd_of_dvd_mul_left hFM
  have hΔprod : ∏ t, D.Δ t w₁ =
      (∏ t, D.q ^ (D.Δ t w₁).factorization D.q) * ∏ t, D.Δ' t w₁ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => hΔeq t
  have hcopQ : Nat.Coprime (Params.fpp f) (∏ t, D.q ^ (D.Δ t w₁).factorization D.q) :=
    Nat.Coprime.prod_right fun t _ => Nat.Coprime.pow_right _ hcopF
  have hFP'C : Params.fpp f ∣ (∏ t, D.Δ' t w₁) * C := by
    rw [hΔprod, mul_assoc] at hFPC
    exact hcopQ.dvd_of_dvd_mul_left hFPC
  exact ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0, hqf, hFP'C⟩

open Classical in
/-- **L3.6(4) step (upper bound on `f''`), core, for every parameter record**
(PDF pp. 27–28). -/
theorem fpp_core_aux (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (hD : P.AncestorHyp g₀ g₁ D)
    (w₁ : ℤ × ℤ) (hw₁ : w₁ ∈ P.A0clean g₀ g₁ D) (w₂ : ℤ × ℤ) (hw₂ : w₂ ∈ P.A0clean g₀ g₁ D)
    (hne : w₁ ≠ w₂) (f : ℕ) (hf : f ∈ P.Sbad) (hdvd : f ∣ Params.mAP D w₁ w₂) :
    Params.fpp f ≤ Params.fflat (D.r + 1) f * P.K0 ^ D.r * P.Egcd ^ D.r *
      ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  obtain ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0, hqf, hFP'C⟩ :=
    fpp_basic P g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  obtain ⟨hw1A, hclean⟩ := Finset.mem_filter.1 hw₁
  obtain ⟨hlat₁, -, hall⟩ := Params.mem_Aalg.1 hw1A
  have hprim : Int.gcd w₁.1 w₁.2 = 1 := (Params.mem_latBoxPrim hlat₁).2.2
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨C, hC⟩ : ∃ C, C = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q := ⟨_, rfl⟩
  rw [← hC] at hCpos hFP'C ⊢
  have hF_le : Params.fpp f ≤ (∏ t, Nat.gcd (Params.fpp f) (D.Δ' t w₁)) * C := by
    have h1 : Params.fpp f ∣ Nat.gcd (Params.fpp f) ((∏ t, D.Δ' t w₁) * C) :=
      Nat.dvd_gcd dvd_rfl hFP'C
    have h2 : Nat.gcd (Params.fpp f) ((∏ t, D.Δ' t w₁) * C) ∣
        Nat.gcd (Params.fpp f) (∏ t, D.Δ' t w₁) * Nat.gcd (Params.fpp f) C :=
      gcd_mul_dvd_mul_gcd _ _ _
    have h3 : Nat.gcd (Params.fpp f) (∏ t, D.Δ' t w₁) * Nat.gcd (Params.fpp f) C ∣
        (∏ t, Nat.gcd (Params.fpp f) (D.Δ' t w₁)) * C :=
      mul_dvd_mul (gcd_prod_dvd_prod_gcd _ _ _) (Nat.gcd_dvd_right _ _)
    refine Nat.le_of_dvd ?_ (h1.trans (h2.trans h3))
    exact Nat.mul_pos (Finset.prod_pos fun t _ =>
      Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hF0)) hCpos
  -- hypotheses of the pure number-theoretic core
  have hpow : ∀ t p e, p.Prime → p ^ e ∣ Params.fpp f → p ^ e ∣ D.Δ' t w₁ → p ^ e ≤ P.H0 := by
    intro t p e hp h1 h2
    by_contra hlt
    exact hclean t f hf p e hp (not_le.1 hlt) (h1.trans hFf) h2
  have heH : ∀ p e, p.Prime → p ^ e ≤ P.H0 → e ≤ P.eH0 p := by
    intro p e hp he
    have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
    unfold Params.eH0
    exact Nat.le_findGreatest (le_of_lt (lt_of_lt_of_le hlt he)) he
  have hIII : ∀ t, ∏ p ∈ (D.Δ' t w₁).primeFactors.filter
        (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w₁).factorization p),
        p ^ min ((D.Δ' t w₁).factorization p) (P.eH0 p) ≤ P.K0 := by
    intro t
    have h := (hall t).2.2
    unfold Params.CondIII at h
    exact h
  have hII : ∀ t, ∏ p ∈ (Nat.gcd (D.Δ' t w₁) D.Ranc).primeFactors, p ≤ P.Egcd := by
    intro t
    have h := (hall t).2.1
    unfold Params.CondII at h
    exact h.2
  have hR : ∀ t₁ t₂ p, t₁ ≠ t₂ → p.Prime → p ∣ D.Δ' t₁ w₁ → p ∣ D.Δ' t₂ w₁ → p ∣ D.Ranc := by
    intro t₁ t₂ p hne' hp h1 h2
    have h1' := h1.trans (hΔ'dvd t₁)
    have h2' := h2.trans (hΔ'dvd t₂)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact D.dvd_Ranc_aux hprim hlt hp h1' h2'
    · exact D.dvd_Ranc_aux hprim hgt hp h2' h1'
  have hgp := prod_gcd_le_core (r := D.r) (Params.fpp f) hF0 (fun t => D.Δ' t w₁) hΔ'pos
    P.H0 P.K0 P.Egcd D.Ranc P.eH0 hpow heH hIII hII hR
  have hfl : Params.fflat (D.r + 1) f = ∏ p ∈ (Params.fpp f).primeFactors,
      p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) := rfl
  rw [hfl]
  exact hF_le.trans (Nat.mul_le_mul_right _ hgp)

/-- Pure real analysis for the number of maps `{p ∣ f♭₀} → V` (PDF p. 27): if
`(k+1)! ≤ e^{9Λ}`, `V ≤ 2ℓ` and `e^{ℓ/3} ≤ Λ` with `ℓ ≥ 10⁹`, then `V^k ≤ e^{Λ/100}`. -/
theorem pow_le_exp_aux {ℓ Λ : ℝ} (hℓ : (10 : ℝ) ^ 9 ≤ ℓ) (hΛ : exp (ℓ / 3) ≤ Λ) {V k : ℕ}
    (hV : (V : ℝ) ≤ 2 * ℓ) (hfact : (((k + 1).factorial : ℕ) : ℝ) ≤ exp (9 * Λ)) :
    (V : ℝ) ^ k ≤ exp (1 / 100 * Λ) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (exp_pos _) hΛ
  have hℓ0 : 0 < ℓ := by linarith
  rcases Nat.lt_or_ge V 2 with hV2 | hV2
  · have hV1 : (V : ℝ) ≤ 1 := by
      have : V ≤ 1 := by omega
      exact_mod_cast this
    exact (pow_le_one₀ (Nat.cast_nonneg _) hV1).trans (one_le_exp (by positivity))
  · have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = log (2 * ℓ) := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; exact log_pos (by linarith)
    have hlogV : log (V : ℝ) ≤ lam := by rw [hlam]; exact log_le_log hV0 hV
    have hclaim : (k : ℝ) * lam ≤ 1 / 100 * Λ := by
      by_contra hcon
      push Not at hcon
      have hy0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hyk : Λ < 100 * (((k : ℝ) + 1) * lam) := by nlinarith [hlam0, hcon]
      -- Stirling-type bound `y log y ≤ y + 9Λ`
      have hstir : ((k : ℝ) + 1) * log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) + 9 * Λ := by
        have h1 := Real.pow_div_factorial_le_exp _ hy0.le (k + 1)
        have hfpos : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        rw [div_le_iff₀ hfpos] at h1
        have h2 : ((k : ℝ) + 1) ^ (k + 1) ≤ exp (((k : ℝ) + 1) + 9 * Λ) := by
          rw [exp_add]
          exact h1.trans (mul_le_mul_of_nonneg_left hfact (exp_pos _).le)
        have h3 := log_le_log (pow_pos hy0 _) h2
        rw [Real.log_pow, Real.log_exp] at h3
        push_cast at h3
        exact h3
      -- lower bound for `log y`
      have hk0 : 0 < Λ / (100 * lam) := by positivity
      have hk0lt : Λ / (100 * lam) < (k : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [hyk]
      have hlogk0 : ℓ / 3 - 100 * lam ≤ log (Λ / (100 * lam)) := by
        rw [Real.log_div hΛ0.ne' (by positivity)]
        have h1 : ℓ / 3 ≤ log Λ := by
          have := log_le_log (exp_pos _) hΛ
          rwa [Real.log_exp] at this
        have h2 : log (100 * lam) ≤ 100 * lam - 1 := Real.log_le_sub_one_of_pos (by positivity)
        linarith
      have hlogy : log (Λ / (100 * lam)) ≤ log ((k : ℝ) + 1) := log_le_log hk0 hk0lt.le
      have hlamle : lam ≤ 1 + 2 * Real.sqrt ℓ := by
        rw [hlam, log_mul (by norm_num) hℓ0.ne']
        have h1 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h2 := log_le_two_sqrt hℓ0
        linarith
      have hsq := Real.sq_sqrt hℓ0.le
      have hs0 := Real.sqrt_nonneg ℓ
      have hs : (31622 : ℝ) ≤ Real.sqrt ℓ := by
        by_contra hlt
        push Not at hlt
        nlinarith
      have hbig : 1000 * lam + 1 ≤ ℓ / 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hs hs0]
      have hfin : 900 * lam ≤ log ((k : ℝ) + 1) - 1 := by linarith
      have h4 : 9 * Λ < ((k : ℝ) + 1) * (log ((k : ℝ) + 1) - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hfin hy0.le, hyk]
      nlinarith
    calc (V : ℝ) ^ k = exp ((k : ℝ) * log V) := by
          rw [← Real.log_pow, exp_log (pow_pos hV0 _)]
      _ ≤ exp (1 / 100 * Λ) := by
          apply exp_le_exp.2
          calc (k : ℝ) * log V ≤ k * lam := mul_le_mul_of_nonneg_left hlogV (Nat.cast_nonneg _)
            _ ≤ _ := hclaim

/-- A finite set of naturals `≥ 2` has product `≥ (card + 1)!`. -/
theorem factorial_le_prod_finset (U : Finset ℕ) (hU : ∀ p ∈ U, 2 ≤ p) :
    (U.card + 1).factorial ≤ ∏ p ∈ U, p := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hU p (Finset.mem_insert_of_mem hp)
    have hcard : s.card + 1 + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a :=
        fun p hp => Finset.mem_Ico.2 ⟨hs2 p hp, hlt p hp⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 : 2 ≤ a := hU a (Finset.mem_insert_self _ _)
      omega
    rw [Finset.card_insert_of_notMem has, Finset.prod_insert has]
    calc (s.card + 1 + 1).factorial = (s.card + 1 + 1) * (s.card + 1).factorial :=
          Nat.factorial_succ _
      _ ≤ a * ∏ p ∈ s, p := Nat.mul_le_mul hcard (ih hs2)

/-- Pigeonhole: if `p^α ∣ ∏_{i ∈ ι} T_i` with all `T_i ≠ 0`, some `T_i` is divisible by
`p^{⌈α/|ι|⌉}` (PDF p. 27). -/
theorem exists_pow_dvd_of_prod {ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → ℕ)
    (hT : ∀ i, T i ≠ 0) {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : p ^ α ∣ ∏ i, T i) :
    ∃ i, p ^ ((α + Fintype.card ι - 1) / Fintype.card ι) ∣ T i := by
  classical
  by_contra hcon
  push Not at hcon
  have hn0 : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨e, he⟩ : ∃ e, e = (α + Fintype.card ι - 1) / Fintype.card ι := ⟨_, rfl⟩
  rw [← he] at hcon
  have hlt : ∀ i, (T i).factorization p < e := by
    intro i
    by_contra h
    push Not at h
    exact hcon i ((hp.pow_dvd_iff_le_factorization (hT i)).2 h)
  have hprod0 : (∏ i, T i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hT i
  have h1 : α ≤ (∏ i, T i).factorization p := (hp.pow_dvd_iff_le_factorization hprod0).1 hα
  have h2 : (∏ i, T i).factorization p = ∑ i, (T i).factorization p := by
    rw [Nat.factorization_prod (fun i _ => hT i), Finset.sum_apply']
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he0 : e ≠ 0 := by
    intro h0
    have := hlt i₀
    omega
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h3 : ∑ i, (T i).factorization p ≤ Fintype.card ι * e' := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (fun i => (T i).factorization p) e'
      (fun i _ => by have := hlt i; omega)
    simpa [Finset.card_univ] using this
  have h4 : e * Fintype.card ι ≤ α + Fintype.card ι - 1 := by
    rw [he]; exact Nat.div_mul_le_self _ _
  have h5 : e * Fintype.card ι = e' * Fintype.card ι + Fintype.card ι := by
    rw [he']; ring
  have h6 : e' * Fintype.card ι = Fintype.card ι * e' := Nat.mul_comm _ _
  omega


end IntegerFactorization
