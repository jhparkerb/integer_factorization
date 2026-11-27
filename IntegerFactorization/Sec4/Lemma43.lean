import IntegerFactorization.Sec3.Lemma354a
import IntegerFactorization.Sec4.BoxCount
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec3.Lemma364
import IntegerFactorization.Asymp.PrimeCount

/-!
# Lemma 4.3 — level-0 rational base-`(g₀, g₁)` smoothing (PDF pp. 32–35), item L4.3

Depth 1: `lemma_4_3` is proved from sorried skeleton steps `lemma_4_3_step_*`.

* `lemma_4_3_local` (proved from the steps): for a fixed admissible root prime `q₀` and a fixed
  sub-block `I = I^{(s₀)} × I^{(s₁)}` of `[G, 2G]²`, at most `|I|/300` pairs of `I` lie in `G_box`
  and fail (`q₀ ∣ g₀g₁` or `q₀` not rationally good). The proof is the union bound over: skewed
  residue (`step_skew`); `W_rat < ¾μ_rat` (Chebyshev from `step_mu`, `step_var`); more than
  `μ_rat/8` pruned pairs (Markov from `step_prune`); the slope-bin sum too big (Markov from
  `step_bins`). Off these events `step_det` gives `|R_{q₀}| ≥ μ_rat/2 ≥ L_N(1/3,3.80)`.
* `lemma_4_3` (proved): summing the local bound over the `M_G²` sub-blocks and over the admissible
  primes, then Markov's inequality over `(g₀, g₁)`, using `step_box` (`|G_box| > |G₀|/4`) and
  `step_primes` (the inadmissible primes and the primes dividing `3Ng₀g₁` are few).
-/

namespace IntegerFactorization

open Real
open Classical

/-- `z_{a,b} = (a g₁ − b g₀)/q₀` as a rational number. -/
def zrat (q : ℕ) (g : ℕ × ℕ) (w : ℤ × ℤ) : ℚ := ((w.1 * g.2 - w.2 * g.1 : ℤ) : ℚ) / q

namespace Params

variable (P : Params)

/-! ### Objects of the proof -/

/-- `M_G = ⌈e^{30(ln ln N)²}⌉`, the number of blocks of `[G, 2G]`. -/
noncomputable def nG : ℕ := MG (P.N : ℝ)

/-- The block index of `g ∈ [G, 2G]`: the blocks `I^{(s)}`, `0 ≤ s < M_G`, are contiguous, of
length `⌊(G+1)/M_G⌋` or `⌈(G+1)/M_G⌉`. -/
noncomputable def blockIdx (g : ℕ) : ℕ := (g - P.G) * P.nG / (P.G + 1)

/-- The block `I^{(s)}`. -/
noncomputable def block (s : ℕ) : Finset ℕ :=
  (Finset.Icc P.G (2 * P.G)).filter fun g => P.blockIdx g = s

/-- The left endpoint `G + ⌈s(G+1)/M_G⌉` of `I^{(s)}`. -/
noncomputable def blockStart (s : ℕ) : ℕ := P.G + (s * (P.G + 1) + P.nG - 1) / P.nG

/-- The sub-block `I = I^{(s₀)} × I^{(s₁)}`. -/
noncomputable def subBlock (s : ℕ × ℕ) : Finset (ℕ × ℕ) := P.block s.1 ×ˢ P.block s.2

/-- `G₀ = (ℤ ∩ [G, 2G])²`. -/
def G0 : Finset (ℕ × ℕ) := Finset.Icc P.G (2 * P.G) ×ˢ Finset.Icc P.G (2 * P.G)

/-- The primes of `(Q₀/2, Q₀]`. -/
def halfPrimes : Finset ℕ := (Finset.Ioc (P.Q0 / 2) P.Q0).filter Nat.Prime

open Classical in
/-- The primes `q₀ ∈ (Q₀/2, Q₀] \ Q_exc` with `q₀ ∤ 3N` (the primes of the Markov reduction). -/
noncomputable def admPrimes : Finset ℕ :=
  P.halfPrimes.filter fun q => q ∉ P.Qexc ∧ ¬ q ∣ 3 * P.N

/-- The failure event at `q₀`: `(g₀, g₁) ∈ G_box` and (`q₀ ∣ g₀g₁` or `q₀ ∉ Q₀(g₀, g₁)`). -/
def Fail (q : ℕ) (g : ℕ × ℕ) : Prop :=
  g ∈ P.Gbox ∧ (q ∣ g.1 * g.2 ∨ q ∉ P.goodRootPrimes g.1 g.2)

/-- `q₀ ∣ g₀g₁` or `r_{q₀}^{rat}` is skewed. -/
def Eskew (q : ℕ) (g : ℕ × ℕ) : Prop := q ∣ g.1 * g.2 ∨ ¬ P.NonSkewed q (rrat g.1 g.2 q)

/-- `z̄_{a,b} = (a ḡ₁ − b ḡ₀)/q₀` at the lower-left corner `(ḡ₀, ḡ₁)` of `I`. -/
noncomputable def zbar (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : ℚ :=
  zrat q (P.blockStart s.1, P.blockStart s.2) w

/-- `(ū_{a,b}, ȳ_{a,b}) = (u₀(z̄_{a,b}, B), y*(z̄_{a,b}, B))`. -/
noncomputable def tbar (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : ℕ × ℕ := P.tuned (P.zbar q s w) P.J

open Classical in
/-- `B*_{q₀}`: primitive `(a, b) ∈ B_{q₀}` off `B_bad-a` (no `f ∈ S_bad` divides `a`), with
`a b⁻¹ mod q₀` non-skewed, and off the rounding boundary (the tuned pair of `z_{a,b}` is
`(ū_{a,b}, ȳ_{a,b})` on all of `I`). -/
noncomputable def Bstar (q : ℕ) (s : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (P.Bq q).filter fun w => Int.gcd w.1 w.2 = 1 ∧ (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) ∧
    P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val ∧
    ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w

open Classical in
/-- `Y_{a,b} = 1_{q₀ ∤ g₀g₁, a g₁ ≡ b g₀ (q₀)} w̃_{ȳ_{a,b}, ū_{a,b}}(z_{a,b})`. -/
noncomputable def Yab (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : ℝ :=
  if ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then
    (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ)
  else 0

/-- `W_rat = ∑_{(a,b) ∈ B*_{q₀}} Y_{a,b}`. -/
noncomputable def Wrat (q : ℕ) (s : ℕ × ℕ) (g : ℕ × ℕ) : ℝ := ∑ w ∈ P.Bstar q s, P.Yab q s w g

/-- `μ_rat = E_I[W_rat]`. -/
noncomputable def μrat (q : ℕ) (s : ℕ × ℕ) : ℝ :=
  (∑ g ∈ P.subBlock s, P.Wrat q s g) / (P.subBlock s).card

open Classical in
/-- The pruned pairs: `(a, b) ∈ B*_{q₀}` with `Y_{a,b} ≠ 0` and `p² ∣ z_{a,b}` for some
`p ∈ P(ȳ_{a,b})`. -/
noncomputable def Prune (q : ℕ) (s : ℕ × ℕ) (g : ℕ × ℕ) : ℕ :=
  ((P.Bstar q s).filter fun w => P.Yab q s w g ≠ 0 ∧
    ∃ p ∈ dyadicPrimes (P.tbar q s w).2, (p : ℤ) ^ 2 ∣ zab g.1 g.2 q w).card

/-- `∑_{|α−β| ≤ 1} N_α N_β` (the last condition of rational goodness). -/
noncomputable def adjSum (g₀ g₁ q : ℕ) : ℝ :=
  ∑ α ∈ Finset.range P.Mbins, ∑ β ∈ Finset.range P.Mbins,
    (if α ≤ β + 1 ∧ β ≤ α + 1 then (P.binCount g₀ g₁ q α * P.binCount g₀ g₁ q β : ℝ) else 0)

/-- Standing hypotheses of the local statement: `N` has no prime factor `≤ B`, `q₀` is
admissible, `I` is one of the `M_G²` sub-blocks. -/
def LocalSetting (q : ℕ) (s : ℕ × ℕ) : Prop :=
  (∀ p, p.Prime → p ∣ P.N → P.B < p) ∧ q ∈ P.admPrimes ∧ s.1 < P.nG ∧ s.2 < P.nG

end Params

/-- `q ∣ a g₁ − b g₀` puts `(a, b)` on `Λ_{q, r^{rat}}`. -/
theorem inLam_rrat {q g₀ g₁ : ℕ} (hq : q.Prime) (hg : ¬ q ∣ g₁) {w : ℤ × ℤ}
    (h : (q : ℤ) ∣ w.1 * g₁ - w.2 * g₀) : Params.InLam q (Params.rrat g₀ g₁ q) w := by
  have := Fact.mk hq
  show (q : ℤ) ∣ w.1 - (Params.rrat g₀ g₁ q : ℤ) * w.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  have hg1 : (g₁ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hg
  unfold Params.rrat
  rw [ZMod.natCast_zmod_val]
  have : (w.1 : ZMod q) * g₁ = w.2 * g₀ := by linear_combination h
  field_simp
  linear_combination this

/-- `ln(2G) ≤ ln N / 2`. -/
theorem Params.two_G_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    log (2 * (P.G : ℝ) + 1) ≤ log P.N / 2 := by
  have hGw := (Params.expWin_bounds hP.G_win).2
  have hΛ := abs_le.1 hP.Λ23h_near
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  set x := 3 * (P.Λ23h : ℝ)
  have hx0 : 0 ≤ x := by simp only [x]; nlinarith
  have hb : 2 * (P.G : ℝ) + 1 ≤ exp (x + 3) := by
    have h1 : 1 ≤ exp x := one_le_exp hx0
    rw [exp_add]
    have : (7 : ℝ) ≤ exp 3 := by
      have he : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have h2 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [h2]
      calc (7 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    nlinarith
  have hpos : (0 : ℝ) < 2 * P.G + 1 := by positivity
  calc log (2 * (P.G : ℝ) + 1) ≤ x + 3 := by
        rw [← log_exp (x + 3)]; exact log_le_log hpos hb
    _ ≤ log P.N / 2 := by
        simp only [x]
        rw [e1]
        nlinarith

/-- `|P₀(g₀, g₁)| ≥ Q₀/(3 ln Q₀) − 4 ln N − 4`, from C1. -/
theorem Params.rootPrimes_card_ge (hPNT : PNTWithError) : EvParams fun P => ∀ g ∈ P.Gbox,
    (P.Q0 : ℝ) / (3 * log P.Q0) - (4 * log P.N + 4) ≤ (P.rootPrimes g.1 g.2).card ∧
    L13 P.N 2 ≤ P.Q0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (primeCounting_half_ge hPNT)
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧ max x₀ 1 ≤ L13 P.N 2) (by
    filter_upwards [eventually_LargeN, eventually_const_le_L13 (max x₀ 1) (δ := 2) (by norm_num)]
      with N hL hx P hPN _
    subst hPN
    exact ⟨hL, hx⟩)
  refine ⟨N₂, fun P hP hN g hg => ?_⟩
  obtain ⟨hL, hx⟩ := h2 P hP hN
  have hlogN := hL.logN
  have hN0 : (0 : ℝ) < P.N := hL.N_pos
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  set H := P.halfPrimes
  obtain ⟨h160, hq1, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hQ0pos : (0 : ℝ) < P.Q0 := by linarith
  have hQ0L : L13 P.N 2 ≤ P.Q0 := by
    rw [← exp_log hQ0pos]; unfold L13; apply exp_le_exp.2
    have hU := hL.U
    have hl := hL.lam
    rw [e2] at hq1; nlinarith
  refine ⟨?_, hQ0L⟩
  have hHcard : (P.Q0 : ℝ) / (3 * log P.Q0) ≤ H.card := by
    have := hx₀ (P.Q0 : ℝ) (le_trans (le_max_left _ _) (hx.trans hQ0L))
    have e : (H.card : ℝ) = (Nat.primeCounting P.Q0 : ℝ) - Nat.primeCounting (P.Q0 / 2) := by
      simp only [H, Params.halfPrimes]
      rw [card_Ioc_filter_prime (Nat.div_le_self _ _),
        Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self _ _))]
    rw [e]
    have f1 : ⌊(P.Q0 : ℝ)⌋₊ = P.Q0 := Nat.floor_natCast _
    have f2 : ⌊(P.Q0 : ℝ) / 2⌋₊ = P.Q0 / 2 := by
      rw [show ((P.Q0 : ℝ) / 2) = ((P.Q0 : ℝ) / ((2 : ℕ) : ℝ)) by norm_num, Nat.floor_div_eq_div]
    rwa [f1, f2] at this
  have hN3 : 3 * P.N ≠ 0 := by have := hP.four_le_N; omega
  have hg0 : g.1 ≠ 0 ∧ g.2 ≠ 0 := by
    have hc := (Finset.mem_filter.1 hg).2.2
    have h4 := hP.four_le_N
    constructor
    · intro h; rw [h, zero_mul, Nat.coprime_zero_left] at hc; omega
    · intro h; rw [h, mul_zero, Nat.coprime_zero_left] at hc; omega
  have hX0 : 3 * P.N * g.1 * g.2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hN3 hg0.1) hg0.2
  have hsub2 : H ⊆ P.rootPrimes g.1 g.2 ∪ (3 * P.N * g.1 * g.2).primeFactors := by
    intro q hqH
    have hqp := (Finset.mem_filter.1 hqH).2
    by_cases h3 : q ∣ 3 * P.N * g.1 * g.2
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hqp, h3, hX0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hqH).1, hqp, h3⟩)
  have c2 : (H.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (3 * P.N * g.1 * g.2).primeFactors.card := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  have w2 : ((3 * P.N * g.1 * g.2).primeFactors.card : ℝ) ≤ 4 * log P.N + 4 := by
    have hl3 : log (3 : ℝ) ≤ 2 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h := card_primeFactors_mul_log_two_le (3 * P.N * g.1 * g.2)
    have hgmem := (Finset.mem_filter.1 hg).1
    simp only [Finset.mem_product, Finset.mem_Icc] at hgmem
    have hG2 := Params.two_G_le hP hL
    have hg1 : (g.1 : ℝ) ≤ 2 * P.G + 1 := by exact_mod_cast (show g.1 ≤ 2 * P.G + 1 by omega)
    have hg2 : (g.2 : ℝ) ≤ 2 * P.G + 1 := by exact_mod_cast (show g.2 ≤ 2 * P.G + 1 by omega)
    have hg1' : (0 : ℝ) < g.1 := by exact_mod_cast Nat.pos_of_ne_zero hg0.1
    have hg2' : (0 : ℝ) < g.2 := by exact_mod_cast Nat.pos_of_ne_zero hg0.2
    push_cast at h
    rw [log_mul (by positivity) hg2'.ne', log_mul (by positivity) hg1'.ne',
      log_mul (by norm_num) hN0.ne'] at h
    have l1 := log_le_log hg1' hg1
    have l2 := log_le_log hg2' hg2
    have h0 : (0 : ℝ) ≤ ((3 * P.N * g.1 * g.2).primeFactors.card : ℝ) := by positivity
    nlinarith
  linarith

/-! ### Skeleton steps of Lemma 4.3 -/

/-- **L4.3 step (box density)** (PDF p. 32): Möbius inversion gives
`#{gcd(g₀,g₁) = gcd(g₀g₁,3) = 1} = (3/π²)G² + O(G ln G)`; deleting `gcd(g₀g₁,N) > 1` removes
`≪ B^{−1/2}G²` pairs; so `|G_box| > |G₀|/4`. -/
theorem lemma_4_3_step_box : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP hprime
  subst hPN
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨hG1, -, hG0⟩ := Params.G_log hP hL
  obtain ⟨e1, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lamloglog
  have hll := hL.loglog
  set t := log (log (P.N : ℝ)) with ht
  have hlogN := hL.logN
  have hNpos : (0 : ℝ) < P.N := by
    by_contra h
    have : (P.N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, log_zero] at hlogN; linarith
  have hN0 : P.N ≠ 0 := by intro h; rw [h] at hNpos; simp at hNpos
  have hΛ13 : 10 ^ 5 * (t + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hlam
  have hΛ23 : Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have hexp : exp t = log (P.N : ℝ) := exp_log (by linarith)
  have ht1 : (105 : ℝ) ≤ t := hll
  have hsq : (10 : ℝ) ^ 5 * (t + 1) ^ 2 ≥ 10 ^ 5 * (t + 1) * 106 := by nlinarith
  have l800 : log 800 ≤ 799 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 800); linarith
  -- `800 ln N ≤ B` and `800 ln N ≤ G`
  have hBg : 800 * log (P.N : ℝ) ≤ P.B := by
    have : log 800 + t ≤ log (P.B : ℝ) := by nlinarith
    calc 800 * log (P.N : ℝ) = exp (log 800 + t) := by
          rw [exp_add, exp_log (by norm_num), hexp]
      _ ≤ exp (log (P.B : ℝ)) := exp_le_exp.2 this
      _ = P.B := exp_log hB0
  have hGlog : log 800 + t ≤ log (P.G : ℝ) := by nlinarith
  have hGg : 800 * log (P.N : ℝ) ≤ P.G := by
    calc 800 * log (P.N : ℝ) = exp (log 800 + t) := by
          rw [exp_add, exp_log (by norm_num), hexp]
      _ ≤ exp (log (P.G : ℝ)) := exp_le_exp.2 hGlog
      _ = P.G := exp_log hG0
  have hω := BoxCount.card_primeFactors_le_log P.N hN0
  set u := log (P.G : ℝ) with hu
  have hu1 : (10 : ℝ) ^ 6 ≤ u := by nlinarith
  have hGu : u ^ 2 / 2 ≤ P.G := by
    have := Real.quadratic_le_exp_of_nonneg (x := u) (by linarith)
    rw [hu, exp_log hG0] at this; nlinarith
  have hG15 : 15 ≤ P.G := by
    have : (15 : ℝ) ≤ P.G := by nlinarith
    exact_mod_cast this
  have hB0' : 0 < P.B := by
    have : (0 : ℝ) < P.B := lt_of_lt_of_le (by linarith) hBg
    exact_mod_cast this
  have hlog2 : log ((2 * P.G : ℕ) : ℝ) ≤ 1 + u := by
    push_cast
    rw [log_mul (by norm_num) hG0.ne']
    have := Real.log_two_lt_d9; linarith
  have := BoxCount.box_final P.G P.N P.B hG15 hN0 hB0' hprime (by linarith) (by linarith)
    (by nlinarith)
  exact this

/-- **L4.3 step (prime counts)** (PDF p. 32): `|Q_exc| ≤ L_N(1/3,1.49) = o(Q₀/ln Q₀)`
(L3.6(1)), and at most `O(ln N / ln Q₀)` primes of `(Q₀/2, Q₀]` divide `3Ng₀g₁`, while the
prime number theorem gives `|(Q₀/2, Q₀] ∩ ℙ| ≫ Q₀/ln Q₀`. Hence the inadmissible primes are a
negligible part of `P₀(g₀, g₁)`. (The constants `40, 300, 60` are what the Markov step uses.) -/
theorem lemma_4_3_step_primes (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ g ∈ P.Gbox,
      40 * (P.admPrimes.card : ℝ) + 300 * ((P.halfPrimes \ P.admPrimes).card : ℝ) <
        60 * (P.rootPrimes g.1 g.2).card := by
  classical
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (primeCounting_half_ge hC.pnt)
  obtain ⟨N₁, h1⟩ := lemma_3_6_1 hC.largeSieve hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      max x₀ 1 ≤ L13 P.N 2 ∧
      90 * (log (P.N : ℝ) + 1) ^ 1 * L13 P.N 1.49 ≤ L13 P.N 2 / 2 ∧
      1000 * (log (P.N : ℝ) + 1) ^ 2 * L13 P.N 0 ≤ L13 P.N 2 / 2) (by
    filter_upwards [eventually_LargeN, eventually_const_le_L13 (max x₀ 1) (δ := 2) (by norm_num),
      eventually_polylog_mul_L13_le 180 1 (a := 1.49) (b := 2) (by norm_num),
      eventually_polylog_mul_L13_le 2000 2 (a := 0) (b := 2) (by norm_num)]
      with N hL hx hK1 hK2 P hPN _
    subst hPN
    exact ⟨hL, hx, by linarith, by linarith⟩)
  refine ⟨max N₁ N₂, fun P hP hN hNB g hg => ?_⟩
  obtain ⟨hL, hx, hK1, hK2⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨-, hQexc, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hNB
  simp only [pow_one] at hK1
  have hlogN := hL.logN
  have hN0 : (0 : ℝ) < P.N := hL.N_pos
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  -- `|H| ≥ L(2)/(3 ln N)`
  set H := P.halfPrimes
  obtain ⟨h160, hq1, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hQ0pos : (0 : ℝ) < P.Q0 := by linarith
  have hQ0L : L13 P.N 2 ≤ P.Q0 := by
    rw [← exp_log hQ0pos]; unfold L13; apply exp_le_exp.2
    have hU := hL.U
    have hl := hL.lam
    rw [e2] at hq1; nlinarith
  have hQ0N : log (P.Q0 : ℝ) ≤ log P.N :=
    log_le_log hQ0pos (by exact_mod_cast Params.Q0_le_N)
  have hlQ0 : 0 < log (P.Q0 : ℝ) := log_pos (by linarith)
  have hHcard : (P.Q0 : ℝ) / (3 * log P.Q0) ≤ H.card := by
    have := hx₀ (P.Q0 : ℝ) (le_trans (le_max_left _ _) (hx.trans hQ0L))
    have e : (H.card : ℝ) = (Nat.primeCounting P.Q0 : ℝ) - Nat.primeCounting (P.Q0 / 2) := by
      simp only [H, Params.halfPrimes]
      rw [card_Ioc_filter_prime (Nat.div_le_self _ _),
        Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self _ _))]
    rw [e]
    have f1 : ⌊(P.Q0 : ℝ)⌋₊ = P.Q0 := Nat.floor_natCast _
    have f2 : ⌊(P.Q0 : ℝ) / 2⌋₊ = P.Q0 / 2 := by
      rw [show ((P.Q0 : ℝ) / 2) = ((P.Q0 : ℝ) / ((2 : ℕ) : ℝ)) by norm_num, Nat.floor_div_eq_div]
    rwa [f1, f2] at this
  have hHbig : L13 P.N 2 / (3 * log P.N) ≤ H.card := by
    refine le_trans ?_ hHcard
    exact div_le_div₀ (by linarith) hQ0L (by positivity) (by linarith)
  -- the three counting facts
  have hN3 : 3 * P.N ≠ 0 := by have := hP.four_le_N; omega
  have hadm : (P.admPrimes.card : ℝ) ≤ H.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hsub1 : H \ P.admPrimes ⊆ P.Qexc ∪ (3 * P.N).primeFactors := by
    intro q hq
    obtain ⟨hqH, hqa⟩ := Finset.mem_sdiff.1 hq
    have hqp := (Finset.mem_filter.1 hqH).2
    by_cases h3 : q ∣ 3 * P.N
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hqp, h3, hN3⟩)
    · refine Finset.mem_union_left _ ?_
      by_contra hQ
      exact hqa (Finset.mem_filter.2 ⟨hqH, hQ, h3⟩)
  have hg0 : g.1 ≠ 0 ∧ g.2 ≠ 0 := by
    have hc := (Finset.mem_filter.1 hg).2.2
    have h4 := hP.four_le_N
    constructor
    · intro h; rw [h, zero_mul, Nat.coprime_zero_left] at hc; omega
    · intro h; rw [h, mul_zero, Nat.coprime_zero_left] at hc; omega
  have hX0 : 3 * P.N * g.1 * g.2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hN3 hg0.1) hg0.2
  have hsub2 : H ⊆ P.rootPrimes g.1 g.2 ∪ (3 * P.N * g.1 * g.2).primeFactors := by
    intro q hqH
    have hqp := (Finset.mem_filter.1 hqH).2
    by_cases h3 : q ∣ 3 * P.N * g.1 * g.2
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hqp, h3, hX0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hqH).1, hqp, h3⟩)
  have c1 : ((H \ P.admPrimes).card : ℝ) ≤ P.Qexc.card + (3 * P.N).primeFactors.card := by
    exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have c2 : (H.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (3 * P.N * g.1 * g.2).primeFactors.card := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  -- sizes of the prime-factor sets
  have hl3 : log (3 : ℝ) ≤ 2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w1 : ((3 * P.N).primeFactors.card : ℝ) ≤ 2 * log P.N + 4 := by
    have h := card_primeFactors_mul_log_two_le (3 * P.N)
    push_cast at h
    rw [log_mul (by norm_num) hN0.ne'] at h
    have h0 : (0 : ℝ) ≤ ((3 * P.N).primeFactors.card : ℝ) := by positivity
    nlinarith
  have w2 : ((3 * P.N * g.1 * g.2).primeFactors.card : ℝ) ≤ 4 * log P.N + 4 := by
    have h := card_primeFactors_mul_log_two_le (3 * P.N * g.1 * g.2)
    have hgmem := (Finset.mem_filter.1 hg).1
    simp only [Finset.mem_product, Finset.mem_Icc] at hgmem
    have hG2 := Params.two_G_le hP hL
    have hg1 : (g.1 : ℝ) ≤ 2 * P.G + 1 := by exact_mod_cast (show g.1 ≤ 2 * P.G + 1 by omega)
    have hg2 : (g.2 : ℝ) ≤ 2 * P.G + 1 := by exact_mod_cast (show g.2 ≤ 2 * P.G + 1 by omega)
    have hg1' : (0 : ℝ) < g.1 := by exact_mod_cast Nat.pos_of_ne_zero hg0.1
    have hg2' : (0 : ℝ) < g.2 := by exact_mod_cast Nat.pos_of_ne_zero hg0.2
    push_cast at h
    rw [log_mul (by positivity) hg2'.ne', log_mul (by positivity) hg1'.ne',
      log_mul (by norm_num) hN0.ne'] at h
    have l1 := log_le_log hg1' hg1
    have l2 := log_le_log hg2' hg2
    have h0 : (0 : ℝ) ≤ ((3 * P.N * g.1 * g.2).primeFactors.card : ℝ) := by positivity
    nlinarith
  have hL0 : L13 P.N 0 = 1 := by simp [L13]
  rw [hL0, mul_one] at hK2
  have hlN : 0 < log (P.N : ℝ) := by linarith
  have hH3 : L13 P.N 2 ≤ 3 * log P.N * H.card := by
    rw [div_le_iff₀ (by positivity)] at hHbig; linarith
  have hLpos : 0 ≤ L13 P.N 1.49 := (exp_pos _).le
  have key : 300 * L13 P.N 1.49 + 840 * log P.N + 1440 < 20 * H.card := by
    set A := log (P.N : ℝ)
    set L := L13 P.N 1.49
    have t1 : 3 * A * (300 * L + 840 * A + 1440) = 900 * (A * L) + 2520 * A ^ 2 + 4320 * A := by
      ring
    have t2 : 900 * (A * L) ≤ 1800 * ((A + 1) * L) := by
      have e : 1800 * ((A + 1) * L) - 900 * (A * L) = (900 * A + 1800) * L := by ring
      have := mul_nonneg (show (0 : ℝ) ≤ 900 * A + 1800 by linarith) hLpos
      linarith
    have t3 : 2520 * A ^ 2 + 4320 * A < 20000 * (A + 1) ^ 2 := by
      have e : 20000 * (A + 1) ^ 2 - (2520 * A ^ 2 + 4320 * A) =
          17480 * A ^ 2 + 35680 * A + 20000 := by ring
      have : 0 ≤ 17480 * A ^ 2 + 35680 * A := by positivity
      linarith
    have t4 : 1800 * ((A + 1) * L) + 20000 * (A + 1) ^ 2 ≤ 20 * L13 P.N 2 := by
      have e : 90 * (A + 1) * L = 90 * ((A + 1) * L) := by ring
      rw [e] at hK1; linarith
    have a1 : 3 * A * (300 * L + 840 * A + 1440) < 3 * A * (20 * H.card) := by
      have e : 3 * A * (20 * (H.card : ℝ)) = 20 * (3 * A * H.card) := by ring
      rw [t1, e]; linarith
    exact lt_of_mul_lt_mul_left a1 (by positivity)
  linarith


/-! ### Skewed residues (`lemma_4_3_step_skew`) -/

namespace Params

variable {P : Params}

theorem nG_pos : 0 < P.nG := by
  unfold nG MG; exact Nat.ceil_pos.2 (exp_pos _)



open Classical in
/-- Residue-class count in a set of small diameter. -/
theorem card_class_le {A : Finset ℕ} {D q : ℕ} (hq : 0 < q)
    (hD : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ D) (c : ZMod q) :
    (A.filter fun x : ℕ => (x : ZMod q) = c).card ≤ D / q + 1 := by
  rcases (A.filter fun x : ℕ => (x : ZMod q) = c).eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  set F := A.filter fun x : ℕ => (x : ZMod q) = c with hF
  set x0 := F.min' hne with hx0
  have hx0F : x0 ∈ F := Finset.min'_mem F hne
  have key : ∀ x ∈ F, x0 ≤ x ∧ x - x0 ≤ D ∧ q ∣ x - x0 := by
    intro x hx
    have h1 : x0 ≤ x := Finset.min'_le F x hx
    refine ⟨h1, hD x (Finset.mem_filter.1 hx).1 x0 (Finset.mem_filter.1 hx0F).1 h1, ?_⟩
    have e : (x : ZMod q) = (x0 : ZMod q) := by
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hx0F).2]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).1 e
    exact (Nat.modEq_iff_dvd' h1).1 this.symm
  have := Finset.card_le_card_of_injOn (s := F) (t := Finset.range (D / q + 1))
    (fun x => (x - x0) / q) ?_ ?_
  · simpa using this
  · intro x hx
    obtain ⟨-, h2, -⟩ := key x hx
    simp only [Finset.mem_coe, Finset.mem_range]
    have := Nat.div_le_div_right (c := q) h2
    omega
  · intro x hx y hy hxy
    obtain ⟨h1, -, ⟨a, ha⟩⟩ := key x hx
    obtain ⟨h1', -, ⟨b, hb⟩⟩ := key y hy
    simp only at hxy
    rw [ha, Nat.mul_div_cancel_left _ hq] at hxy
    rw [hb, Nat.mul_div_cancel_left _ hq] at hxy
    subst hxy
    omega

theorem blockIdx_eq {g s : ℕ} (_hg : g ∈ Finset.Icc P.G (2 * P.G)) (hs : P.blockIdx g = s) :
    s * (P.G + 1) ≤ (g - P.G) * P.nG ∧ (g - P.G) * P.nG < (s + 1) * (P.G + 1) := by
  have hs' : (g - P.G) * P.nG / (P.G + 1) = s := hs
  constructor
  · exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 hs'.ge
  · refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).1 ?_
    rw [hs']; omega

theorem block_diam {s g g' : ℕ} (hg : g ∈ P.block s) (hg' : g' ∈ P.block s) (h : g' ≤ g) :
    g - g' ≤ (P.G + 1) / P.nG := by
  unfold block at hg hg'
  rw [Finset.mem_filter] at hg hg'
  obtain ⟨h1, h2⟩ := blockIdx_eq hg.1 hg.2
  obtain ⟨h3, h4⟩ := blockIdx_eq hg'.1 hg'.2
  have hG := (Finset.mem_Icc.1 hg'.1).1
  have e : (g - P.G) * P.nG = (g - g') * P.nG + (g' - P.G) * P.nG := by
    rw [← add_mul]; congr 1; omega
  have : (g - g') * P.nG ≤ P.G := by
    have h5 : (s + 1) * (P.G + 1) = s * (P.G + 1) + P.G + 1 := by ring
    omega
  have h6 : g - g' ≤ P.G / P.nG := (Nat.le_div_iff_mul_le P.nG_pos).2 this
  exact h6.trans (Nat.div_le_div_right (Nat.le_succ _))



open Classical in
/-- At most `9 q / S_skew²` residues `r mod q` are skewed (PDF p. 32, with constant 9
in place of 4). -/
theorem skew_card {q : ℕ} (hS : 1 ≤ P.Sskew) (hq : q.Prime) :
    (((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card : ℝ) ≤
      9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) := by
  set T : ℝ := (q : ℝ) / (P.Sskew : ℝ) ^ 2 with hT
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hS1 : (1 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
  have hT0 : 0 ≤ T := by positivity
  have hTq : T ≤ q := by
    rw [hT, div_le_iff₀ (by positivity)]
    have := one_le_pow₀ (n := 2) hS1
    nlinarith
  set S := (Finset.range q).filter fun r => ¬ P.NonSkewed q r with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨r0, hr0⟩
  · rw [h]; simp; positivity
  have hw : ∀ r ∈ S, ∃ w : ℤ × ℤ, w ≠ 0 ∧ (q : ℤ) ∣ w.1 - (r : ℤ) * w.2 ∧
      ((nsq w : ℤ) : ℝ) < T := by
    intro r hr
    have := (Finset.mem_filter.1 hr).2
    unfold Params.NonSkewed at this
    push Not at this
    obtain ⟨w, h0, h1, h2⟩ := this
    exact ⟨w, h0, h1, h2⟩
  choose! f hf using hw
  have hnsq1 : ∀ w : ℤ × ℤ, w ≠ 0 → (1 : ℤ) ≤ nsq w := by
    intro w hw0
    unfold nsq
    rcases w with ⟨a, b⟩
    by_cases ha : a = 0
    · have : b ≠ 0 := by rintro rfl; exact hw0 (by simp [ha])
      have := sq_pos_of_ne_zero this
      have := sq_nonneg a
      simp only; omega
    · have := sq_pos_of_ne_zero ha
      have := sq_nonneg b
      simp only; omega
  obtain ⟨hw00, -, hw0T⟩ := hf r0 hr0
  have hT1 : 1 < T := by
    have : (1 : ℝ) ≤ ((nsq (f r0) : ℤ) : ℝ) := by exact_mod_cast hnsq1 (f r0) hw00
    linarith
  set m : ℤ := ⌊√T⌋ with hm
  have hsT1 : 1 ≤ √T := by rw [Real.one_le_sqrt]; exact hT1.le
  have hm0 : 0 ≤ m := Int.floor_nonneg.2 (Real.sqrt_nonneg _)
  have hmT : (m : ℝ) ≤ √T := Int.floor_le _
  have hcard : (((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)).card : ℝ) ≤ 9 * T := by
    rw [Finset.card_product, Int.card_Icc]
    have : ((m + 1 - -m).toNat : ℝ) = 2 * (m : ℝ) + 1 := by
      have : ((m + 1 - -m).toNat : ℤ) = 2 * m + 1 := by omega
      rw [← Int.cast_natCast ((m + 1 - -m).toNat), this]
      push_cast; ring
    push_cast
    rw [this]
    have h3 : 2 * (m : ℝ) + 1 ≤ 3 * √T := by linarith
    have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    have h4 : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    calc (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ (3 * √T) * (3 * √T) :=
          mul_le_mul h3 h3 h4 (by positivity)
      _ = 9 * (√T) ^ 2 := by ring
      _ = 9 * T := by rw [Real.sq_sqrt hT0]
  refine le_trans ?_ hcard
  have key := Finset.card_le_card_of_injOn (s := S)
    (t := (Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)) f ?_ ?_
  · exact_mod_cast key
  · intro r hr
    obtain ⟨-, -, hlt⟩ := hf r hr
    set w := f r
    have hb : ∀ x : ℤ, (x : ℝ) ^ 2 < T → -m ≤ x ∧ x ≤ m := by
      intro x hx
      have : |(x : ℝ)| ≤ √T := by
        apply Real.abs_le_sqrt; exact hx.le
      have h2 : |x| ≤ m := by
        rw [hm]; apply Int.le_floor.2; rw [Int.cast_abs]; exact this
      exact abs_le.1 h2
    have e1 : w.1 ^ 2 ≤ nsq w := by unfold nsq; nlinarith [sq_nonneg w.2]
    have e2 : w.2 ^ 2 ≤ nsq w := by unfold nsq; nlinarith [sq_nonneg w.1]
    have c1 : ((w.1 : ℤ) : ℝ) ^ 2 < T := by
      have : ((w.1 ^ 2 : ℤ) : ℝ) ≤ ((nsq w : ℤ) : ℝ) := by exact_mod_cast e1
      push_cast at this; linarith
    have c2 : ((w.2 : ℤ) : ℝ) ^ 2 < T := by
      have : ((w.2 ^ 2 : ℤ) : ℝ) ≤ ((nsq w : ℤ) : ℝ) := by exact_mod_cast e2
      push_cast at this; linarith
    have := hb _ c1
    have := hb _ c2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    tauto
  · intro r hr r' hr' heq
    have hrS := Finset.mem_coe.1 hr
    have hrS' := Finset.mem_coe.1 hr'
    obtain ⟨hw0, hd, hlt⟩ := hf r hrS
    obtain ⟨-, hd', -⟩ := hf r' hrS'
    rw [← heq] at hd'
    set w := f r
    have hr_lt : r < q := Finset.mem_range.1 (Finset.mem_filter.1 hrS).1
    have hr'_lt : r' < q := Finset.mem_range.1 (Finset.mem_filter.1 hrS').1
    have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have hdd : (q : ℤ) ∣ ((r' : ℤ) - r) * w.2 := by
      have := dvd_sub hd hd'
      have e : w.1 - (r : ℤ) * w.2 - (w.1 - (r' : ℤ) * w.2) = ((r' : ℤ) - r) * w.2 := by ring
      rwa [e] at this
    by_cases h2 : (q : ℤ) ∣ w.2
    · exfalso
      have h1 : (q : ℤ) ∣ w.1 := by
        have := dvd_add hd (dvd_mul_of_dvd_right h2 (r : ℤ))
        simpa using this
      have hge : (q : ℤ) ^ 2 ≤ nsq w := by
        by_cases ha : w.1 = 0
        · have hb0 : w.2 ≠ 0 := by
            intro hb; exact hw0 (Prod.ext ha hb)
          have := Int.le_of_dvd (abs_pos.2 hb0) ((dvd_abs _ _).2 h2)
          have h3 : (q : ℤ) ^ 2 ≤ w.2 ^ 2 := by
            rw [← sq_abs w.2]; exact pow_le_pow_left₀ (by positivity) this 2
          unfold nsq; nlinarith [sq_nonneg w.1]
        · have := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 h1)
          have h3 : (q : ℤ) ^ 2 ≤ w.1 ^ 2 := by
            rw [← sq_abs w.1]; exact pow_le_pow_left₀ (by positivity) this 2
          unfold nsq; nlinarith [sq_nonneg w.2]
      have : ((q : ℝ)) ^ 2 ≤ ((nsq w : ℤ) : ℝ) := by exact_mod_cast hge
      have : (q : ℝ) < T := by nlinarith
      linarith
    · have h3 := (hpz.dvd_or_dvd hdd).resolve_right h2
      have h4 : (r' : ℤ) - r = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h3
        rw [abs_lt]; constructor <;> omega
      omega



theorem block_card_ge {s : ℕ} (hs : s < P.nG) : (P.G + 1) / P.nG ≤ (P.block s).card := by
  have hn := P.nG_pos
  set k0 := (s * (P.G + 1) + P.nG - 1) / P.nG with hk0
  have hdm := Nat.div_add_mod (s * (P.G + 1) + P.nG - 1) P.nG
  have hml := Nat.mod_lt (s * (P.G + 1) + P.nG - 1) hn
  rw [← hk0] at hdm
  have hk1 : s * (P.G + 1) ≤ k0 * P.nG := by
    rw [mul_comm k0]; omega
  have hk2 : k0 * P.nG ≤ s * (P.G + 1) + P.nG - 1 := Nat.div_mul_le_self _ _
  clear hdm hml hk0
  clear_value k0
  have := Finset.card_le_card_of_injOn (s := Finset.range ((P.G + 1) / P.nG)) (t := P.block s)
    (fun t => P.G + k0 + t) ?_ ?_
  · simpa using this
  · intro t ht
    simp only [Finset.coe_range, Set.mem_Iio] at ht
    have ht' : (t + 1) * P.nG ≤ P.G + 1 := (Nat.le_div_iff_mul_le hn).1 ht
    have e1 : (k0 + t) * P.nG = k0 * P.nG + t * P.nG := add_mul _ _ _
    have e2 : (t + 1) * P.nG = t * P.nG + P.nG := by ring
    have e3 : (s + 1) * (P.G + 1) = s * (P.G + 1) + P.G + 1 := by ring
    have hlo : s * (P.G + 1) ≤ (k0 + t) * P.nG := by omega
    have hhi : (k0 + t) * P.nG < (s + 1) * (P.G + 1) := by omega
    have hkG : k0 + t ≤ P.G := by
      have h1 : (s + 1) * (P.G + 1) ≤ P.nG * (P.G + 1) := Nat.mul_le_mul_right _ hs
      have h2 : (k0 + t) * P.nG < (P.G + 1) * P.nG := by rw [mul_comm (P.G + 1)]; omega
      have := Nat.lt_of_mul_lt_mul_right h2
      omega
    rw [Finset.mem_coe]
    beta_reduce
    unfold block
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    unfold blockIdx
    have : P.G + k0 + t - P.G = k0 + t := by omega
    rw [this]
    exact Nat.div_eq_of_lt_le hlo hhi
  · intro t _ t' _ h
    simp only at h
    omega

theorem card_filter_prod_snd_le (A B : Finset ℕ) (p : ℕ → ℕ → Prop) (K : ℕ)
    [DecidablePred fun g : ℕ × ℕ => p g.1 g.2] [∀ b, DecidablePred fun a => p a b]
    (h : ∀ b ∈ B, (A.filter fun a => p a b).card ≤ K) :
    ((A ×ˢ B).filter fun g => p g.1 g.2).card ≤ B.card * K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := B)]
  · calc _ ≤ ∑ b ∈ B, K := Finset.sum_le_sum fun b hb => ?_
      _ = B.card * K := by simp
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (h b hb)
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hg ⊢
      exact ⟨hg.1.1.1, hg.2 ▸ hg.1.2⟩
    · intro g hg g' hg' hgg
      simp only [Finset.mem_coe, Finset.mem_filter] at hg hg'
      exact Prod.ext hgg (hg.2.trans hg'.2.symm)
  · intro g hg
    exact (Finset.mem_product.1 (Finset.mem_filter.1 hg).1).2

theorem card_filter_prod_fst_le (A B : Finset ℕ) (p : ℕ → ℕ → Prop) (K : ℕ)
    [DecidablePred fun g : ℕ × ℕ => p g.1 g.2] [∀ a, DecidablePred fun b => p a b]
    (h : ∀ a ∈ A, (B.filter fun b => p a b).card ≤ K) :
    ((A ×ˢ B).filter fun g => p g.1 g.2).card ≤ A.card * K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)]
  · calc _ ≤ ∑ a ∈ A, K := Finset.sum_le_sum fun a ha => ?_
      _ = A.card * K := by simp
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) (h a ha)
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hg ⊢
      exact ⟨hg.1.1.2, hg.2 ▸ hg.1.2⟩
    · intro g hg g' hg' hgg
      simp only [Finset.mem_coe, Finset.mem_filter] at hg hg'
      exact Prod.ext (hg.2.trans hg'.2.symm) hgg
  · intro g hg
    exact (Finset.mem_product.1 (Finset.mem_filter.1 hg).1).1

open Classical in
/-- Counting skewed / `q`-divisible pairs in a sub-block. -/
theorem eskew_card_le {q : ℕ} (hq : q.Prime) (hS : 1 ≤ P.Sskew) {s : ℕ × ℕ}
    (hs1 : s.1 < P.nG) (hs2 : s.2 < P.nG) (hL : q ≤ (P.G + 1) / P.nG) :
    (((P.subBlock s).filter (P.Eskew q)).card : ℝ) ≤
      (P.subBlock s).card * (4 / q + 18 / (P.Sskew : ℝ) ^ 2) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : 0 < q := hq.pos
  set D := (P.G + 1) / P.nG with hD
  set a := (P.block s.1).card with ha
  set b := (P.block s.2).card with hb
  have haD : D ≤ a := block_card_ge hs1
  have hbD : D ≤ b := block_card_ge hs2
  have cls0 : ∀ c : ZMod q, ((P.block s.1).filter fun x : ℕ => (x : ZMod q) = c).card ≤ D / q + 1 :=
    fun c => card_class_le hq0 (fun x hx y hy hxy => block_diam hx hy hxy) c
  have cls1 : ∀ c : ZMod q, ((P.block s.2).filter fun x : ℕ => (x : ZMod q) = c).card ≤ D / q + 1 :=
    fun c => card_class_le hq0 (fun x hx y hy hxy => block_diam hx hy hxy) c
  have dvd_iff : ∀ x : ℕ, (x : ZMod q) = 0 ↔ q ∣ x := fun x => ZMod.natCast_eq_zero_iff x q
  have qr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hDq : ((D / q + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) / q ∨ True := Or.inr trivial
  have κ0 : ((D / q + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) / q := by
    have h1 : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) / q := Nat.cast_div_le
    have h2 : (D : ℝ) ≤ a := by exact_mod_cast haD
    have h3 : (q : ℝ) ≤ a := by exact_mod_cast hL.trans haD
    push_cast
    rw [le_div_iff₀ qr]
    have : (D : ℝ) / q * q = D := by field_simp
    have h4 : ((D / q : ℕ) : ℝ) * q ≤ D := by
      calc _ ≤ (D : ℝ) / q * q := mul_le_mul_of_nonneg_right h1 qr.le
        _ = D := this
    nlinarith
  have κ1 : ((D / q + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) / q := by
    have h1 : ((D / q : ℕ) : ℝ) ≤ (D : ℝ) / q := Nat.cast_div_le
    have h2 : (D : ℝ) ≤ b := by exact_mod_cast hbD
    have h3 : (q : ℝ) ≤ b := by exact_mod_cast hL.trans hbD
    push_cast
    rw [le_div_iff₀ qr]
    have : (D : ℝ) / q * q = D := by field_simp
    have h4 : ((D / q : ℕ) : ℝ) * q ≤ D := by
      calc _ ≤ (D : ℝ) / q * q := mul_le_mul_of_nonneg_right h1 qr.le
        _ = D := this
    nlinarith
  -- the three pieces
  set Sk := (Finset.range q).filter fun r => ¬ P.NonSkewed q r with hSk
  set A := (P.subBlock s).filter fun g => q ∣ g.1 with hA
  set B := (P.subBlock s).filter fun g => q ∣ g.2 with hB
  set C := Sk.biUnion fun r => (P.subBlock s).filter fun g => (g.1 : ZMod q) = (r : ZMod q) * g.2
    with hC
  have hsub : (P.subBlock s).filter (P.Eskew q) ⊆ (A ∪ B) ∪ C := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨hgI, hE⟩ := hg
    unfold Eskew at hE
    by_cases hd : q ∣ g.1 * g.2
    · rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hgI, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h⟩))
    · have hsk := hE.resolve_left hd
      have hg2 : ¬ q ∣ g.2 := fun h => hd (Dvd.dvd.mul_left h _)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨rrat g.1 g.2 q, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hsk⟩
        unfold rrat; exact ZMod.val_lt _
      · refine Finset.mem_filter.2 ⟨hgI, ?_⟩
        unfold rrat
        rw [ZMod.natCast_zmod_val]
        have : (g.2 : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact hg2
        field_simp
  have cardA : A.card ≤ b * (D / q + 1) := by
    have := card_filter_prod_snd_le (P.block s.1) (P.block s.2) (fun x _ => q ∣ x) (D / q + 1)
      (fun b' _ => by
        show ((P.block s.1).filter fun x => q ∣ x).card ≤ _
        rw [Finset.filter_congr (fun x _ => (dvd_iff x).symm)]
        exact cls0 0)
    exact this
  have cardB : B.card ≤ a * (D / q + 1) := by
    have := card_filter_prod_fst_le (P.block s.1) (P.block s.2) (fun _ y => q ∣ y) (D / q + 1)
      (fun a' _ => by
        show ((P.block s.2).filter fun x => q ∣ x).card ≤ _
        rw [Finset.filter_congr (fun x _ => (dvd_iff x).symm)]
        exact cls1 0)
    exact this
  have cardC : C.card ≤ Sk.card * (b * (D / q + 1)) := by
    refine le_trans Finset.card_biUnion_le ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => b * (D / q + 1)) fun r _ => ?_) (by simp)
    exact card_filter_prod_snd_le (P.block s.1) (P.block s.2)
      (fun x y => (x : ZMod q) = (r : ZMod q) * y) (D / q + 1)
      (fun b' _ => cls0 _)
  have hcard : ((P.subBlock s).filter (P.Eskew q)).card ≤ A.card + B.card + C.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hsk := skew_card (P := P) (q := q) hS hq
  have hkap0 : (0 : ℝ) ≤ ((D / q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hI : ((P.subBlock s).card : ℝ) = a * b := by
    unfold subBlock; rw [Finset.card_product]; push_cast; ring
  rw [hI]
  have hS2 : (0 : ℝ) < (P.Sskew : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
    positivity
  have fA : (A.card : ℝ) ≤ b * (2 * a / q) := by
    calc (A.card : ℝ) ≤ b * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast cardA
      _ ≤ b * (2 * a / q) := mul_le_mul_of_nonneg_left κ0 (Nat.cast_nonneg _)
  have fB : (B.card : ℝ) ≤ a * (2 * b / q) := by
    calc (B.card : ℝ) ≤ a * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast cardB
      _ ≤ a * (2 * b / q) := mul_le_mul_of_nonneg_left κ1 (Nat.cast_nonneg _)
  have fC : (C.card : ℝ) ≤ 9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) * (b * (2 * a / q)) := by
    calc (C.card : ℝ) ≤ Sk.card * (b * ((D / q + 1 : ℕ) : ℝ)) := by exact_mod_cast cardC
      _ ≤ 9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) * (b * (2 * a / q)) := by
        apply mul_le_mul hsk
        · exact mul_le_mul_of_nonneg_left κ0 (Nat.cast_nonneg _)
        · positivity
        · positivity
  have hfin : (a : ℝ) * b * (4 / q + 18 / (P.Sskew : ℝ) ^ 2) =
      b * (2 * a / q) + a * (2 * b / q) + 9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) * (b * (2 * a / q)) := by
    field_simp
    ring
  have hc : (((P.subBlock s).filter (P.Eskew q)).card : ℝ) ≤ A.card + B.card + C.card := by
    exact_mod_cast hcard
  linarith



theorem two_pow_le_of_log {x : ℝ} (k : ℕ) (hx : 0 < x) (h : (k : ℝ) ≤ log x) : (2 : ℝ) ^ k ≤ x := by
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    _ = exp k := by rw [← exp_nat_mul]; simp
    _ ≤ exp (log x) := exp_le_exp.2 h
    _ = x := exp_log hx

/-- Numerical facts for the skew step: `S_skew ≥ 2000`, `q ≥ 2²⁰`, and `q ≤ ⌊(G+1)/M_G⌋`. -/
theorem skew_numerics (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes) :
    2000 ≤ P.Sskew ∧ 2 ^ 20 ≤ q ∧ q ≤ (P.G + 1) / P.nG := by
  have hq' := Finset.mem_filter.1 hq
  have hqI := Finset.mem_Ioc.1 hq'.1
  obtain ⟨hQ160, hQlo, hQhi⟩ := Q0_facts hP hL
  obtain ⟨hGlo, -, hG0⟩ := G_log hP hL
  obtain ⟨e1, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hΛ13 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hlam
  have hΛ : 10 ^ 10 ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have hΛ13_23 : Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  -- S_skew
  have hS : 2000 ≤ P.Sskew := by
    have herr := abs_le.1 hP.Λ13h_err
    have hsm : ((2 : ℝ)⁻¹) ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨h0, h1, -⟩ := expWin_log hP.Sskew_win (by linarith)
    have : (2 : ℝ) ^ 11 ≤ P.Sskew := two_pow_le_of_log 11 h0 (by push_cast; linarith)
    have h2 : (2000 : ℝ) ≤ P.Sskew := by linarith [show (2 : ℝ) ^ 11 = 2048 by norm_num]
    exact_mod_cast h2
  have hQ0pos : (0 : ℝ) < P.Q0 := by linarith
  have hQ0big : (2 : ℝ) ^ 21 ≤ P.Q0 := two_pow_le_of_log 21 hQ0pos (by push_cast; linarith)
  have hq2 : P.Q0 < 2 * q := by
    have : P.Q0 / 2 < q := hqI.1
    omega
  have hqbig : 2 ^ 20 ≤ q := by
    have : (2 : ℝ) ^ 21 ≤ P.Q0 := hQ0big
    have h3 : 2 ^ 21 ≤ P.Q0 := by exact_mod_cast this
    omega
  refine ⟨hS, hqbig, ?_⟩
  -- q ≤ Q0 ≤ (G+1)/nG
  have hqQ : q ≤ P.Q0 := hqI.2
  refine hqQ.trans ?_
  rw [Nat.le_div_iff_mul_le P.nG_pos]
  set t := log (log (P.N : ℝ)) with ht
  have hlam2 := hL.lamloglog
  have hnG : (P.nG : ℝ) ≤ exp (30 * t ^ 2 + 1) := by
    unfold nG MG
    have h1 := Nat.ceil_lt_add_one (exp_pos (30 * log (log (P.N : ℝ)) ^ 2)).le
    have h2 : (1 : ℝ) ≤ exp (30 * log (log (P.N : ℝ)) ^ 2) := one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    rw [exp_add]
    nlinarith [exp_pos (30 * log (log (P.N : ℝ)) ^ 2)]
  have hG : exp (3 * Lambda23 (P.N : ℝ) - 5) ≤ P.G := by
    calc exp (3 * Lambda23 (P.N : ℝ) - 5) ≤ exp (log (P.G : ℝ)) := exp_le_exp.2 hGlo
      _ = P.G := exp_log hG0
  have ht1 : 30 * t ^ 2 + 1 ≤ Lambda23 (P.N : ℝ) := by
    have hl := hL.loglog
    have : 30 * t ^ 2 + 1 ≤ 30 * (t + 1) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t + 1)]
    have h5 : 30 * (t + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := by nlinarith [sq_nonneg (t + 1)]
    linarith
  have hQexp : (P.Q0 : ℝ) ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) := by
    calc (P.Q0 : ℝ) = exp (log (P.Q0 : ℝ)) := (exp_log hQ0pos).symm
      _ ≤ _ := exp_le_exp.2 hQhi
  have hreal : (P.Q0 : ℝ) * P.nG ≤ P.G := by
    calc (P.Q0 : ℝ) * P.nG ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) *
          exp (30 * t ^ 2 + 1) :=
          mul_le_mul hQexp hnG (Nat.cast_nonneg _) (exp_pos _).le
      _ = exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) + (30 * t ^ 2 + 1)) := (exp_add _ _).symm
      _ ≤ exp (3 * Lambda23 (P.N : ℝ) - 5) := exp_le_exp.2 (by linarith)
      _ ≤ P.G := hG
  have : P.Q0 * P.nG ≤ P.G := by exact_mod_cast hreal
  omega

/-- `Q₀³ ≤ ⌊(G+1)/M_G⌋`: the blocks are long enough for the moduli `q₀p²` of the pruning step. -/
theorem Q0_cube_le (hP : P.Spec) (hL : LargeN P.N) : P.Q0 ^ 3 ≤ (P.G + 1) / P.nG := by
  obtain ⟨hQ160, hQlo, hQhi⟩ := Q0_facts hP hL
  obtain ⟨hGlo, -, hG0⟩ := G_log hP hL
  obtain ⟨e1, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hΛ13 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hlam
  have hΛ : 10 ^ 10 ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have hΛ13_23 : Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have hQ0pos : (0 : ℝ) < P.Q0 := by linarith
  rw [Nat.le_div_iff_mul_le P.nG_pos]
  set t := log (log (P.N : ℝ)) with ht
  have hlam2 := hL.lamloglog
  have hnG : (P.nG : ℝ) ≤ exp (30 * t ^ 2 + 1) := by
    unfold nG MG
    have h1 := Nat.ceil_lt_add_one (exp_pos (30 * log (log (P.N : ℝ)) ^ 2)).le
    have h2 : (1 : ℝ) ≤ exp (30 * log (log (P.N : ℝ)) ^ 2) := one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    rw [exp_add]
    nlinarith [exp_pos (30 * log (log (P.N : ℝ)) ^ 2)]
  have hG : exp (3 * Lambda23 (P.N : ℝ) - 5) ≤ P.G := by
    calc exp (3 * Lambda23 (P.N : ℝ) - 5) ≤ exp (log (P.G : ℝ)) := exp_le_exp.2 hGlo
      _ = P.G := exp_log hG0
  have ht1 : 30 * t ^ 2 + 1 ≤ Lambda23 (P.N : ℝ) := by
    have hl := hL.loglog
    have : 30 * t ^ 2 + 1 ≤ 30 * (t + 1) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t + 1)]
    have h5 : 30 * (t + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := by nlinarith [sq_nonneg (t + 1)]
    linarith
  have hQexp : (P.Q0 : ℝ) ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) := by
    calc (P.Q0 : ℝ) = exp (log (P.Q0 : ℝ)) := (exp_log hQ0pos).symm
      _ ≤ _ := exp_le_exp.2 hQhi
  have hQ3 : (P.Q0 : ℝ) ^ 3 ≤ exp (3 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ))) := by
    calc (P.Q0 : ℝ) ^ 3 ≤ exp ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hQ0pos.le hQexp 3
      _ = exp (3 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ))) := by
          rw [← exp_nat_mul]; norm_num
  have hreal : (P.Q0 : ℝ) ^ 3 * P.nG ≤ P.G := by
    calc (P.Q0 : ℝ) ^ 3 * P.nG ≤ exp (3 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ))) *
          exp (30 * t ^ 2 + 1) :=
          mul_le_mul hQ3 hnG (Nat.cast_nonneg _) (exp_pos _).le
      _ = exp (3 * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) + (30 * t ^ 2 + 1)) :=
          (exp_add _ _).symm
      _ ≤ exp (3 * Lambda23 (P.N : ℝ) - 5) := exp_le_exp.2 (by linarith)
      _ ≤ P.G := hG
  have : P.Q0 ^ 3 * P.nG ≤ P.G := by exact_mod_cast hreal
  exact this.trans (Nat.le_succ _)

/-- For `(a, b) ∈ B*_{q₀}`: `B^{0.99} ≤ ȳ_{a,b} ≤ Q₀` (`TunedGood` of the rational case at any
point of the sub-block). -/
theorem tbar_range (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (P.B : ℝ) ^ (0.99 : ℝ) ≤ ((P.tbar q s w).2 : ℝ) ∧ (P.tbar q s w).2 ≤ P.Q0 := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  obtain ⟨-, -, hqD⟩ := skew_numerics hP hL hq'
  simp only [admPrimes, halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hD : 0 < (P.G + 1) / P.nG := lt_of_lt_of_le hqp.pos hqD
  obtain ⟨g0, hg0m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (block_card_ge hs1))
  obtain ⟨g1, hg1m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (block_card_ge hs2))
  have hgs : (g0, g1) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  have hw' := Finset.mem_filter.1 hw
  have e := (hw'.2.2.2.2 (g0, g1) hgs).symm
  have hT := rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  rw [e]
  obtain ⟨-, -, -, -, h5, h6, -, -, -⟩ := hT
  exact ⟨h5, h6⟩

/-- `L_N(1/3, −0.17) ≤ ½ (5 u₀ ln y)^{−4u₀}` when `4u₀ ≤ 0.16 Υ` (rational case; same proof as
`lemma_3_5_3_Lbound` with `0.96 → 0.16`). -/
theorem nu_rat_Lbound (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hB : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) (hyQ : y ≤ P.Q0) (hu : (10 : ℝ) ≤ u)
    (h4u : 4 * (u : ℝ) ≤ 0.16 * Ups (P.N : ℝ)) :
    L13 P.N (-0.17) ≤ (1 / 2) * (5 * (u : ℝ) * log (y : ℝ)) ^ (-(4 * (u : ℝ))) := by
  have hU : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  have hlam : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith [hL.loglog]
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith
  have hB2 : (1 : ℝ) < P.B := by
    have h2 : ((2 ^ 100 : ℕ) : ℝ) ≤ P.B := Nat.cast_le.2 (B_ge hP hL)
    have h1 : (1 : ℝ) < ((2 ^ 100 : ℕ) : ℝ) := Nat.one_lt_cast.2 (Nat.one_lt_two_pow (by norm_num))
    linarith
  have hy1 : (1 : ℝ) < y :=
    lt_of_lt_of_le (Real.one_lt_rpow hB2 (by norm_num)) hB
  have hylog : 0 < log (y : ℝ) := Real.log_pos hy1
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  obtain ⟨hr1, -, hr40, -, -, -, hup⟩ := logQ0_bounds hP (by linarith) hL.pow
  have hlogy : log (y : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log (by linarith) hyQ'
  have e1 : (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right hr1 hylog.le
  have e2 : 2 * (P.r0 : ℝ) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
    mul_le_mul_of_nonneg_left hlogy (by positivity)
  have h5u : 5 * (u : ℝ) ≤ 3 * Ups (P.N : ℝ) - 3 := by linarith
  have e3 : 5 * (u : ℝ) * log (y : ℝ) ≤ (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right h5u hylog.le
  have hx : 5 * (u : ℝ) * log (y : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hx0 : 0 < 5 * (u : ℝ) * log (y : ℝ) := mul_pos (by linarith) hylog
  have hz : (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤ (log (P.N : ℝ)) ^ (4 * (u : ℝ)) :=
    Real.rpow_le_rpow hx0.le hx (by positivity)
  have hzpos : 0 < (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) :=
    Ups_mul_loglog (by linarith)
  have hexp : (log (P.N : ℝ)) ^ (4 * (u : ℝ)) ≤ exp (0.16 * Lambda13 (P.N : ℝ)) := by
    rw [Real.rpow_def_of_pos hlogN0]
    apply Real.exp_le_exp.2
    rw [← hΛ]
    nlinarith [mul_le_mul_of_nonneg_left h4u hll0]
  have hb : 2 ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
    have := Real.add_one_le_exp (0.01 * Lambda13 (P.N : ℝ))
    linarith
  have ha0 : 0 < exp (0.16 * Lambda13 (P.N : ℝ)) := Real.exp_pos _
  have hab : exp (0.17 * Lambda13 (P.N : ℝ)) =
      exp (0.16 * Lambda13 (P.N : ℝ)) * exp (0.01 * Lambda13 (P.N : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2z : 2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤
      exp (0.17 * Lambda13 (P.N : ℝ)) := by
    rw [hab]
    have h1 := mul_le_mul_of_nonneg_right hb ha0.le
    linarith
  have hinv := inv_anti₀ (by linarith [hzpos]) h2z
  unfold L13
  rw [Real.rpow_neg hx0.le]
  have : exp (-0.17 * Lambda13 (P.N : ℝ)) = (exp (0.17 * Lambda13 (P.N : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [this]
  calc (exp (0.17 * Lambda13 (P.N : ℝ)))⁻¹
      ≤ (2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := hinv
    _ = 1 / 2 * ((5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := by
        rw [mul_inv]; ring

/-- The lower-left corner `G + ⌈s(G+1)/M_G⌉` of the block `I^{(s)}` lies in `[G, 2G]`. -/
theorem blockStart_range (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes) {s : ℕ}
    (hs : s < P.nG) : P.G ≤ P.blockStart s ∧ P.blockStart s ≤ 2 * P.G := by
  obtain ⟨-, hqbig, hqD⟩ := skew_numerics hP hL hq
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hn := P.nG_pos
  have h1 : q * P.nG ≤ P.G + 1 := (Nat.le_div_iff_mul_le hn).1 hqD
  have h2 : 1048576 * P.nG ≤ q * P.nG := Nat.mul_le_mul_right _ h20
  have h3 : 2 * P.nG ≤ P.G + 2 := by omega
  unfold blockStart
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hk : (s * (P.G + 1) + P.nG - 1) / P.nG ≤ P.G := by
    apply Nat.div_le_of_le_mul
    have h : (s + 1) * (P.G + 1) ≤ P.nG * (P.G + 1) := Nat.mul_le_mul_right _ hs
    have e1 : (s + 1) * (P.G + 1) = s * (P.G + 1) + P.G + 1 := by ring
    have e2 : P.nG * (P.G + 1) = P.nG * P.G + P.nG := by ring
    omega
  omega

/-- `E_q < q` for `B < q ≤ Q₀` (from `E_q ≤ q / L_N(1/3, 6.9)`). -/
theorem Efun_lt (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    (P.Efun q : ℝ) < q := by
  obtain ⟨-, -, hE0⟩ := E_log hP hL hBq hqQ
  have hEq := E_le hP hL hBq hqQ
  have hlam := hL.lam
  have hL1 : (1 : ℝ) < L13 P.N 6.9 := by
    unfold L13
    have := add_one_le_exp (6.9 * Lambda13 (P.N : ℝ))
    linarith
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  rw [le_div_iff₀ (by linarith)] at hEq
  have := mul_lt_mul_of_pos_left hL1 hEpos
  linarith

/-- The sub-block of a local setting is nonempty and lies in `[G, 2G]²`. -/
theorem exists_mem_subBlock (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    ∃ g ∈ P.subBlock s, P.G ≤ g.1 ∧ g.1 ≤ 2 * P.G ∧ P.G ≤ g.2 ∧ g.2 ≤ 2 * P.G := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, -, hqD⟩ := skew_numerics hP hL hq'
  have hD : 0 < (P.G + 1) / P.nG := lt_of_lt_of_le hqp.pos hqD
  obtain ⟨g0, hg0m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (block_card_ge hs1))
  obtain ⟨g1, hg1m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (block_card_ge hs2))
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  exact ⟨(g0, g1), Finset.mem_product.2 ⟨hg0m, hg1m⟩, hg0, hg0', hg1, hg1'⟩

/-- `0 ≤ Y_{a,b} ≤ 1` for `(a, b) ∈ B*_{q₀}` (Lemma 3.5(1): `w̃ ≤ 1`). -/
theorem Yab_mem (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g : ℕ × ℕ) :
    0 ≤ P.Yab q s w g ∧ P.Yab q s w g ≤ 1 := by
  obtain ⟨g', hgs, hg0, hg0', hg1, hg1'⟩ := exists_mem_subBlock hP hL hs
  obtain ⟨-, hadm, -, -⟩ := hs
  simp only [admPrimes, halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hw' := Finset.mem_filter.1 hw
  have e := (hw'.2.2.2.2 g' hgs).symm
  have hT := rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  have hb := hT.bounds hP hL
  have hb' : 2 ^ 100 ≤ (P.tbar q s w).2 ∧ 10 ≤ (P.tbar q s w).1 := by
    rw [e]; exact hb
  obtain ⟨hy, hu⟩ := hb'
  unfold Yab
  split_ifs
  · exact ⟨(Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _),
      ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Two points of `B*` with `q₀ ∤ det` never contribute to the same `g`: both `Y`'s nonzero forces
`q₀ ∣ g₁ det`, hence `q₀ ∣ det` as `q₀ ∤ g₀ g₁`. -/
theorem Yab_mul_eq_zero {q : ℕ} (hqp : q.Prime) (s : ℕ × ℕ) {w w' : ℤ × ℤ} (g : ℕ × ℕ)
    (hdet : ¬ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) : P.Yab q s w g * P.Yab q s w' g = 0 := by
  by_contra hne
  have h1 : P.Yab q s w g ≠ 0 := left_ne_zero_of_mul hne
  have h2 : P.Yab q s w' g ≠ 0 := right_ne_zero_of_mul hne
  unfold Yab at h1 h2
  by_cases c1 : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
  · by_cases c2 : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w'.1 * g.2 - w'.2 * g.1
    · have e : (w.1 * w'.2 - w.2 * w'.1) * (g.2 : ℤ) =
          w'.2 * (w.1 * g.2 - w.2 * g.1) - w.2 * (w'.1 * g.2 - w'.2 * g.1) := by ring
      have hd : (q : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) * g.2 := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right c1.2 _) (dvd_mul_of_dvd_right c2.2 _)
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd hd with h | h
      · exact hdet h
      · have : q ∣ g.2 := Int.natCast_dvd_natCast.1 h
        exact c1.1 (dvd_mul_of_dvd_right this _)
    · rw [if_neg c2] at h2; exact h2 rfl
  · rw [if_neg c1] at h1; exact h1 rfl

theorem blockIdx_mono {x y : ℕ} (h : x ≤ y) : P.blockIdx x ≤ P.blockIdx y := by
  unfold blockIdx
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))

/-- The blocks are intervals. -/
theorem block_convex {s x y z : ℕ} (hx : x ∈ P.block s) (hz : z ∈ P.block s) (hxy : x ≤ y)
    (hyz : y ≤ z) : y ∈ P.block s := by
  unfold block at hx hz ⊢
  rw [Finset.mem_filter] at hx hz ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hz1, hz2⟩ := hz
  have hx1' := Finset.mem_Icc.1 hx1
  have hz1' := Finset.mem_Icc.1 hz1
  refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  have h1 := blockIdx_mono (P := P) hxy
  have h2 := blockIdx_mono (P := P) hyz
  omega

theorem block_eq_Icc {s : ℕ} (hne : (P.block s).Nonempty) :
    P.block s = Finset.Icc ((P.block s).min' hne) ((P.block s).max' hne) := by
  ext y
  rw [Finset.mem_Icc]
  constructor
  · intro hy; exact ⟨Finset.min'_le _ _ hy, Finset.le_max' _ _ hy⟩
  · rintro ⟨h1, h2⟩
    exact block_convex (Finset.min'_mem _ hne) (Finset.max'_mem _ hne) h1 h2

/-- Along the progression `g₁ = c + q k` of valid second coordinates, `Y_{a,b}` is the weight of
`z = z_c + a k`; so a symmetric window of the progression is dominated by the fibre sum. -/
theorem Yab_window_lower {q : ℕ} (hqp : q.Prime) {s : ℕ × ℕ} {w : ℤ × ℤ} {g0 c R m z0 : ℕ}
    (hg0 : ¬ q ∣ g0) (hb : ¬ (q : ℤ) ∣ w.2) (hm : w.1 = (m : ℤ))
    (hc : (q : ℤ) ∣ w.1 * c - w.2 * g0)
    (hmem : ∀ k ≤ 2 * R, c + q * k ∈ P.block s.2)
    (hz : (z0 : ℤ) = zab g0 c q w + m * R)
    (hnn : ∀ g1, 0 ≤ P.Yab q s w (g0, g1)) :
    ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (wt (P.tbar q s w).2 (P.tbar q s w).1 ((z0 : ℤ) + m * t) : ℝ) ≤
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
  classical
  have hq0 : 0 < q := hqp.pos
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqz := Nat.prime_iff_prime_int.1 hqp
  have hY : ∀ k : ℕ, P.Yab q s w (g0, c + q * k) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g0 c q w + m * k) : ℝ) := by
    intro k
    have hcq : ¬ q ∣ c := by
      intro h
      have h1 : (q : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.2 h
      have h2 : (q : ℤ) ∣ w.2 * g0 := by
        have := dvd_sub (dvd_mul_of_dvd_right h1 w.1) hc
        have e : w.1 * c - (w.1 * c - w.2 * g0) = w.2 * g0 := by ring
        rwa [e] at this
      rcases hqz.dvd_or_dvd h2 with h3 | h3
      · exact hb h3
      · exact hg0 (Int.natCast_dvd_natCast.1 h3)
    have hc1 : ¬ q ∣ g0 * (c + q * k) := by
      intro h
      rcases (Nat.Prime.dvd_mul hqp).1 h with h1 | h1
      · exact hg0 h1
      · exact hcq ((Nat.dvd_add_left (dvd_mul_right q k)).1 h1)
    have hc2 : (q : ℤ) ∣ w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by
        push_cast; ring
      rw [e]; exact dvd_add hc (dvd_mul_right _ _)
    have hzab : zab g0 (c + q * k) q w = zab g0 c q w + m * k := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (w.1 * k) * q := by
        push_cast; ring
      unfold zab
      rw [e, Int.add_mul_ediv_right _ _ hqne, hm]
    unfold Yab
    split_ifs with h
    · show (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g0 (c + q * k) q w) : ℝ) = _
      rw [hzab]
    · exact (h ⟨hc1, hc2⟩).elim
  have himg : (Finset.range (2 * R + 1)).image (fun k => c + q * k) ⊆ P.block s.2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hq0 (by omega)
  have h1 : ∑ k ∈ Finset.range (2 * R + 1), P.Yab q s w (g0, c + q * k) ≤
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
    rw [← Finset.sum_image (f := fun g1 => P.Yab q s w (g0, g1)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun g1 _ _ => hnn g1
  have hIcc : Finset.Icc (-(R : ℤ)) R =
      (Finset.range (2 * R + 1)).image (fun k : ℕ => (k : ℤ) - R) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(t + R).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (by intro x _ y _ h; simpa using h)]
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hY k]
  have : (z0 : ℤ) + (m : ℤ) * ((k : ℤ) - R) = zab g0 c q w + m * k := by rw [hz]; ring
  rw [this]

/-- The sum of `w̃` over a symmetric window of the progression `z₀ + m t` is the sum of `Y_{a,b}`
along the valid second coordinates `c + q k`, `0 ≤ k ≤ 2R`. -/
theorem Yab_window_eq {q : ℕ} (hqp : q.Prime) {s : ℕ × ℕ} {w : ℤ × ℤ} {g0 c R m z0 : ℕ}
    (hg0 : ¬ q ∣ g0) (hb : ¬ (q : ℤ) ∣ w.2) (hm : w.1 = (m : ℤ))
    (hc : (q : ℤ) ∣ w.1 * c - w.2 * g0)
    (hz : (z0 : ℤ) = zab g0 c q w + m * R) :
    ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (wt (P.tbar q s w).2 (P.tbar q s w).1 ((z0 : ℤ) + m * t) : ℝ) =
      ∑ k ∈ Finset.range (2 * R + 1), P.Yab q s w (g0, c + q * k) := by
  classical
  have hq0 : 0 < q := hqp.pos
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqz := Nat.prime_iff_prime_int.1 hqp
  have hY : ∀ k : ℕ, P.Yab q s w (g0, c + q * k) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g0 c q w + m * k) : ℝ) := by
    intro k
    have hcq : ¬ q ∣ c := by
      intro h
      have h1 : (q : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.2 h
      have h2 : (q : ℤ) ∣ w.2 * g0 := by
        have := dvd_sub (dvd_mul_of_dvd_right h1 w.1) hc
        have e : w.1 * c - (w.1 * c - w.2 * g0) = w.2 * g0 := by ring
        rwa [e] at this
      rcases hqz.dvd_or_dvd h2 with h3 | h3
      · exact hb h3
      · exact hg0 (Int.natCast_dvd_natCast.1 h3)
    have hc1 : ¬ q ∣ g0 * (c + q * k) := by
      intro h
      rcases (Nat.Prime.dvd_mul hqp).1 h with h1 | h1
      · exact hg0 h1
      · exact hcq ((Nat.dvd_add_left (dvd_mul_right q k)).1 h1)
    have hc2 : (q : ℤ) ∣ w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by
        push_cast; ring
      rw [e]; exact dvd_add hc (dvd_mul_right _ _)
    have hzab : zab g0 (c + q * k) q w = zab g0 c q w + m * k := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (w.1 * k) * q := by
        push_cast; ring
      unfold zab
      rw [e, Int.add_mul_ediv_right _ _ hqne, hm]
    unfold Yab
    split_ifs with h
    · show (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g0 (c + q * k) q w) : ℝ) = _
      rw [hzab]
    · exact (h ⟨hc1, hc2⟩).elim
  have hIcc : Finset.Icc (-(R : ℤ)) R =
      (Finset.range (2 * R + 1)).image (fun k : ℕ => (k : ℤ) - R) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(t + R).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (by intro x _ y _ h; simpa using h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hY k]
  have : (z0 : ℤ) + (m : ℤ) * ((k : ℤ) - R) = zab g0 c q w + m * k := by rw [hz]; ring
  rw [this]

end Params

open Classical in
/-- **L4.3 step (skewed residues)** (PDF p. 32): at most `4q₀S_skew^{−2}` residues are
skewed; since `L_G ≫ q₀`, each residue occurs on `I` with probability `q₀^{−1+o(1)}`, so
`Pr_I[q₀ ∣ g₀g₁ or r^{rat}_{q₀} ∉ F^{ns}_{q₀}] ≤ 3/q₀ + 5S_skew^{−2} < 10^{−5}`. -/
theorem lemma_4_3_step_skew : EvParams fun P => ∀ q s, P.LocalSetting q s →
    100000 * (((P.subBlock s).filter (P.Eskew q)).card : ℝ) ≤ (P.subBlock s).card := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs
  subst hPN
  obtain ⟨-, hqadm, hs1, hs2⟩ := hs
  have hq : q ∈ P.halfPrimes := (Finset.mem_filter.1 hqadm).1
  obtain ⟨hS, hqbig, hqD⟩ := Params.skew_numerics hP hL hq
  have hqp : q.Prime := (Finset.mem_filter.1 hq).2
  have h := Params.eskew_card_le hqp (by omega) hs1 hs2 hqD
  have hq1 : (1048576 : ℝ) ≤ q := by exact_mod_cast (show 1048576 ≤ q by norm_num at hqbig; omega)
  have hS1 : (2000 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
  have e1 : 4 / (q : ℝ) ≤ 4 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq1
  have e2 : 18 / (P.Sskew : ℝ) ^ 2 ≤ 18 / 2000 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hS1 2)
  have hc : (4 / (q : ℝ) + 18 / (P.Sskew : ℝ) ^ 2) ≤ 1 / 100000 := by
    have : (4 : ℝ) / 1048576 + 18 / 2000 ^ 2 ≤ 1 / 100000 := by norm_num
    linarith
  have hI : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hc hI
  linarith

/-! ### First moment and pruning: sub-steps (depth 2) -/

namespace Params

variable (P : Params)

open Classical in
/-- Indicator that `g` is counted for the prime `p` in the pruning of `(a, b)`:
`Y_{a,b}(g) ≠ 0` and `p² ∣ z_{a,b}`. -/
noncomputable def pruneInd (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (p : ℕ) (g : ℕ × ℕ) : ℝ :=
  if P.Yab q s w g ≠ 0 ∧ (p : ℤ) ^ 2 ∣ zab g.1 g.2 q w then 1 else 0

theorem pruneInd_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (p : ℕ) (g : ℕ × ℕ) :
    0 ≤ P.pruneInd q s w p g := by
  unfold pruneInd
  split_ifs <;> norm_num

/-- The pruned count is at most the sum of the indicators over `(a, b)` and `p ∈ P(ȳ_{a,b})`
(union bound over `p`). -/
theorem prune_le_sum (q : ℕ) (s : ℕ × ℕ) (g : ℕ × ℕ) :
    (P.Prune q s g : ℝ) ≤
      ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2, P.pruneInd q s w p g := by
  classical
  unfold Params.Prune
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun w hw => ?_
  by_cases h : P.Yab q s w g ≠ 0 ∧
      ∃ p ∈ dyadicPrimes (P.tbar q s w).2, (p : ℤ) ^ 2 ∣ zab g.1 g.2 q w
  · rw [if_pos h]
    obtain ⟨h0, p, hp, hd⟩ := h
    have h1 : P.pruneInd q s w p g = 1 := by
      unfold pruneInd; rw [if_pos ⟨h0, hd⟩]
    calc (1 : ℝ) = P.pruneInd q s w p g := h1.symm
      _ ≤ ∑ p ∈ dyadicPrimes (P.tbar q s w).2, P.pruneInd q s w p g :=
        Finset.single_le_sum (f := fun p => P.pruneInd q s w p g)
          (fun p _ => P.pruneInd_nonneg q s w p g) hp
  · rw [if_neg h]
    exact Finset.sum_nonneg fun p _ => P.pruneInd_nonneg q s w p g

end Params

open Classical in
/-- **L4.3 sub-step (`|B*|`, primitive and non-skewed part)**: the primitive `(a, b) ∈ B_{q₀}`
with `a b⁻¹ mod q₀` non-skewed number at least `E²/55`. Proof: they are the disjoint union over
the non-skewed residues `r` of the primitive points of `Λ_{q₀,r} ∩ B_{q₀}`, each of size
`(1 − o(1))(6/π²)E²/(32q₀)` by L3.6(2) (`lemma_3_6_2`); at most `9q₀/S_skew²` residues are
skewed (`skew_card`); and `6/(32π²) > 1/55`. -/
theorem mu_card_primskew : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (P.Efun q : ℝ) ^ 2 / 55 ≤ (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
      P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ C * L13 P.N (-1 / 2) ≤ 1 / 100) (by
    filter_upwards [eventually_LargeN,
      eventually_polylog_L13_le C 0 (ε := 1 / 2) (η := 1 / 100) (by norm_num) (by norm_num)]
      with N hL hC P hPN _
    subst hPN
    refine ⟨hL, ?_⟩
    have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [e]; simpa using hC)
  refine ⟨max N₁ N₂, fun P hP hN q s hs => ?_⟩
  obtain ⟨hL, hC⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨-, hadm, -, -⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  obtain ⟨hS, -, -⟩ := Params.skew_numerics hP hL hq'
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  haveI : Fact q.Prime := ⟨hqp⟩
  -- the non-skewed residues
  set NS := (Finset.range q).filter fun r => P.NonSkewed q r with hNS
  have hval : ∀ r : ℕ, r < q → ∀ w ∈ P.latBoxPrim q r,
      w ∈ P.Bq q ∧ Int.gcd w.1 w.2 = 1 ∧ ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val = r := by
    intro r hr w hw
    simp only [Params.latBoxPrim, Params.latBox, Finset.mem_filter] at hw
    obtain ⟨⟨hwB, hlam⟩, hg⟩ := hw
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have hb0 : (0 : ℤ) < w.2 := by
      have : (0 : ℝ) < w.2 := by linarith
      exact_mod_cast this
    have hbq : w.2 < (q : ℤ) := by
      have : (w.2 : ℝ) < q := by linarith
      exact_mod_cast this
    have hb : (w.2 : ZMod q) ≠ 0 := by
      intro h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd w.2 q).1 h
      exact absurd (Int.le_of_dvd hb0 this) (not_le.2 hbq)
    have ha : (w.1 : ZMod q) = (r : ZMod q) * (w.2 : ZMod q) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (w.1 - (r : ℤ) * w.2) q).2 hlam
      push_cast at this
      exact sub_eq_zero.1 this
    refine ⟨hwB, hg, ?_⟩
    rw [ha, mul_inv_cancel_right₀ hb]
    exact ZMod.val_natCast_of_lt hr
  -- per residue
  set Y : ℝ := 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hr : ∀ r ∈ NS, (99 / 100) * Y ≤ ((P.latBoxPrim q r).card : ℝ) := by
    intro r hrm
    obtain ⟨hrr, hns⟩ := Finset.mem_filter.1 hrm
    have hrq : r < q := Finset.mem_range.1 hrr
    obtain ⟨-, -, h⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q r hqp hBq hq2 hrq hns
    have hYpos : 0 < Y := by
      rw [hY]
      exact div_pos (mul_pos (div_pos (by norm_num) (by positivity)) (pow_pos hEpos 2))
        (mul_pos (by norm_num) hq0)
    have h' : -(C * L13 (P.N : ℝ) (-1 / 2)) ≤ ((P.latBoxPrim q r).card : ℝ) / Y - 1 :=
      (abs_le.1 h).1
    have hdiv : 1 - 1 / 100 ≤ ((P.latBoxPrim q r).card : ℝ) / Y := by linarith
    rw [le_div_iff₀ hYpos] at hdiv
    linarith
  have hdisj : (NS : Set ℕ).PairwiseDisjoint (fun r => P.latBoxPrim q r) := by
    intro r hrm r' hrm' hne
    refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
    have hrq := Finset.mem_range.1 (Finset.mem_filter.1 hrm).1
    have hrq' := Finset.mem_range.1 (Finset.mem_filter.1 hrm').1
    exact (hval r hrq w h1).2.2.symm.trans (hval r' hrq' w h2).2.2
  have hsub : NS.biUnion (fun r => P.latBoxPrim q r) ⊆
      (P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w hw
    obtain ⟨r, hrm, hwr⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨hrr, hns⟩ := Finset.mem_filter.1 hrm
    obtain ⟨hwB, hg, hv⟩ := hval r (Finset.mem_range.1 hrr) w hwr
    exact Finset.mem_filter.2 ⟨hwB, hg, by rw [hv]; exact hns⟩
  have hcardU : (NS.biUnion (fun r => P.latBoxPrim q r)).card =
      ∑ r ∈ NS, (P.latBoxPrim q r).card := Finset.card_biUnion hdisj
  have hsum : (NS.card : ℝ) * ((99 / 100) * Y) ≤ ∑ r ∈ NS, ((P.latBoxPrim q r).card : ℝ) := by
    have := Finset.card_nsmul_le_sum NS (fun r => ((P.latBoxPrim q r).card : ℝ)) ((99 / 100) * Y) hr
    rwa [nsmul_eq_mul] at this
  -- the number of non-skewed residues
  have hsk := Params.skew_card (P := P) (q := q) (by omega) hqp
  have hcnt : NS.card + ((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card = q := by
    rw [hNS, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcnt' : (NS.card : ℝ) + (((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card : ℝ)
      = q := by exact_mod_cast hcnt
  have hS' : (2000 : ℝ) ≤ P.Sskew := by exact_mod_cast hS
  have hS2 : (q : ℝ) / (P.Sskew : ℝ) ^ 2 ≤ q / 2000 ^ 2 :=
    div_le_div_of_nonneg_left hq0.le (by norm_num) (pow_le_pow_left₀ (by norm_num) hS' 2)
  have hNSge : (99999 / 100000) * (q : ℝ) ≤ NS.card := by linarith
  -- numerics
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hc : (0.6 : ℝ) ≤ 6 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hqY : (q : ℝ) * Y = 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / 32 := by
    have hqne : (q : ℝ) ≠ 0 := hq0.ne'
    rw [hY]; field_simp
  have hTcard : ((NS.biUnion (fun r => P.latBoxPrim q r)).card : ℝ) ≤
      (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hcardU] at hTcard
  push_cast at hTcard
  have h3 : (99999 / 100000) * (q : ℝ) * ((99 / 100) * Y) ≤ (NS.card : ℝ) * ((99 / 100) * Y) :=
    mul_le_mul_of_nonneg_right hNSge (mul_nonneg (by norm_num) hY0)
  have h4 : 0.6 * (P.Efun q : ℝ) ^ 2 ≤ 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have h5 : (99999 / 100000) * (q : ℝ) * ((99 / 100) * Y) =
      (99999 / 100000) * (99 / 100) * ((q : ℝ) * Y) := by ring
  rw [hqY] at h5
  nlinarith [sq_nonneg (P.Efun q : ℝ)]

open Classical in
/-- **L4.3 sub-step (`B_{bad-a}`)** (PDF p. 33): the pairs of `B_{q₀}` whose first
coordinate is divisible by some `f ∈ S_bad` number at most `L_N(1/3,−9.1)E² ≤ E²/1000`
(`|S_bad| ≤ L_N(1/3,1.48)` by L3.6(1); every `f ∈ S_bad` exceeds `y^{3/5} − 1 ≥ B^{0.59} − 1`). -/
theorem mu_card_bada (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
  obtain ⟨N₁, h1⟩ := lemma_3_6_1 hC.largeSieve hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨hNB, hadm, -, -⟩ := hs
  obtain ⟨hSb, -, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hNB
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hB1 : (1 : ℝ) ≤ P.B := by
    have h2 : ((2 ^ 100 : ℕ) : ℝ) ≤ P.B := Nat.cast_le.2 (Params.B_ge hP hL)
    have h1 : (1 : ℝ) < ((2 ^ 100 : ℕ) : ℝ) := Nat.one_lt_cast.2 (Nat.one_lt_two_pow (by norm_num))
    linarith
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  -- every `f ∈ S_bad` is at least `B^{0.59}`
  have hf : ∀ f ∈ P.Sbad, (P.B : ℝ) ^ (0.59 : ℝ) ≤ f := by
    intro f hf
    simp only [Params.Sbad, Finset.mem_biUnion, Finset.mem_filter, Fbad, Finset.mem_Ioc] at hf
    obtain ⟨k, -, ℓ, -, u₀, ⟨-, hadm⟩, ⟨hlo, hhi⟩, -⟩ := hf
    obtain ⟨hBy, -, -, -, -, -⟩ := hadm
    have hy0 : (0 : ℝ) ≤ (P.ygrid k ℓ : ℝ) := Nat.cast_nonneg _
    have h3 := Nat.lt_floor_add_one ((P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5))
    have h2' : ⌊(P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ + 1 ≤ f := hlo
    have h2'' : (⌊(P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℝ) + 1 ≤ f := by exact_mod_cast h2'
    have h4 : ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) ≤ (P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBy (by norm_num)
    have h5 : (P.B : ℝ) ^ (0.59 : ℝ) ≤ ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_mul hB0.le]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    linarith
  -- the count
  set Bd := (P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hBd
  have hsub : Bd ⊆ P.Sbad.biUnion (fun f =>
      (((Finset.Ioc 0 (P.Efun q)).filter fun x => f ∣ x) ×ˢ Finset.range (P.Efun q + 1)).image
        (fun x : ℕ × ℕ => ((x.1 : ℤ), (x.2 : ℤ)))) := by
    intro w hw
    obtain ⟨hwB, f, hfm, hd⟩ := Finset.mem_filter.1 hw
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have ha0 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    have hb0 : 0 ≤ w.2 := by
      have : (0 : ℝ) ≤ (w.2 : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hb0
    have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
    have hnr : (n : ℝ) = (w.2 : ℝ) := by rw [hn, Int.cast_natCast]
    refine Finset.mem_biUnion.2 ⟨f, hfm, Finset.mem_image.2 ⟨(m, n), ?_, ?_⟩⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have : (0 : ℝ) < m := by rw [hmr]; linarith
        exact_mod_cast this
      · have : (m : ℝ) ≤ P.Efun q := by rw [hmr]; exact hb2
        exact_mod_cast this
      · rw [hm] at hd; exact Int.natCast_dvd_natCast.1 hd
      · have : (n : ℝ) < P.Efun q + 1 := by rw [hnr]; linarith
        exact_mod_cast this
    · exact Prod.ext hm.symm hn.symm
  have hcard : Bd.card ≤ ∑ f ∈ P.Sbad, (P.Efun q / f) * (P.Efun q + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun f _ => ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.Ioc_filter_dvd_card_eq_div]
  have hKb : exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) ≤ (P.B : ℝ) ^ (0.59 : ℝ) := by
    rw [Real.rpow_def_of_pos hB0]
    exact exp_le_exp.2 (by linarith)
  have hcardK : (P.Sbad.card : ℝ) * 2000 ≤ (P.B : ℝ) ^ (0.59 : ℝ) := by
    have hSb' : (P.Sbad.card : ℝ) ≤ exp (1.48 * Lambda13 (P.N : ℝ)) := hSb
    have hab : exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) =
        exp (1.48 * Lambda13 (P.N : ℝ)) * exp (9.14 * Lambda13 (P.N : ℝ) - 11.8) := by
      rw [← exp_add]; congr 1; ring
    have h2000 : (2000 : ℝ) ≤ exp (9.14 * Lambda13 (P.N : ℝ) - 11.8) := by
      have := add_one_le_exp (9.14 * Lambda13 (P.N : ℝ) - 11.8)
      linarith
    have hpos := exp_pos (1.48 * Lambda13 (P.N : ℝ))
    have h3 := mul_le_mul_of_nonneg_left h2000 hpos.le
    rw [← hab] at h3
    linarith
  have hKpos : (0 : ℝ) < (P.B : ℝ) ^ (0.59 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have hKne : (P.B : ℝ) ^ (0.59 : ℝ) ≠ 0 := hKpos.ne'
  have hper : ∀ f ∈ P.Sbad, (((P.Efun q / f : ℕ) : ℝ) * (P.Efun q + 1)) ≤
      (P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1) := by
    intro f hfm
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans Nat.cast_div_le ?_
    exact div_le_div_of_nonneg_left hEpos.le hKpos (hf f hfm)
  have hcard' : (Bd.card : ℝ) ≤ P.Sbad.card * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) *
      (P.Efun q + 1)) := by
    calc (Bd.card : ℝ) ≤ ∑ f ∈ P.Sbad, (((P.Efun q / f : ℕ) : ℝ) * (P.Efun q + 1)) := by
          exact_mod_cast hcard
      _ ≤ ∑ _f ∈ P.Sbad, ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1)) :=
          Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- numerics
  have hE1 : (P.Efun q : ℝ) + 1 ≤ 2 * P.Efun q := by linarith
  have hq : (P.Sbad.card : ℝ) * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ)) ≤ P.Efun q / 2000 := by
    have : (P.Sbad.card : ℝ) * 2000 / (P.B : ℝ) ^ (0.59 : ℝ) ≤ 1 := by
      rw [div_le_one hKpos]; exact hcardK
    calc (P.Sbad.card : ℝ) * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ))
        = (P.Sbad.card : ℝ) * 2000 / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q / 2000) := by
          field_simp
      _ ≤ 1 * (P.Efun q / 2000) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  have hfin : (P.Sbad.card : ℝ) * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1)) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
    calc (P.Sbad.card : ℝ) * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1))
        = ((P.Sbad.card : ℝ) * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ))) * (P.Efun q + 1) := by
          ring
      _ ≤ (P.Efun q / 2000) * (2 * P.Efun q) :=
          mul_le_mul hq hE1 (by positivity) (by positivity)
      _ = (P.Efun q : ℝ) ^ 2 / 1000 := by ring
  exact hcard'.trans hfin

open Classical in
/-- **L4.3 sub-step (`B_{bad-a}`, sharp form)** (PDF pp. 33–34): the pairs of
`B_{q₀}` whose first coordinate is divisible by some `f ∈ S_bad` number at most
`L_N(1/3,−9.1)E²` (`|S_bad| ≤ L_N(1/3,1.48)`, every `f ∈ S_bad` exceeds `B^{0.59}`; the proof is
that of `mu_card_bada` with the numerics kept). -/
theorem mu_card_bada_L13 (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) ≤
      L13 P.N (-9.1) * (P.Efun q : ℝ) ^ 2 := by
  obtain ⟨N₁, h1⟩ := lemma_3_6_1 hC.largeSieve hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨hNB, hadm, -, -⟩ := hs
  obtain ⟨hSb, -, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hNB
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hB1 : (1 : ℝ) ≤ P.B := by
    have h2 : ((2 ^ 100 : ℕ) : ℝ) ≤ P.B := Nat.cast_le.2 (Params.B_ge hP hL)
    have h1 : (1 : ℝ) < ((2 ^ 100 : ℕ) : ℝ) := Nat.one_lt_cast.2 (Nat.one_lt_two_pow (by norm_num))
    linarith
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  -- every `f ∈ S_bad` is at least `B^{0.59}`
  have hf : ∀ f ∈ P.Sbad, (P.B : ℝ) ^ (0.59 : ℝ) ≤ f := by
    intro f hf
    simp only [Params.Sbad, Finset.mem_biUnion, Finset.mem_filter, Fbad, Finset.mem_Ioc] at hf
    obtain ⟨k, -, ℓ, -, u₀, ⟨-, hadm⟩, ⟨hlo, hhi⟩, -⟩ := hf
    obtain ⟨hBy, -, -, -, -, -⟩ := hadm
    have hy0 : (0 : ℝ) ≤ (P.ygrid k ℓ : ℝ) := Nat.cast_nonneg _
    have h3 := Nat.lt_floor_add_one ((P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5))
    have h2' : ⌊(P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ + 1 ≤ f := hlo
    have h2'' : (⌊(P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℝ) + 1 ≤ f := by exact_mod_cast h2'
    have h4 : ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) ≤ (P.ygrid k ℓ : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBy (by norm_num)
    have h5 : (P.B : ℝ) ^ (0.59 : ℝ) ≤ ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_mul hB0.le]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    linarith
  -- the count
  set Bd := (P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hBd
  have hsub : Bd ⊆ P.Sbad.biUnion (fun f =>
      (((Finset.Ioc 0 (P.Efun q)).filter fun x => f ∣ x) ×ˢ Finset.range (P.Efun q + 1)).image
        (fun x : ℕ × ℕ => ((x.1 : ℤ), (x.2 : ℤ)))) := by
    intro w hw
    obtain ⟨hwB, f, hfm, hd⟩ := Finset.mem_filter.1 hw
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have ha0 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    have hb0 : 0 ≤ w.2 := by
      have : (0 : ℝ) ≤ (w.2 : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hb0
    have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
    have hnr : (n : ℝ) = (w.2 : ℝ) := by rw [hn, Int.cast_natCast]
    refine Finset.mem_biUnion.2 ⟨f, hfm, Finset.mem_image.2 ⟨(m, n), ?_, ?_⟩⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have : (0 : ℝ) < m := by rw [hmr]; linarith
        exact_mod_cast this
      · have : (m : ℝ) ≤ P.Efun q := by rw [hmr]; exact hb2
        exact_mod_cast this
      · rw [hm] at hd; exact Int.natCast_dvd_natCast.1 hd
      · have : (n : ℝ) < P.Efun q + 1 := by rw [hnr]; linarith
        exact_mod_cast this
    · exact Prod.ext hm.symm hn.symm
  have hcard : Bd.card ≤ ∑ f ∈ P.Sbad, (P.Efun q / f) * (P.Efun q + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun f _ => ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.Ioc_filter_dvd_card_eq_div]
  have hKb : exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) ≤ (P.B : ℝ) ^ (0.59 : ℝ) := by
    rw [Real.rpow_def_of_pos hB0]
    exact exp_le_exp.2 (by linarith)
  have hcardK : (P.Sbad.card : ℝ) * 2000 ≤ (P.B : ℝ) ^ (0.59 : ℝ) := by
    have hSb' : (P.Sbad.card : ℝ) ≤ exp (1.48 * Lambda13 (P.N : ℝ)) := hSb
    have hab : exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) =
        exp (1.48 * Lambda13 (P.N : ℝ)) * exp (9.14 * Lambda13 (P.N : ℝ) - 11.8) := by
      rw [← exp_add]; congr 1; ring
    have h2000 : (2000 : ℝ) ≤ exp (9.14 * Lambda13 (P.N : ℝ) - 11.8) := by
      have := add_one_le_exp (9.14 * Lambda13 (P.N : ℝ) - 11.8)
      linarith
    have hpos := exp_pos (1.48 * Lambda13 (P.N : ℝ))
    have h3 := mul_le_mul_of_nonneg_left h2000 hpos.le
    rw [← hab] at h3
    linarith
  have hKpos : (0 : ℝ) < (P.B : ℝ) ^ (0.59 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have hKne : (P.B : ℝ) ^ (0.59 : ℝ) ≠ 0 := hKpos.ne'
  have hper : ∀ f ∈ P.Sbad, (((P.Efun q / f : ℕ) : ℝ) * (P.Efun q + 1)) ≤
      (P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1) := by
    intro f hfm
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans Nat.cast_div_le ?_
    exact div_le_div_of_nonneg_left hEpos.le hKpos (hf f hfm)
  have hcard' : (Bd.card : ℝ) ≤ P.Sbad.card * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) *
      (P.Efun q + 1)) := by
    calc (Bd.card : ℝ) ≤ ∑ f ∈ P.Sbad, (((P.Efun q / f : ℕ) : ℝ) * (P.Efun q + 1)) := by
          exact_mod_cast hcard
      _ ≤ ∑ _f ∈ P.Sbad, ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) * (P.Efun q + 1)) :=
          Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- numerics
  have hSb' : (P.Sbad.card : ℝ) ≤ exp (1.48 * Lambda13 (P.N : ℝ)) := hSb
  have hE1 : (P.Efun q : ℝ) + 1 ≤ 2 * P.Efun q := by linarith
  have h0 := exp_pos (10.62 * Lambda13 (P.N : ℝ) - 11.8)
  have hEK : (P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) ≤
      (P.Efun q : ℝ) / exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) :=
    div_le_div_of_nonneg_left hEpos.le h0 hKb
  have hA : exp (1.48 * Lambda13 (P.N : ℝ)) / exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) * 2 ≤
      exp (-9.1 * Lambda13 (P.N : ℝ)) := by
    rw [← exp_sub]
    have e : exp (-9.1 * Lambda13 (P.N : ℝ)) =
        exp (1.48 * Lambda13 (P.N : ℝ) - (10.62 * Lambda13 (P.N : ℝ) - 11.8)) *
          exp (0.04 * Lambda13 (P.N : ℝ) - 11.8) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    have h2 : (2 : ℝ) ≤ exp (0.04 * Lambda13 (P.N : ℝ) - 11.8) := by
      linarith [add_one_le_exp (0.04 * Lambda13 (P.N : ℝ) - 11.8)]
    exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hSB0 : (0 : ℝ) ≤ exp (1.48 * Lambda13 (P.N : ℝ)) := (exp_pos _).le
  calc (Bd.card : ℝ) ≤ P.Sbad.card * ((P.Efun q : ℝ) / (P.B : ℝ) ^ (0.59 : ℝ) *
        (P.Efun q + 1)) := hcard'
    _ ≤ exp (1.48 * Lambda13 (P.N : ℝ)) * ((P.Efun q : ℝ) /
        exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) * (P.Efun q + 1)) :=
        mul_le_mul hSb' (mul_le_mul_of_nonneg_right hEK (by positivity)) (by positivity) hSB0
    _ ≤ exp (1.48 * Lambda13 (P.N : ℝ)) * ((P.Efun q : ℝ) /
        exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) * (2 * P.Efun q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 (by positivity)) hSB0
    _ = (exp (1.48 * Lambda13 (P.N : ℝ)) / exp (10.62 * Lambda13 (P.N : ℝ) - 11.8) * 2) *
        (P.Efun q : ℝ) ^ 2 := by ring
    _ ≤ exp (-9.1 * Lambda13 (P.N : ℝ)) * (P.Efun q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hA (sq_nonneg _)


/-! ### Helpers for `fibre_good_g0` and `fibre_window` -/

/-- `exp x ≤ 1/200` for `x ≤ -300`. -/
theorem exp_le_inv_200 {x : ℝ} (hx : x ≤ -300) : exp x ≤ 1 / 200 := by
  have h1 := exp_le_exp.2 hx
  have h2 : exp (-300) * exp 300 = 1 := by rw [← exp_add]; norm_num
  have h3 : (200 : ℝ) ≤ exp 300 := by linarith [add_one_le_exp (300 : ℝ)]
  have h4 := exp_pos (-300 : ℝ)
  have h5 := mul_le_mul_of_nonneg_right h3 h4.le
  linarith

/-- `Λ(d) ≥ ln 2` when `Λ(d) ≠ 0`. -/
theorem vonMangoldt_ge_log_two {d : ℕ} (hd : ArithmeticFunction.vonMangoldt d ≠ 0) :
    Real.log 2 ≤ ArithmeticFunction.vonMangoldt d := by
  have hp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hd
  have hd1 : d ≠ 1 := hp.one_lt.ne'
  rw [ArithmeticFunction.vonMangoldt_apply, if_pos hp]
  have := (Nat.minFac_prime hd1).two_le
  exact Real.log_le_log (by norm_num) (by exact_mod_cast this)

/-- Mertens-type bound `∑_{d ∣ a} Λ(d)/d ≤ ln M (2 + ln M)`, where `M ≥ 3` bounds the number of
prime-power divisors of `a`. -/
theorem sum_vonMangoldt_div_le {a M : ℕ} (hM3 : 3 ≤ M)
    (hS : (a.divisors.filter fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card ≤ M) :
    ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      Real.log M * (2 + Real.log M) := by
  classical
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not a.divisors (fun d => d ≤ M)
    (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))
  have hA : ∑ d ∈ a.divisors.filter (fun d => d ≤ M),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ Real.log M * (1 + Real.log M) := by
    have h1 : ∀ d ∈ a.divisors.filter (fun d => d ≤ M),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ Real.log M * ((d : ℝ))⁻¹ := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_filter.1 hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hΛle : ArithmeticFunction.vonMangoldt d ≤ Real.log M :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log hdr (by exact_mod_cast hdM))
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hΛle (inv_nonneg.2 hdr.le)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hlogM
    have hsub : a.divisors.filter (fun d => d ≤ M) ⊆ Finset.Icc 1 M := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd1, hdM⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => inv_nonneg.2 (Nat.cast_nonneg d))).trans ?_
    have hh := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact hh
  have hB : ∑ d ∈ a.divisors.filter (fun d => ¬ d ≤ M),
      ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ Real.log M := by
    have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : ∀ d ∈ a.divisors.filter (fun d => ¬ d ≤ M),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
          if ArithmeticFunction.vonMangoldt d ≠ 0 then Real.log M / M else 0 := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_filter.1 hd
      have hdM' : M < d := not_le.1 hdM
      have hdr : (M : ℝ) < d := by exact_mod_cast hdM'
      split_ifs with h
      · have h2 : ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ Real.log d / d :=
          div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by linarith)
        have h3 : Real.log (d : ℝ) / d ≤ Real.log (M : ℝ) / M :=
          Real.log_div_self_antitoneOn (Set.mem_Ici.2 (he.trans hMr))
            (Set.mem_Ici.2 (he.trans (hMr.trans hdr.le))) hdr.le
        exact h2.trans h3
      · push_neg at h
        rw [h]; simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((a.divisors.filter (fun d => ¬ d ≤ M)).filter
        fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card ≤ M := by
      refine le_trans (Finset.card_le_card ?_) hS
      intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1.1, hd.2⟩
    have hcr : (((a.divisors.filter (fun d => ¬ d ≤ M)).filter
        fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card : ℝ) ≤ M := by exact_mod_cast hcard
    calc _ ≤ (M : ℝ) * (Real.log M / M) :=
          mul_le_mul_of_nonneg_right hcr (div_nonneg hlogM hM0.le)
      _ = Real.log M := by field_simp
  linarith

/-- `∑_{g ∈ A} ln gcd(g, a) ≤ D ∑_{d ∣ a} Λ(d)/d + ln a` for a set `A` of diameter `≤ D`
(from `ln n = ∑_{d ∣ n} Λ(d)`). -/
theorem sum_log_gcd_le {A : Finset ℕ} {Dd a : ℕ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ Dd) (ha : 0 < a) :
    ∑ g ∈ A, Real.log (Nat.gcd g a : ℕ) ≤
      (Dd : ℝ) * ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d / (d : ℝ) + Real.log a := by
  classical
  have hg : ∀ g : ℕ, Real.log (Nat.gcd g a : ℕ) = ∑ d ∈ a.divisors,
      if d ∣ g then ArithmeticFunction.vonMangoldt d else 0 := by
    intro g
    have hpos : 0 < Nat.gcd g a := Nat.gcd_pos_of_pos_right _ ha
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, ha.ne'⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, hpos.ne'⟩
  calc ∑ g ∈ A, Real.log (Nat.gcd g a : ℕ)
      = ∑ g ∈ A, ∑ d ∈ a.divisors,
          if d ∣ g then ArithmeticFunction.vonMangoldt d else 0 :=
        Finset.sum_congr rfl fun g _ => hg g
    _ = ∑ d ∈ a.divisors, ∑ g ∈ A,
          if d ∣ g then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ a.divisors, ((Dd : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
          ArithmeticFunction.vonMangoldt d) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 : (A.filter fun g => d ∣ g).card ≤ Dd / d + 1 := by
          have := Params.card_class_le hdpos hD (0 : ZMod d)
          refine le_trans (le_of_eq ?_) this
          congr 1
          exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x d).symm
        have hc : ((A.filter fun g => d ∣ g).card : ℝ) ≤ (Dd : ℝ) / d + 1 := by
          calc ((A.filter fun g => d ∣ g).card : ℝ) ≤ ((Dd / d + 1 : ℕ) : ℝ) := by
                exact_mod_cast h1
            _ ≤ (Dd : ℝ) / d + 1 := by
                push_cast; linarith [(Nat.cast_div_le : ((Dd / d : ℕ) : ℝ) ≤ (Dd : ℝ) / d)]
        calc ((A.filter fun g => d ∣ g).card : ℝ) * ArithmeticFunction.vonMangoldt d
            ≤ ((Dd : ℝ) / d + 1) * ArithmeticFunction.vonMangoldt d :=
              mul_le_mul_of_nonneg_right hc ArithmeticFunction.vonMangoldt_nonneg
          _ = (Dd : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
                ArithmeticFunction.vonMangoldt d := by ring
    _ = (Dd : ℝ) * ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d / (d : ℝ) +
          Real.log a := by
        rw [Finset.sum_add_distrib, ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]

namespace Params

variable {P : Params}

theorem nG_ge : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := by
  unfold nG MG llN
  exact Nat.le_ceil _

theorem nG_le : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := by
  unfold nG MG llN
  have h1 := Nat.ceil_lt_add_one (exp_pos (30 * log (log (P.N : ℝ)) ^ 2)).le
  have h2 : (1 : ℝ) ≤ exp (30 * log (log (P.N : ℝ)) ^ 2) := one_le_exp (by positivity)
  have h3 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  rw [exp_add]
  nlinarith [exp_pos (30 * log (log (P.N : ℝ)) ^ 2)]

/-- Elements of a block lie in `[blockStart, blockStart + (G+1)/M_G]`. -/
theorem blockStart_le_of_mem {s g : ℕ} (hg : g ∈ P.block s) :
    P.blockStart s ≤ g ∧ g ≤ P.blockStart s + (P.G + 1) / P.nG := by
  have hn := P.nG_pos
  unfold block at hg
  rw [Finset.mem_filter] at hg
  obtain ⟨h1, h2⟩ := blockIdx_eq hg.1 hg.2
  have hG := (Finset.mem_Icc.1 hg.1).1
  set k0 := (s * (P.G + 1) + P.nG - 1) / P.nG with hk0
  have hdm := Nat.div_add_mod (s * (P.G + 1) + P.nG - 1) P.nG
  have hml := Nat.mod_lt (s * (P.G + 1) + P.nG - 1) hn
  rw [← hk0] at hdm
  have hk1 : s * (P.G + 1) ≤ k0 * P.nG := by rw [mul_comm k0]; omega
  have hk3 : k0 * P.nG ≤ s * (P.G + 1) + P.nG - 1 := by rw [mul_comm k0]; omega
  have hk2 : k0 ≤ g - P.G := by
    by_contra hlt
    push_neg at hlt
    have h5 : (g - P.G + 1) * P.nG ≤ k0 * P.nG := Nat.mul_le_mul_right _ hlt
    have e : (g - P.G + 1) * P.nG = (g - P.G) * P.nG + P.nG := by ring
    omega
  obtain ⟨d, hd⟩ : ∃ d, g - P.G = k0 + d := ⟨g - P.G - k0, by omega⟩
  have e : (g - P.G) * P.nG = k0 * P.nG + d * P.nG := by rw [hd]; ring
  have e3 : (s + 1) * (P.G + 1) = s * (P.G + 1) + P.G + 1 := by ring
  have hdn : d * P.nG ≤ P.G + 1 := by omega
  have hdD : d ≤ (P.G + 1) / P.nG := (Nat.le_div_iff_mul_le hn).2 hdn
  show P.G + k0 ≤ g ∧ g ≤ P.G + k0 + (P.G + 1) / P.nG
  omega

/-- If the tuned smoothness bound is positive, the tuned pair is a grid point. -/
theorem tuned_spec {X : ℚ} {k : ℕ} (h : 0 < (P.tuned X k).2) :
    ∃ ℓ, ℓ ≤ P.Lgrid ∧ 2 ≤ k ∧ k ≤ P.J ∧ (P.tuned X k).2 = P.ygrid k ℓ := by
  classical
  unfold tuned at h ⊢
  split_ifs at h ⊢ with hc
  · obtain ⟨-, -, hk2, hkJ, -, -, hl0, hlL⟩ := hc
    exact ⟨(P.ℓstar X k).toNat, by omega, hk2, hkJ, rfl⟩
  · simp at h

/-- `F_bad` of a grid point (admissible, `u₀ ≤ u_cap`) is inside `S_bad`. -/
theorem fbad_subset_Sbad {y u k ℓ : ℕ} (hk2 : 2 ≤ k) (hkJ : k ≤ P.J) (hℓ : ℓ ≤ P.Lgrid)
    (hu : u ≤ P.ucap) (hy : y = P.ygrid k ℓ) (hA : P.Admissible y u) :
    Fbad P.N y u ⊆ P.Sbad := by
  intro f hf
  subst hy
  unfold Sbad
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]
  exact ⟨k, ⟨hk2, hkJ⟩, ℓ, by omega, u, ⟨by omega, hA⟩, hf⟩

end Params

/-! ### Helpers for `mu_card_round` (rounding boundary) -/

/-- `exp x ≤ 1/100000` for `x ≤ -100000`. -/
theorem exp_le_inv_1e5 {x : ℝ} (hx : x ≤ -100000) : exp x ≤ 1 / 100000 := by
  have h1 := exp_le_exp.2 hx
  have h2 : exp (-100000) * exp 100000 = 1 := by rw [← exp_add]; norm_num
  have h3 : (100000 : ℝ) ≤ exp 100000 := by linarith [add_one_le_exp (100000 : ℝ)]
  have h4 := exp_pos (-100000 : ℝ)
  have h5 := mul_le_mul_of_nonneg_right h3 h4.le
  linarith

theorem exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp x ≤ 1 + 2 * x := by
  have := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 1 / 2 - x by linarith)]

theorem toNat_cast_le {n : ℤ} {r : ℝ} (h : (n : ℝ) ≤ r) (hr : 0 ≤ r) :
    ((n.toNat : ℕ) : ℝ) ≤ r := by
  rcases le_or_gt 0 n with h0 | h0
  · have h2 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [h2]; exact h
  · rw [Int.toNat_of_nonpos h0.le]; simpa using hr

/-- `|ln x − ln y| ≤ |x − y| / m` for `x, y ≥ m > 0`. -/
theorem abs_log_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have key : ∀ a b : ℝ, m ≤ b → 0 < a → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b hb ha0
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hb0 hm]
    have e1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (a - b))
    have e2 := mul_le_mul_of_nonneg_right (le_abs_self (a - b)) hm.le
    linarith
  rw [abs_le]
  constructor
  · have := key y x hx hy0
    rw [abs_sub_comm] at this
    linarith
  · exact key x y hy hx0

namespace Params

variable {P : Params}

/-! #### Thresholds of the tuned pair -/

theorem thr_ceil {c r r' : ℚ} (hc : 0 < c) {u u' : ℤ} (hu : u = ⌈r / c⌉) (hu' : u' = ⌈r' / c⌉)
    (hlt : u' < u) : r' ≤ (u' : ℚ) * c ∧ (u' : ℚ) * c < r := by
  have h1 : r' / c ≤ (u' : ℚ) := by rw [hu']; exact Int.le_ceil _
  have h2 : (u : ℚ) < r / c + 1 := by rw [hu]; exact Int.ceil_lt_add_one _
  have h3 : (u' : ℚ) + 1 ≤ u := by exact_mod_cast hlt
  constructor
  · have := (div_le_iff₀ hc).1 h1; linarith
  · have h4 : (u' : ℚ) < r / c := by linarith
    have := (lt_div_iff₀ hc).1 h4; linarith

theorem thr_floor {U u b κ r r' : ℚ} (hU : 0 < U) (hu : 0 < u) {l l' : ℤ}
    (hl : l = ⌊10 * U * (b - κ - r / (4 * u))⌋) (hl' : l' = ⌊10 * U * (b - κ - r' / (4 * u))⌋)
    (hlt : l' < l) : |4 * u * (b - κ - (l : ℚ) / (10 * U)) - r| ≤ |r - r'| := by
  have hu0 : u ≠ 0 := hu.ne'
  have hU0 : U ≠ 0 := hU.ne'
  have h1 : (l : ℚ) ≤ 10 * U * (b - κ - r / (4 * u)) := by rw [hl]; exact Int.floor_le _
  have h2 : 10 * U * (b - κ - r' / (4 * u)) < (l' : ℚ) + 1 := by
    rw [hl']; exact Int.lt_floor_add_one _
  have h3 : (l' : ℚ) + 1 ≤ l := by exact_mod_cast hlt
  have hs : 0 < 4 * u / (10 * U) := div_pos (mul_pos (by norm_num) hu) (mul_pos (by norm_num) hU)
  have e1 : 4 * u * (b - κ - (l : ℚ) / (10 * U)) - r =
      4 * u / (10 * U) * (10 * U * (b - κ - r / (4 * u)) - l) := by
    field_simp; ring
  have e2 : r' - r = 4 * u / (10 * U) *
      (10 * U * (b - κ - r / (4 * u)) - 10 * U * (b - κ - r' / (4 * u))) := by
    field_simp; ring
  have hv0 : 0 ≤ 10 * U * (b - κ - r / (4 * u)) - l := by linarith
  have hvv : 10 * U * (b - κ - r / (4 * u)) - l ≤
      10 * U * (b - κ - r / (4 * u)) - 10 * U * (b - κ - r' / (4 * u)) := by linarith
  have hr : 0 ≤ r' - r := by
    rw [e2]; exact mul_nonneg hs.le (by linarith)
  rw [e1, abs_of_nonneg (mul_nonneg hs.le hv0), abs_sub_comm, abs_of_nonneg hr, e2]
  exact mul_le_mul_of_nonneg_left hvv hs.le

/-- The thresholds of the tuning map `X ↦ (u₀, y*)` at cap index `k` (in the `ln̂` scale). -/
noncomputable def thresholds (k : ℕ) : Finset ℚ :=
  (Finset.Icc 10 P.ucap).image (fun n : ℕ => (n : ℚ) * (4 * (P.lnh (P.Y k) - 1 / 2))) ∪
  ((Finset.Icc 10 P.ucap) ×ˢ (Finset.range (P.Lgrid + 1))).image (fun p : ℕ × ℕ =>
    4 * (p.1 : ℚ) * (P.lnh (P.Y k) - P.κ0h - (p.2 : ℚ) / (10 * (P.ucap : ℚ))))

theorem thresholds_card (k : ℕ) : (P.thresholds k).card ≤ P.ucap * (P.Lgrid + 2) := by
  unfold thresholds
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.Icc 10 P.ucap)
    (f := fun n : ℕ => (n : ℚ) * (4 * (P.lnh (P.Y k) - 1 / 2)))
  have h2 := Finset.card_image_le (s := (Finset.Icc 10 P.ucap) ×ˢ (Finset.range (P.Lgrid + 1)))
    (f := fun p : ℕ × ℕ =>
      4 * (p.1 : ℚ) * (P.lnh (P.Y k) - P.κ0h - (p.2 : ℚ) / (10 * (P.ucap : ℚ))))
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at h2
  rw [Nat.card_Icc] at h1
  have h3 : P.ucap + 1 - 10 ≤ P.ucap := by omega
  calc _ ≤ (P.ucap + 1 - 10) + (P.ucap + 1 - 10) * (P.Lgrid + 1) := Nat.add_le_add h1 h2
    _ ≤ P.ucap + P.ucap * (P.Lgrid + 1) :=
        Nat.add_le_add h3 (Nat.mul_le_mul_right _ h3)
    _ = P.ucap * (P.Lgrid + 2) := by ring

theorem tuned_spec' {X : ℚ} {k : ℕ} (h : 0 < (P.tuned X k).2) :
    (10 ≤ P.u0raw X k ∧ 0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid) ∧
      P.tuned X k = ((P.u0raw X k).toNat, P.ygrid k (P.ℓstar X k).toNat) := by
  classical
  unfold tuned at h ⊢
  split_ifs at h ⊢ with hc
  · obtain ⟨-, -, -, -, -, h10, h0, hL⟩ := hc
    exact ⟨⟨h10, h0, hL⟩, rfl⟩
  · simp at h

theorem natcast_toNat_rat {z : ℤ} (h : 0 ≤ z) : (((z.toNat : ℕ)) : ℚ) = (z : ℚ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

/-- **Threshold lemma**: if the tuned pairs of `X, X'` differ, then `ln̂ X` is within
`2 |ln̂ X − ln̂ X'|` of a threshold. -/
theorem tuned_threshold {X X' : ℚ} {k : ℕ} (hY : (1 / 2 : ℚ) < P.lnh (P.Y k))
    (hp : 0 < (P.tuned X k).2) (hp' : 0 < (P.tuned X' k).2)
    (hu : (P.tuned X k).1 ≤ P.ucap) (hu' : (P.tuned X' k).1 ≤ P.ucap)
    (hne : P.tuned X k ≠ P.tuned X' k) :
    ∃ θ ∈ P.thresholds k, |θ - P.lnh X| ≤ 2 * |P.lnh X - P.lnh X'| := by
  classical
  obtain ⟨⟨hX10, hX0, hXL⟩, hXe⟩ := tuned_spec' hp
  obtain ⟨⟨hX10', hX0', hXL'⟩, hXe'⟩ := tuned_spec' hp'
  have hu1 : (P.u0raw X k).toNat ≤ P.ucap := by rw [hXe] at hu; exact hu
  have hu1' : (P.u0raw X' k).toNat ≤ P.ucap := by rw [hXe'] at hu'; exact hu'
  have hc : (0 : ℚ) < 4 * (P.lnh (P.Y k) - 1 / 2) := by linarith
  have hud : ∀ Z : ℚ, P.u0raw Z k = ⌈P.lnh Z / (4 * (P.lnh (P.Y k) - 1 / 2))⌉ := fun Z => rfl
  have hld : ∀ Z : ℚ, P.ℓstar Z k = ⌊10 * (P.ucap : ℚ) *
      (P.lnh (P.Y k) - P.κ0h - P.lnh Z / (4 * (P.u0raw Z k : ℚ)))⌋ := fun Z => rfl
  have hUnat : 10 ≤ P.ucap := by omega
  have hUpos : (0 : ℚ) < P.ucap := by exact_mod_cast (show 0 < P.ucap by omega)
  have hn1 : (10 : ℚ) ≤ (P.u0raw X k : ℚ) := by exact_mod_cast hX10
  have hn1' : (10 : ℚ) ≤ (P.u0raw X' k : ℚ) := by exact_mod_cast hX10'
  have hmemU : ∀ z : ℤ, 10 ≤ z → z.toNat ≤ P.ucap → z.toNat ∈ Finset.Icc 10 P.ucap := by
    intro z h1 h2; rw [Finset.mem_Icc]; exact ⟨by omega, h2⟩
  by_cases hueq : P.u0raw X k = P.u0raw X' k
  · -- same `u₀`, different `ℓ*`
    have hℓne : P.ℓstar X k ≠ P.ℓstar X' k := by
      intro h; apply hne; rw [hXe, hXe', hueq, h]
    have hl : P.ℓstar X k = ⌊10 * (P.ucap : ℚ) *
        (P.lnh (P.Y k) - P.κ0h - P.lnh X / (4 * (P.u0raw X k : ℚ)))⌋ := hld X
    have hl' : P.ℓstar X' k = ⌊10 * (P.ucap : ℚ) *
        (P.lnh (P.Y k) - P.κ0h - P.lnh X' / (4 * (P.u0raw X k : ℚ)))⌋ := by
      rw [hld X', ← hueq]
    have huq : (0 : ℚ) < (P.u0raw X k : ℚ) := by linarith
    have hmem : ∀ j : ℤ, 0 ≤ j → j ≤ P.Lgrid →
        4 * (P.u0raw X k : ℚ) * (P.lnh (P.Y k) - P.κ0h - (j : ℚ) / (10 * (P.ucap : ℚ))) ∈
          P.thresholds k := by
      intro j hj0 hjL
      unfold thresholds
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨((P.u0raw X k).toNat, j.toNat), ?_, ?_⟩)
      · rw [Finset.mem_product, Finset.mem_range]
        exact ⟨hmemU _ hX10 hu1, show j.toNat < P.Lgrid + 1 by omega⟩
      · try dsimp only
        rw [natcast_toNat_rat (z := P.u0raw X k) (by omega), natcast_toNat_rat (z := j) hj0]
    rcases lt_or_gt_of_ne hℓne with hlt | hlt
    · have key := thr_floor hUpos huq hl' hl hlt
      refine ⟨_, hmem (P.ℓstar X' k) hX0' hXL', ?_⟩
      have e : |P.lnh X' - P.lnh X| = |P.lnh X - P.lnh X'| := abs_sub_comm _ _
      have h3 := abs_sub_le (4 * (P.u0raw X k : ℚ) * (P.lnh (P.Y k) - P.κ0h -
        ((P.ℓstar X' k : ℤ) : ℚ) / (10 * (P.ucap : ℚ)))) (P.lnh X') (P.lnh X)
      linarith
    · have key := thr_floor hUpos huq hl hl' hlt
      refine ⟨_, hmem (P.ℓstar X k) hX0 hXL, ?_⟩
      linarith [abs_nonneg (P.lnh X - P.lnh X')]
  · -- different `u₀`
    have hmem : ∀ z : ℤ, 10 ≤ z → z.toNat ≤ P.ucap →
        (z : ℚ) * (4 * (P.lnh (P.Y k) - 1 / 2)) ∈ P.thresholds k := by
      intro z hz1 hz2
      unfold thresholds
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨z.toNat, hmemU z hz1 hz2, ?_⟩)
      try dsimp only
      rw [natcast_toNat_rat (z := z) (by omega)]
    rcases lt_or_gt_of_ne hueq with hlt | hlt
    · -- `u < u'`
      obtain ⟨h1, h2⟩ := thr_ceil hc (hud X') (hud X) hlt
      refine ⟨_, hmem _ hX10 hu1, ?_⟩
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (P.lnh X - P.lnh X'), le_abs_self (P.lnh X - P.lnh X'),
        neg_abs_le (P.lnh X - P.lnh X')]
    · obtain ⟨h1, h2⟩ := thr_ceil hc (hud X) (hud X') hlt
      refine ⟨_, hmem _ hX10' hu1', ?_⟩
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (P.lnh X - P.lnh X'), le_abs_self (P.lnh X - P.lnh X'),
        neg_abs_le (P.lnh X - P.lnh X')]

end Params


namespace Params

variable {P : Params}

theorem zrat_real (q : ℕ) (g : ℕ × ℕ) (w : ℤ × ℤ) :
    ((zrat q g w : ℚ) : ℝ) = ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1) / q := by
  unfold zrat
  first | (push_cast; done) | (push_cast; ring)

/-- Range of `z_{a,b}(g)` and the `ln̂` error, for `g ∈ [G, 2G]²`, `(a, b) ∈ B_q`. -/
theorem lnh_zrat (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes)
    {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ} (hg0 : P.G ≤ g.1) (hg0' : g.1 ≤ 2 * P.G)
    (hg1 : P.G ≤ g.2) (hg1' : g.2 ≤ 2 * P.G) :
    (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((zrat q g w : ℚ) : ℝ) ∧
    ((zrat q g w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q ∧
    |(P.lnh (zrat q g w) : ℝ) - log ((zrat q g w : ℚ) : ℝ)| ≤ (2 : ℝ)⁻¹ ^ P.Plog := by
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq).2
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := top_range hP hL hqtop hqI.2
  obtain ⟨-, -, hE1000⟩ := E_log hP hL hBq hqI.2
  have hEq := Efun_lt hP hL hBq hqI.2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := box_facts hw
  obtain ⟨-, -, hG0⟩ := G_log hP hL
  obtain ⟨-, -, hqD⟩ := skew_numerics hP hL hq
  have hqG : q ≤ P.G + 1 := hqD.trans (Nat.div_le_self _ _)
  have hqGr : (q : ℝ) ≤ P.G + 1 := by exact_mod_cast hqG
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hGq : (q : ℝ) / 2 ≤ P.G := by linarith
  have hzr := zrat_real q g w
  have hg0r : (P.G : ℝ) ≤ g.1 := by exact_mod_cast hg0
  have hg0r' : (g.1 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg0'
  have hg1r : (P.G : ℝ) ≤ g.2 := by exact_mod_cast hg1
  have hg1r' : (g.2 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg1'
  have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
  have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
  have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * g.2 := mul_le_mul hb1 hg1r hG0.le hw1nn
  have p2 : (w.2 : ℝ) * g.1 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
    mul_le_mul hb4 hg0r' (Nat.cast_nonneg _) (by linarith)
  have p3 : (w.1 : ℝ) * g.2 ≤ (P.Efun q : ℝ) * (2 * P.G) :=
    mul_le_mul hb2 hg1r' (Nat.cast_nonneg _) hEpos.le
  have p4 : 0 ≤ (w.2 : ℝ) * g.1 := mul_nonneg hw2nn (Nat.cast_nonneg _)
  have hlow : (P.Efun q : ℝ) * P.G / 4 ≤ (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by linarith
  have hup : (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 ≤ (P.Efun q : ℝ) * (2 * P.G) := by linarith
  have hlow' : (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((zrat q g w : ℚ) : ℝ) := by
    rw [hzr, div_le_div_iff₀ (by linarith) hq0]
    have := mul_le_mul_of_nonneg_right hlow hq0.le
    linarith only [this]
  have hup' : ((zrat q g w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q := by
    rw [hzr]
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  refine ⟨hlow', hup', ?_⟩
  -- the hypotheses of `lnh_spec`
  have hz2 : (2 : ℝ) ≤ ((zrat q g w : ℚ) : ℝ) := by
    refine le_trans ?_ hlow'
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul hE1000 hGq (by linarith) (by linarith)]
  have h2G : (2 * (P.G : ℝ) + 1) ≤ P.N := by
    have h := two_G_le hP hL
    have hl := hL.logN
    have : log (2 * (P.G : ℝ) + 1) ≤ log (P.N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hL.N_pos).1 this
  have hQN : (q : ℝ) ≤ P.N := by exact_mod_cast hqI.2.trans Q0_le_N
  have hzN : ((zrat q g w : ℚ) : ℝ) ≤ P.N := by
    refine hup'.trans ?_
    rw [div_le_iff₀ hq0]
    have : (P.Efun q : ℝ) * (2 * P.G) ≤ q * (2 * P.G) :=
      mul_le_mul_of_nonneg_right hEq.le (by linarith)
    nlinarith
  have hN1 : (1 : ℝ) ≤ P.N := by
    have := hP.four_le_N
    exact_mod_cast (show 1 ≤ P.N by omega)
  have hnpos : 0 < w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) := by
    have : (0 : ℝ) < (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
      have := mul_pos hEpos hG0; linarith
    exact_mod_cast this
  obtain ⟨hnum, hden⟩ := rat_div_num_den_le (w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ)) q hnpos hqp.pos
  have hnR : ((w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) : ℤ) : ℝ) ≤ (P.N : ℝ) ^ 2 := by
    push_cast
    have h1 : (P.Efun q : ℝ) ≤ P.N := by linarith
    have h2 : (P.Efun q : ℝ) * (2 * P.G) ≤ P.N * P.N :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    nlinarith
  have hnN : w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) ≤ (P.N : ℤ) ^ 2 := by exact_mod_cast hnR
  have hzQ : (2 : ℚ) ≤ zrat q g w := by exact_mod_cast hz2
  have hzQN : zrat q g w ≤ (P.N : ℚ) ^ 2 := by
    have : ((zrat q g w : ℚ) : ℝ) ≤ (P.N : ℝ) ^ 2 := hzN.trans (by nlinarith)
    exact_mod_cast this
  have hdenN : (zrat q g w).den ≤ P.N ^ 2 :=
    hden.trans ((hqI.2.trans Q0_le_N).trans (Nat.le_self_pow (by norm_num) _))
  exact (hP.lnh_spec (zrat q g w) hzQ hzQN (hnum.trans hnN) hdenN).2

/-- Numerator/denominator bound of `z_{a,b}(g)` (the hypotheses of `lnh_spec`). -/
theorem zrat_numden (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes)
    {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ} (hg0 : P.G ≤ g.1) (hg0' : g.1 ≤ 2 * P.G)
    (hg1 : P.G ≤ g.2) (hg1' : g.2 ≤ 2 * P.G) :
    ((zrat q g w).num ≤ (P.N : ℤ) ^ 2 ∧ (zrat q g w).den ≤ P.N ^ 2) := by
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq).2
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := top_range hP hL hqtop hqI.2
  obtain ⟨-, -, hE1000⟩ := E_log hP hL hBq hqI.2
  have hEq := Efun_lt hP hL hBq hqI.2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hb1, hb2, hb3, hb4⟩ := box_facts hw
  obtain ⟨-, -, hG0⟩ := G_log hP hL
  obtain ⟨-, -, hqD⟩ := skew_numerics hP hL hq
  have hqG : q ≤ P.G + 1 := hqD.trans (Nat.div_le_self _ _)
  have hqGr : (q : ℝ) ≤ P.G + 1 := by exact_mod_cast hqG
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hGq : (q : ℝ) / 2 ≤ P.G := by linarith
  have hzr := zrat_real q g w
  have hg0r : (P.G : ℝ) ≤ g.1 := by exact_mod_cast hg0
  have hg0r' : (g.1 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg0'
  have hg1r : (P.G : ℝ) ≤ g.2 := by exact_mod_cast hg1
  have hg1r' : (g.2 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg1'
  have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
  have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
  have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * g.2 := mul_le_mul hb1 hg1r hG0.le hw1nn
  have p2 : (w.2 : ℝ) * g.1 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
    mul_le_mul hb4 hg0r' (Nat.cast_nonneg _) (by linarith)
  have p3 : (w.1 : ℝ) * g.2 ≤ (P.Efun q : ℝ) * (2 * P.G) :=
    mul_le_mul hb2 hg1r' (Nat.cast_nonneg _) hEpos.le
  have p4 : 0 ≤ (w.2 : ℝ) * g.1 := mul_nonneg hw2nn (Nat.cast_nonneg _)
  have hlow : (P.Efun q : ℝ) * P.G / 4 ≤ (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by linarith
  have hup : (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 ≤ (P.Efun q : ℝ) * (2 * P.G) := by linarith
  have hlow' : (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((zrat q g w : ℚ) : ℝ) := by
    rw [hzr, div_le_div_iff₀ (by linarith) hq0]
    have := mul_le_mul_of_nonneg_right hlow hq0.le
    linarith only [this]
  have hup' : ((zrat q g w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q := by
    rw [hzr]
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  have h2G : (2 * (P.G : ℝ) + 1) ≤ P.N := by
    have h := two_G_le hP hL
    have hl := hL.logN
    have : log (2 * (P.G : ℝ) + 1) ≤ log (P.N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hL.N_pos).1 this
  have hQN : (q : ℝ) ≤ P.N := by exact_mod_cast hqI.2.trans Q0_le_N
  have hzN : ((zrat q g w : ℚ) : ℝ) ≤ P.N := by
    refine hup'.trans ?_
    rw [div_le_iff₀ hq0]
    have : (P.Efun q : ℝ) * (2 * P.G) ≤ q * (2 * P.G) :=
      mul_le_mul_of_nonneg_right hEq.le (by linarith)
    nlinarith
  have hN1 : (1 : ℝ) ≤ P.N := by
    have := hP.four_le_N
    exact_mod_cast (show 1 ≤ P.N by omega)
  have hnpos : 0 < w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) := by
    have : (0 : ℝ) < (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
      have := mul_pos hEpos hG0; linarith
    exact_mod_cast this
  obtain ⟨hnum, hden⟩ := rat_div_num_den_le (w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ)) q hnpos hqp.pos
  have hnR : ((w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) : ℤ) : ℝ) ≤ (P.N : ℝ) ^ 2 := by
    push_cast
    have h1 : (P.Efun q : ℝ) ≤ P.N := by linarith
    have h2 : (P.Efun q : ℝ) * (2 * P.G) ≤ P.N * P.N :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    nlinarith
  have hnN : w.1 * (g.2 : ℤ) - w.2 * (g.1 : ℤ) ≤ (P.N : ℤ) ^ 2 := by exact_mod_cast hnR
  have hdenN : (zrat q g w).den ≤ P.N ^ 2 :=
    hden.trans ((hqI.2.trans Q0_le_N).trans (Nat.le_self_pow (by norm_num) _))
  exact ⟨hnum.trans hnN, hdenN⟩

/-- Lattice-point count of a logarithmic strip `|θ − ln z̄_{a,b}| ≤ δ` in the box `B_q`. -/
theorem strip_count_log {q : ℕ} (hq0 : 0 < q) (hE0 : (0 : ℝ) < P.Efun q) {g0 g1 : ℕ}
    (hG : (0 : ℝ) < P.G) (hg0 : g0 ≤ 2 * P.G) (hg1 : P.G ≤ g1) (hg1' : g1 ≤ 2 * P.G)
    (θ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        |θ - log (((w.1 : ℝ) * g1 - (w.2 : ℝ) * g0) / q)| ≤ δ).card : ℝ) ≤
      ((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1) := by
  classical
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hg1r : (P.G : ℝ) ≤ g1 := by exact_mod_cast hg1
  have hg1r' : (g1 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg1'
  have hg1pos : (0 : ℝ) < g1 := lt_of_lt_of_le hG hg1r
  have hg0r : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg0
  have h12 : (0 : ℝ) ≤ 12 * P.Efun q * δ := mul_nonneg (mul_nonneg (by norm_num) hE0.le) hδ0
  have hR : 0 ≤ ((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1) :=
    mul_nonneg (by positivity) (by linarith)
  set S := (P.Bq q).filter fun w : ℤ × ℤ =>
        |θ - log (((w.1 : ℝ) * g1 - (w.2 : ℝ) * g0) / q)| ≤ δ with hS
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; exact hR
  -- facts valid for every member of the strip
  have hmem : ∀ w ∈ S, w ∈ P.Bq q ∧
      (q : ℝ) * exp (θ - δ) ≤ (w.1 : ℝ) * g1 - (w.2 : ℝ) * g0 ∧
      (w.1 : ℝ) * g1 - (w.2 : ℝ) * g0 ≤ (q : ℝ) * exp (θ + δ) ∧
      (w.1 : ℝ) * g1 - (w.2 : ℝ) * g0 ≤ P.Efun q * (2 * P.G) := by
    intro w hw
    obtain ⟨hwB, habs⟩ := Finset.mem_filter.1 hw
    obtain ⟨hb1, hb2, hb3, hb4⟩ := box_facts hwB
    have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
    have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * g1 := mul_le_mul hb1 hg1r hG.le hw1nn
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hg0r (Nat.cast_nonneg _) (by linarith)
    have p3 : (w.1 : ℝ) * g1 ≤ (P.Efun q : ℝ) * (2 * P.G) :=
      mul_le_mul hb2 hg1r' (Nat.cast_nonneg _) hE0.le
    have p4 : 0 ≤ (w.2 : ℝ) * g0 := mul_nonneg hw2nn (Nat.cast_nonneg _)
    have hn0 : (0 : ℝ) < (w.1 : ℝ) * g1 - (w.2 : ℝ) * g0 := by
      have := mul_pos hE0 hG; linarith
    have hn : 0 < ((w.1 : ℝ) * g1 - (w.2 : ℝ) * g0) / q := div_pos hn0 hq0'
    obtain ⟨hl1, hl2⟩ := abs_le.1 habs
    have e1 : exp (θ - δ) ≤ ((w.1 : ℝ) * g1 - (w.2 : ℝ) * g0) / q :=
      (Real.le_log_iff_exp_le hn).1 (by linarith)
    have e2 : ((w.1 : ℝ) * g1 - (w.2 : ℝ) * g0) / q ≤ exp (θ + δ) := by
      rw [← Real.log_le_iff_le_exp hn]; linarith
    refine ⟨hwB, ?_, ?_, by linarith⟩
    · rw [le_div_iff₀ hq0'] at e1; linarith
    · rw [div_le_iff₀ hq0'] at e2; linarith
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨-, h0lo, -, h0up⟩ := hmem w0 hw0
  have hexpd : exp δ ≤ 2 := by have := exp_le_one_add_two hδ0 hδ1; linarith
  have hA : (q : ℝ) * exp θ ≤ 4 * P.Efun q * P.G := by
    have e : exp θ = exp (θ - δ) * exp δ := by rw [← exp_add]; congr 1; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hexpd (mul_nonneg hq0'.le (exp_pos (θ - δ)).le)
    linarith
  have hdiff : (q : ℝ) * (exp (θ + δ) - exp (θ - δ)) ≤ 12 * P.Efun q * P.G * δ := by
    have e1 : exp (θ + δ) = exp θ * exp δ := exp_add _ _
    have e2 : exp (θ - δ) = exp θ * exp (-δ) := by rw [← exp_add]; congr 1 <;> ring
    have h1 := exp_le_one_add_two hδ0 hδ1
    have h2 := one_sub_le_exp_neg δ
    have h3 : exp (θ + δ) - exp (θ - δ) ≤ exp θ * (3 * δ) := by
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left (show exp δ - exp (-δ) ≤ 3 * δ by linarith)
        (exp_pos θ).le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hq0'.le
    have h5 := mul_le_mul_of_nonneg_right hA (show (0 : ℝ) ≤ 3 * δ by linarith)
    linarith
  have hlen : ∀ b : ℤ, ((b : ℝ) * g0 + q * exp (θ + δ)) / g1 -
      ((b : ℝ) * g0 + q * exp (θ - δ)) / g1 ≤ 12 * P.Efun q * δ := by
    intro b
    rw [← sub_div, div_le_iff₀ hg1pos]
    have e : ((b : ℝ) * g0 + q * exp (θ + δ)) - ((b : ℝ) * g0 + q * exp (θ - δ)) =
        q * (exp (θ + δ) - exp (θ - δ)) := by ring
    rw [e]
    have h6 := mul_le_mul_of_nonneg_left hg1r h12
    linarith
  have hlen0 : ∀ b : ℤ, ((b : ℝ) * g0 + q * exp (θ - δ)) / g1 ≤
      ((b : ℝ) * g0 + q * exp (θ + δ)) / g1 := by
    intro b
    refine div_le_div_of_nonneg_right ?_ hg1pos.le
    have := exp_le_exp.2 (show θ - δ ≤ θ + δ by linarith)
    have := mul_le_mul_of_nonneg_left this hq0'.le
    linarith
  have hcover : S ⊆ (Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋).biUnion
      (fun b : ℤ => (Finset.Icc ⌈((b : ℝ) * g0 + q * exp (θ - δ)) / g1⌉
        ⌊((b : ℝ) * g0 + q * exp (θ + δ)) / g1⌋).image (fun a : ℤ => (a, b))) := by
    intro w hw
    obtain ⟨hwB, hlo, hhi, -⟩ := hmem w hw
    have hb : w.2 ∈ Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋ :=
      (Finset.mem_product.1 hwB).2
    refine Finset.mem_biUnion.2 ⟨w.2, hb, Finset.mem_image.2 ⟨w.1, ?_, rfl⟩⟩
    rw [Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.2
      rw [div_le_iff₀ hg1pos]; linarith
    · apply Int.le_floor.2
      rw [le_div_iff₀ hg1pos]; linarith
  have hBb : (((Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋).card : ℕ) : ℝ) ≤
      (P.Efun q : ℝ) / 8 + 1 := by
    rw [Int.card_Icc]
    refine toNat_cast_le ?_ (by positivity)
    have h1 : (((⌊(P.Efun q : ℚ) / 4⌋ : ℤ) : ℚ) : ℝ) ≤ (((P.Efun q : ℚ) / 4 : ℚ) : ℝ) :=
      Rat.cast_le.2 (Int.floor_le _)
    have h2 : (((P.Efun q : ℚ) / 8 : ℚ) : ℝ) ≤ (((⌈(P.Efun q : ℚ) / 8⌉ : ℤ) : ℚ) : ℝ) :=
      Rat.cast_le.2 (Int.le_ceil _)
    push_cast at h1 h2 ⊢
    linarith
  calc (S.card : ℝ) ≤ ((((Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋).biUnion
        (fun b : ℤ => (Finset.Icc ⌈((b : ℝ) * g0 + q * exp (θ - δ)) / g1⌉
        ⌊((b : ℝ) * g0 + q * exp (θ + δ)) / g1⌋).image (fun a : ℤ => (a, b)))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ b ∈ Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋,
          ((((Finset.Icc ⌈((b : ℝ) * g0 + q * exp (θ - δ)) / g1⌉
          ⌊((b : ℝ) * g0 + q * exp (θ + δ)) / g1⌋).image (fun a : ℤ => (a, b))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋,
          (12 * (P.Efun q : ℝ) * δ + 1) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have h1 := Finset.card_image_le (s := Finset.Icc ⌈((b : ℝ) * g0 + q * exp (θ - δ)) / g1⌉
          ⌊((b : ℝ) * g0 + q * exp (θ + δ)) / g1⌋) (f := fun a : ℤ => (a, b))
        rw [Int.card_Icc] at h1
        have h2 : (((⌊((b : ℝ) * g0 + q * exp (θ + δ)) / g1⌋ + 1 -
            ⌈((b : ℝ) * g0 + q * exp (θ - δ)) / g1⌉).toNat : ℕ) : ℝ) ≤ 12 * P.Efun q * δ + 1 := by
          refine toNat_cast_le ?_ (by linarith)
          push_cast
          have := Int.floor_le (((b : ℝ) * g0 + q * exp (θ + δ)) / g1)
          have := Int.le_ceil (((b : ℝ) * g0 + q * exp (θ - δ)) / g1)
          have := hlen b
          linarith
        exact (Nat.cast_le.2 h1).trans h2
    _ = ((Finset.Icc ⌈(P.Efun q : ℚ) / 8⌉ ⌊(P.Efun q : ℚ) / 4⌋).card : ℝ) *
          (12 * (P.Efun q : ℝ) * δ + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1) :=
        mul_le_mul_of_nonneg_right hBb (by linarith)


theorem mcr_numeric {E T t : ℝ} (hE : 1000 ≤ E) (hT0 : 0 ≤ T) (hTe : T ≤ exp (5 * t))
    (hEe : exp (5 * t + 1000) ≤ E) (ht : 105 ≤ t) :
    T * ((E / 8 + 1) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1)) ≤ E ^ 2 / 1000 := by
  have hE0 : 0 ≤ E := by linarith
  have ht2 : (11025 : ℝ) ≤ t ^ 2 := by nlinarith
  have hexp : exp (-29 * t ^ 2 + 5 * t) ≤ 1 / 100000 := exp_le_inv_1e5 (by nlinarith)
  have hTδ : T * (21 * exp (-29 * t ^ 2)) ≤ 1 / 4000 := by
    have h1 : T * exp (-29 * t ^ 2) ≤ exp (5 * t) * exp (-29 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hTe (exp_pos _).le
    have h2 : exp (5 * t) * exp (-29 * t ^ 2) = exp (-29 * t ^ 2 + 5 * t) := by
      rw [← exp_add]; congr 1; ring
    linarith
  have hTE : 2000 * T ≤ 7 * E := by
    have h1 : exp (5 * t + 1000) = exp (5 * t) * exp 1000 := exp_add _ _
    have h2 : (1001 : ℝ) ≤ exp 1000 := by linarith [add_one_le_exp (1000 : ℝ)]
    have h3 : T * 1001 ≤ exp (5 * t) * exp 1000 := by
      calc T * 1001 ≤ exp (5 * t) * 1001 := mul_le_mul_of_nonneg_right hTe (by norm_num)
        _ ≤ exp (5 * t) * exp 1000 := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    linarith
  have h8 : E / 8 + 1 ≤ E / 7 := by linarith
  have hδ0 : 0 ≤ 21 * exp (-29 * t ^ 2) := by positivity
  have s1 : (E / 8 + 1) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1) ≤
      (E / 7) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1) :=
    mul_le_mul_of_nonneg_right h8 (by have := mul_nonneg hE0 hδ0; linarith)
  have s2 := mul_le_mul_of_nonneg_left s1 hT0
  have a : E ^ 2 * (T * (21 * exp (-29 * t ^ 2))) ≤ E ^ 2 * (1 / 4000) :=
    mul_le_mul_of_nonneg_left hTδ (sq_nonneg E)
  have b : E * T ≤ E * (7 * E / 2000) := mul_le_mul_of_nonneg_left (by linarith) hE0
  nlinarith

end Params

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 sub-step (rounding boundary)** (PDF p. 33): the pairs `(a, b) ∈ B_{q₀}` whose
tuned pair `(u₀, y*)` of `z_{a,b}(g)` is not constant over the sub-block `I` number at most
`O(M_G^{-1}) E² ≤ E²/1000`. (`ln z_{a,b}` varies by `≪ 1/M_G` over `I`, and the thresholds of
`u₀(·, B)` and `ℓ*(·, B)` are separated, so only a strip of `≪ M_G^{-1}E²` pairs meets one.) -/
theorem mu_card_round : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs
  subst hPN
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq').1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hqI.2
  obtain ⟨hE1, hE2, hE0⟩ := Params.E_log hP hL hBq hqI.2
  have hEq := Params.Efun_lt hP hL hBq hqI.2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hlam := hL.lam
  have hlogN := hL.logN
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  obtain ⟨hbs0, hbs0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hbs1, hbs1'⟩ := Params.blockStart_range hP hL hq' hs2
  -- the small parameters
  have hε : (2 : ℝ)⁻¹ ^ P.Plog ≤ exp (-29 * P.llN ^ 2) := by
    refine (Params.eta_le_exp P.Plog).trans (exp_le_exp.2 ?_)
    have hPl : (60 : ℝ) * (P.L2h : ℝ) ^ 2 + 40 ≤ P.Plog := by
      have h := Nat.le_ceil (60 * P.L2h ^ 2 + 40)
      have : ((60 * P.L2h ^ 2 + 40 : ℚ) : ℝ) ≤ ((⌈60 * P.L2h ^ 2 + 40⌉₊ : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at this; exact this
    have hL2' : P.llN - 1 ≤ P.L2h := by
      have := (abs_le.1 hP.L2h_near).1
      unfold Params.llN; linarith
    have h3 : (P.llN - 1) ^ 2 ≤ (P.L2h : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL2' 2
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 21 * exp (-29 * P.llN ^ 2) := ⟨_, rfl⟩
  have hδhalf : δ ≤ 1 / 2 := by
    have := exp_le_inv_1e5 (show -29 * P.llN ^ 2 ≤ -100000 by nlinarith)
    rw [hδ]; linarith
  have hδ0 : (0 : ℝ) ≤ δ := by rw [hδ]; exact mul_nonneg (by norm_num) (exp_pos _).le
  -- the block `D` and the corner
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  have hDn_nat : D * P.nG ≤ P.G + 1 := by rw [hD]; exact Nat.div_mul_le_self _ _
  have hGnat : 1 ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact this
  have hDn : (D : ℝ) * P.nG ≤ 2 * P.G := by
    have h1 : (D : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hDn_nat
    have h2 : (1 : ℝ) ≤ P.G := by exact_mod_cast hGnat
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have hD4 : 4 * (D : ℝ) ≤ 8 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by
      rw [← exp_add]; norm_num
    have h2 : (D : ℝ) * exp (30 * P.llN ^ 2) ≤ 2 * P.G :=
      (mul_le_mul_of_nonneg_left hnGa hD0).trans hDn
    have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-30 * P.llN ^ 2)).le
    have h4 : (D : ℝ) * (exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2)) = D := by
      rw [h1, mul_one]
    linarith
  have hexp3029 : exp (-30 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
  -- every `ln̂ Y_J` is large
  have hY : (1 / 2 : ℚ) < P.lnh (P.Y P.J) := by
    obtain ⟨hy1, -, hy3, -, -⟩ := Params.Yk_facts hP hL (k := P.J)
    have h4 := Params.eta_le (P := P)
    have hr : (1 / 2 : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by
      have := (abs_le.1 hy3).1
      linarith
    have hr' : ((1 / 2 : ℚ) : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by push_cast; exact hr
    exact Rat.cast_lt.1 hr'
  -- bad pairs lie near thresholds
  have hbadthr : ∀ w ∈ P.Bq q,
      (¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w) →
      ∃ θ ∈ P.thresholds P.J, |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 -
        (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ := by
    intro w hwB hnot
    push_neg at hnot
    obtain ⟨g, hg, hgne⟩ := hnot
    obtain ⟨hg0m, hg1m⟩ := Finset.mem_product.1 hg
    obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
    obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
    -- tuned data at the corner and at `g`
    have hTX : P.TunedGood (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hwB hbs0 hbs0' hbs1 hbs1'
    have hTg : P.TunedGood (zrat q g w) P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hwB hg0 hg0' hg1 hg1'
    obtain ⟨hux1, hux2, -, -, hyx3, hyx4, -, -, -⟩ := hTX
    obtain ⟨hug1, hug2, -, -, hyg3, hyg4, -, -, -⟩ := hTg
    have hB99 : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have hpx : 0 < (P.tuned (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J).2 := by
      have := lt_of_lt_of_le hB99 hyx3; exact_mod_cast this
    have hpg : 0 < (P.tuned (zrat q g w) P.J).2 := by
      have := lt_of_lt_of_le hB99 hyg3; exact_mod_cast this
    obtain ⟨θ, hθmem, hθ⟩ := Params.tuned_threshold hY hpx hpg hux2 hug2
      (fun h => hgne (h.symm.trans rfl))
    refine ⟨θ, hθmem, ?_⟩
    -- error terms
    obtain ⟨hlowb, hupb, herrb⟩ := Params.lnh_zrat hP hL hq' hwB (g := (P.blockStart s.1, P.blockStart s.2)) hbs0 hbs0' hbs1 hbs1'
    obtain ⟨hlowg, hupg, herrg⟩ := Params.lnh_zrat hP hL hq' hwB hg0 hg0' hg1 hg1'
    have hθR : |(θ : ℝ) - (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)| ≤
        2 * |(P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ) -
          (P.lnh (zrat q g w) : ℝ)| := by
      exact_mod_cast hθ
    -- the logarithms of the two values of `z` are close
    set zb : ℝ := ((zrat q (P.blockStart s.1, P.blockStart s.2) w : ℚ) : ℝ) with hzb
    set zg : ℝ := ((zrat q g w : ℚ) : ℝ) with hzg
    have hm : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
      div_pos (mul_pos hEpos hG0) (by linarith)
    have hEne := hEpos.ne'
    have hGne := hG0.ne'
    have hqne := hq0.ne'
    have hbs := Params.blockStart_le_of_mem hg0m
    have hbs' := Params.blockStart_le_of_mem hg1m
    rw [← hD] at hbs hbs'
    have e1 : (P.blockStart s.1 : ℝ) ≤ g.1 := by exact_mod_cast hbs.1
    have e2 : (g.1 : ℝ) ≤ P.blockStart s.1 + D := by exact_mod_cast hbs.2
    have e3 : (P.blockStart s.2 : ℝ) ≤ g.2 := by exact_mod_cast hbs'.1
    have e4 : (g.2 : ℝ) ≤ P.blockStart s.2 + D := by exact_mod_cast hbs'.2
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
    have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
    have hzbr : zb = ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q :=
      Params.zrat_real q (P.blockStart s.1, P.blockStart s.2) w
    have hzgr : zg = ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1) / q := Params.zrat_real q g w
    have hnum : |(w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 -
        ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1)| ≤ P.Efun q * D := by
      have a1 := mul_le_mul_of_nonneg_left (show (g.2 : ℝ) - P.blockStart s.2 ≤ D by linarith) hw1nn
      have a2 := mul_le_mul_of_nonneg_left (show (g.1 : ℝ) - P.blockStart s.1 ≤ D by linarith) hw2nn
      have a3 := mul_nonneg hw1nn (show (0 : ℝ) ≤ (g.2 : ℝ) - P.blockStart s.2 by linarith)
      have a4 := mul_nonneg hw2nn (show (0 : ℝ) ≤ (g.1 : ℝ) - P.blockStart s.1 by linarith)
      have a5 : (w.1 : ℝ) * D ≤ P.Efun q * D := mul_le_mul_of_nonneg_right hb2 hD0
      have a6 : (w.2 : ℝ) * D ≤ P.Efun q * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD0
      rw [abs_le]; constructor <;> linarith
    have hdist : |zb - zg| ≤ P.Efun q * D / q := by
      rw [hzbr, hzgr, ← sub_div, abs_div, abs_of_pos hq0]
      exact div_le_div_of_nonneg_right hnum hq0.le
    have hlogd : |Real.log zb - Real.log zg| ≤ 8 * exp (-30 * P.llN ^ 2) := by
      refine (abs_log_sub_le hm hlowb hlowg).trans ?_
      have h1 : |zb - zg| / ((P.Efun q : ℝ) * P.G / (4 * q)) ≤
          (P.Efun q * D / q) / ((P.Efun q : ℝ) * P.G / (4 * q)) :=
        div_le_div_of_nonneg_right hdist hm.le
      refine h1.trans ?_
      have e : (P.Efun q * D / q) / ((P.Efun q : ℝ) * P.G / (4 * q)) = 4 * D / P.G := by
        first | (field_simp; done) | (field_simp; ring)
      rw [e, div_le_iff₀ hG0]
      linarith
    -- assemble
    have hz1 := abs_sub_le (θ : ℝ) (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)
      (Real.log zb)
    have hz2 := abs_sub_le (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)
      (Real.log zb) (P.lnh (zrat q g w) : ℝ)
    have hz3 := abs_sub_le (Real.log zb) (Real.log zg) (P.lnh (zrat q g w) : ℝ)
    have hz4 : |Real.log zg - (P.lnh (zrat q g w) : ℝ)| = |(P.lnh (zrat q g w) : ℝ) - Real.log zg| :=
      abs_sub_comm _ _
    have hz5 : |(P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ) - Real.log zb| ≤
        (2 : ℝ)⁻¹ ^ P.Plog := herrb
    have hz6 : |(P.lnh (zrat q g w) : ℝ) - Real.log zg| ≤ (2 : ℝ)⁻¹ ^ P.Plog := herrg
    have hfin : |(θ : ℝ) - Real.log zb| ≤ δ := by
      linarith
    rw [hzbr] at hfin
    exact hfin
  -- the number of thresholds
  have hT := Params.thresholds_card (P := P) P.J
  have hℓN : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hJ4 : (4 : ℝ) ≤ P.J := by exact_mod_cast Params.four_le_J hP hL
  have hgs : ((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1) ≤ 12 * log (P.N : ℝ) * P.llN :=
    Params.grid_size hP hL
  have hLg : (P.Lgrid : ℝ) + 1 ≤ 4 * log (P.N : ℝ) * P.llN := by
    have h1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.J : ℝ) - 1 by linarith)
      (show (0 : ℝ) ≤ (P.Lgrid : ℝ) + 1 by positivity)
    linarith
  obtain ⟨-, hQlo, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hucap : (P.ucap : ℝ) ≤ P.Lgrid := by
    have h1 : (6 * (P.ucap : ℚ) * P.ℓQ : ℚ) ≤ (P.Lgrid : ℚ) := Nat.le_ceil _
    have h2 : ((6 * (P.ucap : ℚ) * P.ℓQ : ℚ) : ℝ) ≤ (P.Lgrid : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have hℓQ : (1 : ℝ) ≤ P.ℓQ := by
      have := (abs_le.1 (Params.ℓQ_near hP hL)).1
      linarith
    have h3 := mul_le_mul_of_nonneg_left hℓQ (show (0 : ℝ) ≤ 6 * (P.ucap : ℝ) by positivity)
    have h4 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
    linarith
  have hTle : ((P.thresholds P.J).card : ℝ) ≤ exp (5 * P.llN) := by
    have h1 : ((P.thresholds P.J).card : ℝ) ≤ (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) := by
      exact_mod_cast hT
    have hL0 : (0 : ℝ) ≤ P.Lgrid := Nat.cast_nonneg _
    have h2 : (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) ≤ ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : log (P.N : ℝ) = exp P.llN := (exp_log hℓN).symm
    have hte : P.llN ≤ exp P.llN := by linarith only [add_one_le_exp P.llN]
    have h4 : log (P.N : ℝ) * P.llN ≤ exp (2 * P.llN) := by
      rw [e]
      calc exp P.llN * P.llN ≤ exp P.llN * exp P.llN :=
            mul_le_mul_of_nonneg_left hte (exp_pos _).le
        _ = exp (2 * P.llN) := by rw [← exp_add]; congr 1; ring
    have hlt1 : (0 : ℝ) ≤ log (P.N : ℝ) * P.llN := mul_nonneg hℓN.le (by linarith only [ht105])
    have hlt2 : (1 : ℝ) ≤ log (P.N : ℝ) * P.llN := by
      have h1 : (1 : ℝ) ≤ log (P.N : ℝ) := by linarith
      have := mul_le_mul h1 ht105 (by norm_num) (by linarith)
      linarith only [this]
    have h3 : (P.Lgrid : ℝ) + 2 ≤ 5 * (log (P.N : ℝ) * P.llN) := by
      linarith only [hLg, hlt2]
    have h5 : ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) ≤
        (5 * (log (P.N : ℝ) * P.llN)) * (5 * (log (P.N : ℝ) * P.llN)) :=
      mul_self_le_mul_self (by linarith) h3
    have h6 : (log (P.N : ℝ) * P.llN) * (log (P.N : ℝ) * P.llN) ≤
        exp (2 * P.llN) * exp (2 * P.llN) := mul_self_le_mul_self hlt1 h4
    have h7 : exp (2 * P.llN) * exp (2 * P.llN) = exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h8 : (25 : ℝ) ≤ exp P.llN := by linarith [add_one_le_exp P.llN]
    have h9 : exp (5 * P.llN) = exp P.llN * exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h10 := mul_le_mul_of_nonneg_right h8 (exp_pos (4 * P.llN)).le
    linarith only [h1, h2, h5, h6, h7, h9, h10]
  have hEexp : exp (5 * P.llN + 1000) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith [hE1, hlam2, sq_nonneg P.llN, ht105]
  -- the union bound
  have hmain : ∀ Bad : Finset (ℤ × ℤ), Bad ⊆ (P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ) →
      (Bad.card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / 1000 := by
    intro Bad hB
    have h1 : (Bad.card : ℝ) ≤ (((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB
    have h2 : ((((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ)).card : ℕ) : ℝ) ≤
        ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ).card : ℝ) ≤
        ∑ _θ ∈ P.thresholds P.J, (((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1)) :=
      Finset.sum_le_sum fun θ _ => Params.strip_count_log hqp.pos hEpos hG0 hbs0' hbs1 hbs1' (θ : ℝ) δ hδ0 hδhalf
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    refine (h1.trans (h2.trans h3)).trans ?_
    rw [hδ]
    exact Params.mcr_numeric hE0 (Nat.cast_nonneg _) hTle hEexp ht105
  refine hmain _ ?_
  intro w hw
  obtain ⟨hwB, hnot⟩ := Finset.mem_filter.1 hw
  obtain ⟨θ, hθ, hθd⟩ := hbadthr w hwB hnot
  exact Finset.mem_biUnion.2 ⟨θ, hθ, Finset.mem_filter.2 ⟨hwB, hθd⟩⟩

/-- **L4.3 sub-step (`|B*_{q₀}|`)** (PDF p. 33): `B*_{q₀}` is `B_{q₀}`
(`|B_{q₀}| ≈ E²/32`), restricted to primitive pairs (density `6/π²`), minus the skewed residues
(`≤ 84 S_skew^{-2}E²`, from (3.2)), `B_{bad-a}` (`≤ L_N(1/3,−9.1)E²`) and the rounding-boundary
pairs (`O(M_G^{-1}E²)`). So `|B*| = (1 − o(1))(6/π²)E²/32 ≥ E²/100`. -/
-- UNCHECKED statement: the constant `1/100` (true density `6/(32π²) ≈ 0.019`, so
-- `1/100` has room) and that all the removed sets are as small as the paper claims.
theorem mu_step_card (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (P.Efun q : ℝ) ^ 2 / 100 ≤ ((P.Bstar q s).card : ℝ) := by
  classical
  have H := (mu_card_primskew.and (mu_card_bada hC)).and mu_card_round
  refine H.mono fun P _ ⟨⟨hps, hbd⟩, hrd⟩ => ?_
  intro q s hs
  have h1 := hps q s hs
  have h2 := hbd q s hs
  have h3 := hrd q s hs
  set S := (P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
      P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val with hS
  set Bd := (P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hBd
  set Rd := (P.Bq q).filter fun w : ℤ × ℤ =>
    ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w with hRd
  have hsub : S ⊆ (P.Bstar q s ∪ Bd) ∪ Rd := by
    intro w hw
    obtain ⟨hwB, hg, hns⟩ := Finset.mem_filter.1 hw
    by_cases hr : ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w
    · by_cases hb : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwB, hb⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hwB, hg, ?_, hns, hr⟩))
        intro f hf hd
        exact hb ⟨f, hf, hd⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwB, hr⟩)
  have hc : S.card ≤ (P.Bstar q s).card + Bd.card + Rd.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : (S.card : ℝ) ≤ (P.Bstar q s).card + Bd.card + Rd.card := by exact_mod_cast hc
  nlinarith [sq_nonneg (P.Efun q : ℝ)]

/-- A window of the progression of valid second coordinates inside an interval `S = [lo, hi]`:
`c + q k ∈ S` for `k ≤ 2R`, `q ∣ a c − b g₀`, and `|S| ≤ q(2R+1) + 2q`. -/
theorem exists_window {S : Finset ℕ} {lo hi q : ℕ} (hS : S = Finset.Icc lo hi) (hq : q.Prime)
    (hqc : q ≤ S.card) {a b : ℤ} {g0 : ℕ} (ha : ¬ (q : ℤ) ∣ a) :
    ∃ c R : ℕ, (q : ℤ) ∣ a * c - b * g0 ∧ (∀ k ≤ 2 * R, c + q * k ∈ S) ∧
      S.card ≤ q * (2 * R + 1) + 2 * q := by
  haveI := Fact.mk hq
  have ha' : (a : ZMod q) ≠ 0 := by
    intro h; exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).1 h)
  have hcard : S.card = hi + 1 - lo := by rw [hS]; simp
  have hqpos := hq.pos
  have hlohi : lo + q ≤ hi + 1 := by
    have : q ≤ hi + 1 - lo := hcard ▸ hqc
    omega
  obtain ⟨i, hiq, hival⟩ : ∃ i : ℕ, i < q ∧ (lo : ZMod q) + (i : ZMod q) =
      (a : ZMod q)⁻¹ * ((b : ZMod q) * (g0 : ZMod q)) :=
    ⟨((a : ZMod q)⁻¹ * ((b : ZMod q) * (g0 : ZMod q)) - (lo : ZMod q)).val, ZMod.val_lt _, by
      rw [ZMod.natCast_zmod_val]; ring⟩
  have hvalid : (q : ℤ) ∣ a * ((lo + i : ℕ) : ℤ) - b * g0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hival, ← mul_assoc, mul_inv_cancel₀ ha', one_mul, sub_self]
  have hDq1 : q * ((hi - (lo + i)) / q) ≤ hi - (lo + i) := Nat.mul_div_le _ _
  have hDq2 := Nat.div_add_mod (hi - (lo + i)) q
  have hDq3 : (hi - (lo + i)) % q < q := Nat.mod_lt _ hqpos
  refine ⟨lo + i, ((hi - (lo + i)) / q) / 2, hvalid, ?_, ?_⟩
  · intro k hk
    have hk' : k ≤ (hi - (lo + i)) / q := le_trans hk (by omega)
    have : q * k ≤ q * ((hi - (lo + i)) / q) := Nat.mul_le_mul_left q hk'
    rw [hS, Finset.mem_Icc]
    omega
  · have : q * ((hi - (lo + i)) / q) ≤ q * (2 * (((hi - (lo + i)) / q) / 2) + 1) :=
      Nat.mul_le_mul_left q (by omega)
    omega

theorem nu_nonneg43 (X₀ : ℝ) (y₁ u₀ : ℕ) : 0 ≤ nu X₀ y₁ u₀ := by
  unfold nu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 sub-step (good `g₀`)** (PDF p. 33): outside at most `1/10` of the block
`I^{(s₀)}`, `q₀ ∤ g₀` (a proportion `≤ 1/q₀ + 1/D` of the block) and `gcd(g₀, a) ≤ B^{1/4}`
(the paper bounds the proportion of the others by `L_N(1/3,−0.44)`). -/
theorem fibre_good_g0 (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1, 9 * (P.block s.1).card ≤ 10 * A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs w hw
  subst hPN
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw'.1
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw1pos.le
  have har : (a : ℝ) = (w.1 : ℝ) := by rw [ha, Int.cast_natCast]
  have hapos : 0 < a := by
    have : (0 : ℝ) < a := by rw [har]; linarith
    exact_mod_cast this
  have haq : a < q := by
    have : (a : ℝ) < q := by rw [har]; linarith
    exact_mod_cast this
  have haN : a ≤ P.N := by
    have := Params.Q0_le_N (P := P)
    omega
  have hq0nat : 0 < q := hqp.pos
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlogN := hL.logN
  -- sizes
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L : ℕ, L = (P.block s.1).card := ⟨_, rfl⟩
  have hDL : D ≤ L := by rw [hD, hL']; exact Params.block_card_ge hs1
  have hqD3 : q * q * q ≤ D := by
    rw [hD]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hqq1 : 1 ≤ q := by omega
  have hqle : q ≤ D := by
    refine le_trans ?_ hqD3
    calc q = q * 1 * 1 := by ring
      _ ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hqq1) hqq1
  have hdiam : ∀ x ∈ P.block s.1, ∀ y ∈ P.block s.1, y ≤ x → x - y ≤ D := by
    intro x hx y hy hxy
    rw [hD]; exact Params.block_diam hx hy hxy
  -- (1) multiples of `q`
  set B1 := (P.block s.1).filter (fun g => q ∣ g) with hB1def
  have hB1c : B1.card ≤ D / q + 1 := by
    have := Params.card_class_le hq0nat hdiam (0 : ZMod q)
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x q).symm
  have hB1L : 100000 * B1.card ≤ L := by
    have h2 : 1 ≤ D / q := (Nat.le_div_iff_mul_le hq0nat).2 (by omega)
    have h3 : D / q * q ≤ D := Nat.div_mul_le_self D q
    have h4 : B1.card ≤ 2 * (D / q) := by omega
    have h5 : B1.card * q ≤ 2 * D := by
      calc B1.card * q ≤ 2 * (D / q) * q := Nat.mul_le_mul_right q h4
        _ = 2 * (D / q * q) := by ring
        _ ≤ 2 * D := by omega
    have h6 : B1.card * 1048576 ≤ B1.card * q := Nat.mul_le_mul_left _ h20
    omega
  -- (2) large gcd, by Markov on `ln gcd(g, a)`
  have hgi : ∀ g : ℕ, Int.gcd (g : ℤ) w.1 = Nat.gcd g a := by
    intro g; rw [ha]; first | exact Int.gcd_natCast_natCast g a | rfl
  set B2 := (P.block s.1).filter
    (fun g : ℕ => (P.B : ℝ) ^ ((1 : ℝ) / 4) < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)) with hB2def
  have hBpos4 : (0 : ℝ) < (P.B : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hB0 _
  have hlogT : Real.log ((P.B : ℝ) ^ ((1 : ℝ) / 4)) = 1 / 4 * Real.log P.B :=
    Real.log_rpow hB0 _
  have hmark : 1 / 4 * Real.log P.B * (B2.card : ℝ) ≤
      ∑ g ∈ P.block s.1, Real.log (Nat.gcd g a : ℕ) := by
    have h := markov_count (P.block s.1)
      (fun g => (P.B : ℝ) ^ ((1 : ℝ) / 4) < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ))
      (fun g => Real.log (Nat.gcd g a : ℕ)) (fun g _ => Real.log_natCast_nonneg _)
      (1 / 4 * Real.log P.B) (by
        intro g _ hg
        rw [← hlogT]
        rw [hgi g] at hg
        exact Real.log_le_log hBpos4 hg.le)
    rw [hB2def]
    convert h
  have hsum : ∑ g ∈ P.block s.1, Real.log (Nat.gcd g a : ℕ) ≤
      (D : ℝ) * ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d / (d : ℝ) + Real.log a :=
    sum_log_gcd_le hdiam hapos
  -- the number of prime-power divisors of `a`
  have hSlog : ((a.divisors.filter fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card : ℝ) *
      Real.log 2 ≤ Real.log a := by
    have hvm : ∑ i ∈ a.divisors, ArithmeticFunction.vonMangoldt i = Real.log a :=
      ArithmeticFunction.vonMangoldt_sum
    rw [← hvm]
    calc _ = ∑ _d ∈ a.divisors.filter (fun d => ArithmeticFunction.vonMangoldt d ≠ 0),
            Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ a.divisors.filter (fun d => ArithmeticFunction.vonMangoldt d ≠ 0),
            ArithmeticFunction.vonMangoldt d :=
          Finset.sum_le_sum fun d hd => vonMangoldt_ge_log_two (Finset.mem_filter.1 hd).2
      _ ≤ ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hapos' : (0 : ℝ) < a := by exact_mod_cast hapos
  have hloga : Real.log a ≤ Real.log P.N := Real.log_le_log hapos' (by exact_mod_cast haN)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set M := ⌈2 * Real.log (P.N : ℝ)⌉₊ with hM
  have hMge : 2 * Real.log (P.N : ℝ) ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < 2 * Real.log (P.N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM3 : 3 ≤ M := by
    have : (3 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hSM : (a.divisors.filter fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card ≤ M := by
    have h0 : (0 : ℝ) ≤ ((a.divisors.filter fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card : ℝ) :=
      Nat.cast_nonneg _
    have h1' := mul_le_mul_of_nonneg_left hl2.le h0
    have h1 : ((a.divisors.filter fun d => ArithmeticFunction.vonMangoldt d ≠ 0).card : ℝ) ≤ M := by
      linarith
    exact_mod_cast h1
  have hMdiv := sum_vonMangoldt_div_le hM3 hSM
  set t := P.llN with ht
  have hMr0 : (0 : ℝ) < M := by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM3
    linarith
  have hlogM : Real.log M ≤ t + 2 := by
    have h1 : (M : ℝ) ≤ 3 * Real.log (P.N : ℝ) := by linarith
    have h2 := Real.log_le_log hMr0 h1
    rw [Real.log_mul (by norm_num) (show (0 : ℝ) < Real.log (P.N : ℝ) by linarith).ne'] at h2
    have h3 : Real.log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h4 : Real.log (Real.log (P.N : ℝ)) = t := rfl
    linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM3
    linarith)
  have hMM : Real.log M * (2 + Real.log M) ≤ (t + 2) * (t + 4) := by
    have := mul_le_mul hlogM (show 2 + Real.log M ≤ 2 + (t + 2) by linarith)
      (by linarith) (by linarith)
    nlinarith
  have hDr : (D : ℝ) ≤ L := by exact_mod_cast hDL
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hlogaL : Real.log a ≤ L := by
    have h1 := Real.log_le_sub_one_of_pos hapos'
    have h2 : (a : ℝ) ≤ q := by exact_mod_cast haq.le
    have h3 : (q : ℝ) ≤ D := by exact_mod_cast hqle
    linarith
  have hsumB : ∑ g ∈ P.block s.1, Real.log (Nat.gcd g a : ℕ) ≤ L * (t + 3) ^ 2 := by
    refine hsum.trans ?_
    have h1 : (D : ℝ) * ∑ d ∈ a.divisors, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        L * ((t + 2) * (t + 4)) := by
      have h2 := mul_le_mul_of_nonneg_left (hMdiv.trans hMM) hD0
      have h3 : (D : ℝ) * ((t + 2) * (t + 4)) ≤ L * ((t + 2) * (t + 4)) :=
        mul_le_mul_of_nonneg_right hDr (mul_nonneg (by linarith) (by linarith))
      linarith
    linarith only [h1, hlogaL]
  -- numerics: `ln B / 4 ≥ 20 (t+3)²`
  have hW : 20 * (t + 3) ^ 2 ≤ 1 / 4 * Real.log P.B := by
    have h1 : (t + 3) ^ 2 ≤ 4 * (t + 1) ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : 1 ≤ (t + 1) ^ 2 := by nlinarith
    linarith
  have hWpos : 0 < (t + 3) ^ 2 := by positivity
  have hX0 : (0 : ℝ) ≤ B2.card := Nat.cast_nonneg _
  have hB2L : 20 * (B2.card : ℝ) ≤ L := by
    have h1 := mul_le_mul_of_nonneg_right hW hX0
    have h2 : 20 * (B2.card : ℝ) * (t + 3) ^ 2 ≤ L * (t + 3) ^ 2 := by
      linarith only [hmark, hsumB, h1]
    exact le_of_mul_le_mul_right h2 hWpos
  -- assembly
  set A' := (P.block s.1).filter
    (fun g : ℕ => ¬ q ∣ g ∧ ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4)) with hA'
  have hsub : P.block s.1 ⊆ (A' ∪ B1) ∪ B2 := by
    intro g hg
    by_cases h1 : q ∣ g
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h1⟩))
    · by_cases h2 : (P.B : ℝ) ^ ((1 : ℝ) / 4) < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hg, h1, not_lt.1 h2⟩))
  have hcard : L ≤ A'.card + B1.card + B2.card := by
    rw [hL']
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcardR : (L : ℝ) ≤ A'.card + B1.card + B2.card := by exact_mod_cast hcard
  have hB1R : 100000 * (B1.card : ℝ) ≤ L := by exact_mod_cast hB1L
  refine ⟨A', Finset.filter_subset _ _, ?_, fun g0 hg0 => (Finset.mem_filter.1 hg0).2⟩
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have : (9 : ℝ) * L ≤ 10 * A'.card := by linarith
  rw [← hL']
  exact_mod_cast this

open Classical in
set_option maxHeartbeats 4000000 in
/-- **L4.3 sub-step (window average)** (PDF p. 33): for good `g₀`, the progression
`c + q₀ k` (`0 ≤ k ≤ 2R`) of valid second coordinates inside `I^{(s₁)}`, covering all but `2q₀`
of the block, has `z = z₀ + a t` (`|t| ≤ R`), where `z₀ = z_c + aR`. Lemma 3.5(4)(a) applies
(`ω(a) ≤ 2 ln N`, `gcd(z₀, a) = gcd(g₀, a) ≤ B^{1/4} ≤ y^{3/10}`, `a ≤ E_{q₀} ≤ Q_AP`,
`f ∤ a` for `f ∈ S_bad`, window `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]`, and `|z₀ − z̄| ≪
M_G^{-1} z̄`), giving the average of `w̃_{ȳ,ū}` over the window within `e^{−27(ln ln N)²}` of
`ν(z₀)`, and `ν(z₀)` is within `e^{−28(ln ln N)²}` of `ν(z̄)` by L3.5(3) continuity. -/
theorem fibre_window_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ c R m z0 : ℕ, w.1 = (m : ℤ) → (q : ℤ) ∣ w.1 * c - w.2 * g0 →
      (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) →
      (z0 : ℤ) = Params.zab g0 c q w + m * R →
      (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q →
      |∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (wt (P.tbar q s w).2 (P.tbar q s w).1 ((z0 : ℤ) + m * t) : ℝ) -
        (2 * (R : ℝ) + 1) *
          nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1| ≤
        4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) *
          nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4a hC
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw g0 hg0m hg0q hg0gcd c R m z0 hm hc hmem hz
    hcard => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hL := h3 P hP hN3
  have h4a := h1 P hP hN1
  have hcont := h2 P hP hN2
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨hE1, hE2, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  obtain ⟨hwgcd, hwS, -, hwtune⟩ := hw'.2
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hlam := hL.lam
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hGnat : 1 ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact this
  have hG1 : (1 : ℝ) ≤ P.G := by exact_mod_cast hGnat
  -- the block points
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  have hg1m : c + q * R ∈ P.block s.2 := hmem R (by omega)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGd, hGd'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  -- `m = w.1`
  have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
  have hm1 : 3 * (P.Efun q : ℝ) / 4 ≤ m := by rw [hmr]; exact hb1
  have hm2 : (m : ℝ) ≤ P.Efun q := by rw [hmr]; exact hb2
  have hmpos : (0 : ℝ) < m := by linarith
  have hmpos0 : 0 < m := by exact_mod_cast hmpos
  have hmN : m ≤ P.N := by
    have hmq : (m : ℝ) < q := by linarith
    have hmq' : m < q := by exact_mod_cast hmq
    have := Params.Q0_le_N (P := P)
    omega
  -- `z₀`
  obtain ⟨k, hk⟩ := hc
  have hzab : Params.zab g0 c q w = k := by
    unfold Params.zab
    rw [hk]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hqp.ne_zero)
  have hz' : (z0 : ℤ) = k + m * R := by rw [hz, hzab]
  have e : w.1 * ((c + q * R : ℕ) : ℤ) - w.2 * g0 = q * (z0 : ℤ) := by
    rw [hz']; push_cast
    linear_combination hk + (q : ℤ) * R * hm
  have hzr : zrat q (g0, c + q * R) w = (z0 : ℚ) := by
    show ((w.1 * ((c + q * R : ℕ) : ℤ) - w.2 * (g0 : ℤ) : ℤ) : ℚ) / (q : ℚ) = (z0 : ℚ)
    rw [e]
    push_cast
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hqp.ne_zero)
  have hzR : ((zrat q (g0, c + q * R) w : ℚ) : ℝ) = (z0 : ℝ) := by
    rw [hzr, Rat.cast_natCast]
  have eR : (w.1 : ℝ) * ((c : ℝ) + q * R) - (w.2 : ℝ) * g0 = q * z0 := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) e
    push_cast at h
    linarith
  -- the tuned pair
  obtain ⟨yb, ub, htb⟩ : ∃ yb ub : ℕ, P.tbar q s w = (ub, yb) :=
    ⟨(P.tbar q s w).2, (P.tbar q s w).1, rfl⟩
  have hg's : (g0, c + q * R) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  have htune : P.tuned (zrat q (g0, c + q * R) w) P.J = (ub, yb) := by
    rw [← htb]; exact hwtune _ hg's
  have hT : P.TunedGood (zrat q (g0, c + q * R) w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw'.1 hGg hGg' hGd hGd'
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  simp only [htune] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  have hAdm : P.Admissible yb ub := ⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩
  have hyb0 : (0 : ℝ) < yb := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hybpos : 0 < yb := by exact_mod_cast hyb0
  have hκ : 0 ≤ κ0 := by
    unfold κ0; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog' : |4 * (ub : ℝ) * (Real.log yb - κ0) - Real.log (z0 : ℝ)| ≤ 1 / 2 := by
    rw [hzR] at hlog; exact hlog
  -- real facts
  have hGr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
  have hGr' : (c : ℝ) ≤ 2 * P.G := by exact_mod_cast hGc'
  have hg0r : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
  have hg1r : (P.G : ℝ) ≤ (c : ℝ) + q * R := by exact_mod_cast hGd
  have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
  have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
  have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * ((c : ℝ) + q * R) :=
    mul_le_mul hb1 hg1r hG0.le hw1nn
  have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
    mul_le_mul hb4 hg0r (Nat.cast_nonneg _) (by linarith)
  have hzlow : (P.Efun q : ℝ) * P.G / 4 ≤ q * z0 := by linarith
  have hz0pos : (0 : ℝ) < z0 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hEpos hG0]
  -- `X₀ = z₀ - m R`
  have hX0eq : (q : ℝ) * ((z0 : ℝ) - m * R) = (m : ℝ) * c - (w.2 : ℝ) * g0 := by
    rw [hmr]; linarith
  have p3 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (m : ℝ) * c := mul_le_mul hm1 hGr hG0.le hmpos.le
  have hX0low : (P.Efun q : ℝ) * P.G / 4 ≤ (q : ℝ) * ((z0 : ℝ) - m * R) := by
    rw [hX0eq]; linarith
  have hX0up : (q : ℝ) * ((z0 : ℝ) - m * R) ≤ 2 * m * P.G := by
    rw [hX0eq]
    have h1 := mul_le_mul_of_nonneg_left hGr' hmpos.le
    have h2 := mul_nonneg hw2nn (Nat.cast_nonneg (α := ℝ) g0)
    linarith
  -- sizes of the block
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  have hqD3 : q * q * q ≤ D := by
    rw [hD]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hq6 : 6 * q ≤ D := by
    have hqq : 6 ≤ q * q := by
      have := Nat.mul_le_mul h20 h20
      omega
    calc 6 * q ≤ (q * q) * q := Nat.mul_le_mul_right q hqq
      _ ≤ D := hqD3
  have hcardD : D ≤ (P.block s.2).card := by rw [hD]; exact Params.block_card_ge hs2
  have h2Rq_nat : q * (2 * R) ≤ D := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    rw [← hD] at this
    omega
  have hD2R_nat : D ≤ 2 * (q * (2 * R)) := by
    have e1 : q * (2 * R + 1) = q * (2 * R) + q := by ring
    omega
  have hDn_nat : D * P.nG ≤ P.G + 1 := by rw [hD]; exact Nat.div_mul_le_self _ _
  have hD1_nat : P.G + 1 < P.nG * (D + 1) := by
    rw [hD]; exact Nat.lt_mul_div_succ _ P.nG_pos
  have h2Rq : (q : ℝ) * (2 * R) ≤ D := by exact_mod_cast h2Rq_nat
  have hD2R : (D : ℝ) ≤ 2 * (q * (2 * R)) := by exact_mod_cast hD2R_nat
  have hDn : (D : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hDn_nat
  have hD1 : (P.G : ℝ) + 1 < P.nG * (D + 1) := by exact_mod_cast hD1_nat
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hnG0 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (D : ℝ) + 1 ≤ 2 * D by linarith) hnG0
    linarith
  -- exponentials
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have haδ : 8 ≤ exp (30 * P.llN ^ 2) * exp (-29 * P.llN ^ 2) := by
    rw [← exp_add]
    have h := add_one_le_exp (P.llN ^ 2)
    have e : 30 * P.llN ^ 2 + -29 * P.llN ^ 2 = P.llN ^ 2 := by ring
    rw [e]; linarith
  have hδ0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hD4 : 4 * (D : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) := by
    have ha0 := exp_pos (30 * P.llN ^ 2)
    have h1 : 4 * (D : ℝ) * exp (30 * P.llN ^ 2) ≤ 8 * P.G := by
      have := mul_le_mul_of_nonneg_left hnGa hD0
      linarith
    have h2 : 8 * (P.G : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) * exp (30 * P.llN ^ 2) := by
      have := mul_le_mul_of_nonneg_left haδ hG0.le
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) ha0
  -- window, upper bound
  have hH_up : 2 * (m : ℝ) * R ≤ ((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    have a1 : (q : ℝ) * (2 * (m : ℝ) * R) ≤ P.Efun q * D := by
      have b1 : (m : ℝ) * ((q : ℝ) * (2 * R)) ≤ (m : ℝ) * D :=
        mul_le_mul_of_nonneg_left h2Rq hmpos.le
      have b2 : (m : ℝ) * D ≤ P.Efun q * D := mul_le_mul_of_nonneg_right hm2 hD0
      linarith
    have a2 : (P.Efun q : ℝ) * (4 * D) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have a3 : (P.Efun q : ℝ) * P.G / 4 * exp (-29 * P.llN ^ 2) ≤
        ((q : ℝ) * ((z0 : ℝ) - m * R)) * exp (-29 * P.llN ^ 2) :=
      mul_le_mul_of_nonneg_right hX0low hδ0.le
    have a4 : (q : ℝ) * (2 * (m : ℝ) * R) ≤
        (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2)) := by linarith
    exact le_of_mul_le_mul_left a4 hq0
  -- window, lower bound
  have hL13 : L13 P.N (-1 / 5) = exp (-(Lambda13 (P.N : ℝ) / 5)) := by
    unfold L13; congr 1; ring
  have hbL : 8 * (exp (30 * P.llN ^ 2 + 1) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤ 1 := by
    rw [← exp_add]
    have hx : 30 * P.llN ^ 2 + 1 + -(Lambda13 (P.N : ℝ) / 5) ≤ -300 := by
      nlinarith [hlam2, sq_nonneg P.llN, ht105]
    have := exp_le_inv_200 hx
    linarith
  have hL0 : 0 ≤ exp (-(Lambda13 (P.N : ℝ) / 5)) := (exp_pos _).le
  have h4GL : 4 * (P.G : ℝ) * exp (-(Lambda13 (P.N : ℝ) / 5)) ≤ D := by
    have s1 : (P.G : ℝ) * exp (-(Lambda13 (P.N : ℝ) / 5)) ≤
        2 * P.nG * D * exp (-(Lambda13 (P.N : ℝ) / 5)) :=
      mul_le_mul_of_nonneg_right hGnd hL0
    have s2 : (P.nG : ℝ) * (D * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        exp (30 * P.llN ^ 2 + 1) * (D * exp (-(Lambda13 (P.N : ℝ) / 5))) :=
      mul_le_mul_of_nonneg_right hnGb (mul_nonneg hD0 hL0)
    have s3 : 8 * (exp (30 * P.llN ^ 2 + 1) * exp (-(Lambda13 (P.N : ℝ) / 5))) * D ≤ 1 * D :=
      mul_le_mul_of_nonneg_right hbL hD0
    linarith
  have hH_low : ((z0 : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R := by
    rw [hL13]
    have b1 : (m : ℝ) * D ≤ 2 * ((m : ℝ) * (q * (2 * R))) := by
      have := mul_le_mul_of_nonneg_left hD2R hmpos.le
      linarith
    have b2 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        2 * m * P.G * exp (-(Lambda13 (P.N : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_right hX0up hL0
      linarith
    have b3 : (m : ℝ) * (4 * P.G * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤ (m : ℝ) * D :=
      mul_le_mul_of_nonneg_left h4GL hmpos.le
    have b4 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        (q : ℝ) * (2 * (m : ℝ) * R) := by linarith
    exact le_of_mul_le_mul_left b4 hq0
  -- gcd condition
  have hgcd : (Nat.gcd z0 m : ℝ) ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) := by
    have hd1 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have hd2 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (z0 : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hdk : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ k := by
      have e1 : k = (z0 : ℤ) - m * R := by rw [hz']; ring
      rw [e1]
      exact dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
    have hdw1 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ w.1 := by rw [hm]; exact hd1
    have hdw2g : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ w.2 * g0 := by
      have e2 : w.2 * (g0 : ℤ) = w.1 * c - q * k := by linear_combination (-1 : ℤ) * hk
      rw [e2]
      exact dvd_sub (dvd_mul_of_dvd_left hdw1 _) (dvd_mul_of_dvd_right hdk _)
    have hcop : IsCoprime ((Nat.gcd z0 m : ℕ) : ℤ) w.2 :=
      (Int.isCoprime_iff_gcd_eq_one.2 hwgcd).of_isCoprime_of_dvd_left hdw1
    have hdg0 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (g0 : ℤ) := hcop.dvd_of_dvd_mul_left hdw2g
    have hdg : Nat.gcd z0 m ∣ Int.gcd (g0 : ℤ) w.1 := Int.dvd_gcd hdg0 hdw1
    have hgpos : 0 < Int.gcd (g0 : ℤ) w.1 :=
      Int.gcd_pos_of_ne_zero_right _ (by rw [hm]; exact_mod_cast hmpos0.ne')
    have hdle : ((Nat.gcd z0 m : ℕ) : ℝ) ≤ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hgpos hdg
    have hB1' : (1 : ℝ) ≤ P.B := by
      have := Params.B_ge hP hL
      have h1 : (1 : ℕ) ≤ P.B := le_trans (Nat.one_le_two_pow) this
      exact_mod_cast h1
    have hBy : (P.B : ℝ) ^ ((1 : ℝ) / 4) ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) := by
      calc (P.B : ℝ) ^ ((1 : ℝ) / 4) ≤ (P.B : ℝ) ^ (0.297 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1' (by norm_num)
        _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_mul hB0.le]; congr 1; norm_num
        _ ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
    exact hdle.trans (hg0gcd.trans hBy)
  -- the `Q_AP` bound
  have hlogz : Real.log (P.Efun q : ℝ) + Real.log (P.G : ℝ) - (Real.log 4 + Real.log (q : ℝ)) ≤
      Real.log (z0 : ℝ) := by
    have h1 : (P.Efun q : ℝ) * P.G / (4 * q) ≤ z0 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hq0)]; linarith
    have h2 := Real.log_le_log (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) h1
    rwa [Real.log_div (mul_ne_zero hEpos.ne' hG0.ne') (mul_pos (by norm_num) hq0).ne',
      Real.log_mul hEpos.ne' hG0.ne', Real.log_mul (by norm_num) hq0.ne'] at h2
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hQAP : m ≤ QAP yb ub := by
    unfold QAP x1
    apply Nat.le_floor
    have hxpos : (0 : ℝ) < ((yb ^ ub : ℕ) : ℝ) := by exact_mod_cast pow_pos hybpos _
    have hrhs : 0 < ((yb ^ ub : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (yb : ℝ) ^ (-(1 : ℝ) / 16) :=
      mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hyb0 _)
    rw [← Real.log_le_log_iff hmpos hrhs, Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne'
      (Real.rpow_pos_of_pos hyb0 _).ne', Real.log_rpow hxpos, Real.log_rpow hyb0]
    have hlogx : Real.log ((yb ^ ub : ℕ) : ℝ) = ub * Real.log yb := by
      push_cast; exact Real.log_pow _ _
    rw [hlogx]
    have hlm : Real.log m ≤ Real.log (P.Efun q : ℝ) := Real.log_le_log hmpos hm2
    have hly : Real.log yb ≤ Real.log q + 1 := by
      have : Real.log (yb : ℝ) ≤ Real.log (P.Q0 : ℝ) :=
        Real.log_le_log hyb0 (by exact_mod_cast hy4)
      linarith
    have hlq : Real.log q ≤ Real.log (P.Q0 : ℝ) := hlq2
    have hukap : 0 ≤ (ub : ℝ) * κ0 := mul_nonneg (Nat.cast_nonneg _) hκ
    have hΛ23 : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
      rw [e2]; exact mul_le_mul_of_nonneg_right hU (by linarith)
    obtain ⟨hl1, hl2⟩ := abs_le.1 hlog'
    linarith
  -- the hypotheses of Lemma 3.5(4)(a)
  have hAP : AP4Hyp P yb ub z0 m :=
    ⟨hAdm, omega_le_two_log hmpos0 hmN, hgcd, le_trans hlog' (by norm_num)⟩
  have hF : ∀ f ∈ Fbad P.N yb ub, ¬ f ∣ m := by
    intro f hf hfm
    have hpos : 0 < (P.tuned (zrat q (g0, c + q * R) w) P.J).2 := by rw [htune]; exact hybpos
    obtain ⟨ℓ, hℓ, hk2, hkJ, hyg⟩ := Params.tuned_spec hpos
    rw [htune] at hyg
    have hsub := Params.fbad_subset_Sbad hk2 hkJ hℓ hu2 hyg hAdm
    exact hwS f (hsub hf) (by rw [hm]; exact Int.natCast_dvd_natCast.2 hfm)
  have key : ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |avgW yb ub z0 m R - nu (z0 : ℝ) yb ub| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) yb ub :=
    h4a yb ub z0 R m hAP hQAP hF
  have hkey := key hH_low hH_up
  -- continuity of `ν`
  have hbs0 := Params.blockStart_le_of_mem hg0m
  have hbs1 := Params.blockStart_le_of_mem hg1m
  rw [← hD] at hbs0 hbs1
  have hbs0a : (P.blockStart s.1 : ℝ) ≤ g0 := by exact_mod_cast hbs0.1
  have hbs0b : (g0 : ℝ) ≤ P.blockStart s.1 + D := by exact_mod_cast hbs0.2
  have hbs1a : (P.blockStart s.2 : ℝ) ≤ (c : ℝ) + q * R := by exact_mod_cast hbs1.1
  have hbs1b : (c : ℝ) + q * R ≤ P.blockStart s.2 + D := by exact_mod_cast hbs1.2
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  have hdiff : (q : ℝ) * (((P.zbar q s w : ℚ) : ℝ) - z0) =
      -((w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2)) +
        (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) := by
    have hqA : (q : ℝ) * (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q) =
        (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by field_simp
    rw [ezb, mul_sub, hqA]
    linarith
  have hA1 : (w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2) ≤ P.Efun q * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (c : ℝ) + q * R - P.blockStart s.2 ≤ D by linarith)
      hw1nn
    have h2 := mul_le_mul_of_nonneg_right hb2 hD0
    linarith
  have hA0 : 0 ≤ (w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2) :=
    mul_nonneg hw1nn (by linarith)
  have hB1' : (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) ≤ P.Efun q * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (g0 : ℝ) - P.blockStart s.1 ≤ D by linarith)
      hw2nn
    have h2 : (w.2 : ℝ) * D ≤ P.Efun q * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD0
    linarith
  have hB0' : 0 ≤ (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) :=
    mul_nonneg hw2nn (by linarith)
  have hED : (P.Efun q : ℝ) * D ≤ q * z0 * exp (-29 * P.llN ^ 2) := by
    have a2 : (P.Efun q : ℝ) * (4 * D) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have a3 : (P.Efun q : ℝ) * P.G * exp (-29 * P.llN ^ 2) ≤
        4 * (q * z0) * exp (-29 * P.llN ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hzlow]) hδ0.le
    linarith only [a2, a3]
  have hdist : |((P.zbar q s w : ℚ) : ℝ) - z0| ≤ exp (-29 * P.llN ^ 2) * z0 := by
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hq0
      linarith only [hdiff, hA1, hB0', hED]
    · refine le_of_mul_le_mul_left ?_ hq0
      linarith only [hdiff, hA0, hB1', hED]
  have hcn := hcont yb ub hAdm (z0 : ℝ) hz0pos (le_trans hlog' (by norm_num)) _ hdist
  -- numerics
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have he28le : exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have he27nn : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  have hν0 : 0 ≤ nu (z0 : ℝ) yb ub := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu ((P.zbar q s w : ℚ) : ℝ) yb ub := nu_nonneg43 _ _ _
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkey
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) yb ub ≤ 2 * nu ((P.zbar q s w : ℚ) : ℝ) yb ub := by linarith
  have g1 := mul_le_mul_of_nonneg_left hν0le he27nn
  have g2 := mul_le_mul_of_nonneg_right he28le hν0
  have hfin : |avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub| ≤
      4 * exp (-27 * P.llN ^ 2) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub := by
    rw [abs_le]
    constructor <;> linarith only [hk1, hk2, hc1, hc2, g1, g2]
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt yb ub ((z0 : ℤ) + m * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW yb ub z0 m R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1 : (0 : ℝ) < 2 * R + 1 := by positivity
  rw [htb]
  dsimp only
  rw [hS]
  have e : (2 * (R : ℝ) + 1) * avgW yb ub z0 m R -
      (2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub =
      (2 * (R : ℝ) + 1) * (avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub) := by ring
  rw [e, abs_mul, abs_of_pos hR1]
  calc (2 * (R : ℝ) + 1) * |avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub|
      ≤ (2 * (R : ℝ) + 1) * (4 * exp (-27 * P.llN ^ 2) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub) :=
        mul_le_mul_of_nonneg_left hfin hR1.le
    _ = 4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub) := by
        ring

open Classical in
/-- The original (one-sided, constant `99/100`) form of `fibre_window_sharp`. -/
theorem fibre_window (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ c R m z0 : ℕ, w.1 = (m : ℤ) → (q : ℤ) ∣ w.1 * c - w.2 * g0 →
      (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) →
      (z0 : ℤ) = Params.zab g0 c q w + m * R →
      (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q →
      (99 / 100) * (2 * (R : ℝ) + 1) *
          nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 ≤
        ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (wt (P.tbar q s w).2 (P.tbar q s w).1 ((z0 : ℤ) + m * t) : ℝ) := by
  refine ((fibre_window_sharp hC).and Params.evLargeN).mono fun P hP ⟨hsh, hL⟩ => ?_
  intro q s hs w hw g0 hg0 hq hgcd c R m z0 hm hc hmem hz hcard
  have h := hsh q s hs w hw g0 hg0 hq hgcd c R m z0 hm hc hmem hz hcard
  have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have e27 : exp (-27 * P.llN ^ 2) ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have hν0 := nu_nonneg43 ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1
  have hR1 : (0 : ℝ) < 2 * R + 1 := by positivity
  have hX : 0 ≤ (2 * (R : ℝ) + 1) *
      nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 := mul_nonneg hR1.le hν0
  have h1 := mul_le_mul_of_nonneg_right e27 hX
  have h2 := (abs_le.1 h).1
  nlinarith

open Classical in
/-- **L4.3 sub-step (first moment, one fibre)** (PDF p. 33): for `(a, b) ∈ B*_{q₀}`
and all `g₀ ∈ I^{(s₀)}` outside a set of at most `1/10` of the block (those with `q₀ ∣ g₀` or
`gcd(g₀, a) > B^{1/4}`, of relative size `≤ L_N(1/3,−0.44) + O(1/q₀)`), the valid `g₁ ∈ I^{(s₁)}`
(`q₀ ∣ a g₁ − b g₀`) form a progression `g₁min + q₀ t` of at least `0.99|I^{(s₁)}|/q₀` terms on
which `z_{a,b} = z₀ + a t`; Lemma 3.5(4)(a) (modulus `a ≤ E_{q₀} ≤ Q_AP`, free of `S_bad`, span
`H ∈ [X₀ L_N(1/3,−1/5), X₀ e^{−29(ln ln N)²}]`) and the continuity of `ν` in `X₀` (L3.5(3)) show the
average of `w̃` along it is `(1 − e^{−26(ln ln N)²})ν(z̄_{a,b}; ȳ, ū)`. -/
theorem mu_exp_fibre (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1, 9 * (P.block s.1).card ≤ 10 * A'.card ∧
      ∀ g0 ∈ A', (9 / 10) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) ≤
        ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
  classical
  obtain ⟨N₁, h1⟩ := fibre_good_g0 hC
  obtain ⟨N₂, h2⟩ := fibre_window hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q s hs w hw
  refine ⟨A', hA'sub, hA'card, fun g0 hg0 => ?_⟩
  obtain ⟨hg0q, hg0gcd⟩ := hA'good g0 hg0
  have hg0m : g0 ∈ P.block s.1 := hA'sub hg0
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  -- sizes of the block
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
      (le_trans (le_of_eq (by ring)) hQ3)
  have h200 : 200 * q ≤ (P.block s.2).card := by
    have : 200 ≤ q * q := by nlinarith
    exact le_trans (Nat.mul_le_mul_right q this) (le_trans hq3 hcardD)
  have hqc : q ≤ (P.block s.2).card := by omega
  have hne : (P.block s.2).Nonempty := Finset.card_pos.1 (by omega)
  have hS := Params.block_eq_Icc hne
  -- the pair `(a, b)`
  have ha0 : 0 ≤ w.1 := by
    have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  obtain ⟨c, R, hc, hmem, hcardle⟩ := exists_window hS hqp hqc (b := w.2) (g0 := g0) ha
  -- `z₀ ≥ 0`
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hnum : 0 ≤ w.1 * (c : ℤ) - w.2 * (g0 : ℤ) := by
    have hcr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
    have hgr : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
    have hG0 : (0 : ℝ) < P.G := (Params.G_log hP hL).2.2
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * c :=
      mul_le_mul hb1 hcr hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hgr (Nat.cast_nonneg _) (by linarith)
    have : (0 : ℝ) ≤ (w.1 : ℝ) * c - (w.2 : ℝ) * g0 := by
      nlinarith [mul_pos hEpos hG0]
    exact_mod_cast this
  have hz0 : 0 ≤ Params.zab g0 c q w + (m : ℤ) * R := by
    have : 0 ≤ Params.zab g0 c q w := Int.ediv_nonneg hnum (by positivity)
    have : (0 : ℤ) ≤ (m : ℤ) * R := by positivity
    omega
  have hz : (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) = Params.zab g0 c q w + m * R :=
    Int.toNat_of_nonneg hz0
  have hwin := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hlow := Params.Yab_window_lower hqp hg0q hb hm hc hmem hz
    (fun g1 => (Params.Yab_mem hP hL hs0 hw (g0, g1)).1)
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  set Sg := ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) with hSg
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  have hSig : (99 / 100) * (2 * (R : ℝ) + 1) * ν ≤ Sg := hwin.trans hlow
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hK200 : 200 * (q : ℝ) ≤ K := by rw [hK]; exact_mod_cast h200
  have hKle : K ≤ q * (2 * (R : ℝ) + 1) + 2 * q := by rw [hK]; exact_mod_cast hcardle
  have hqr : (99 / 100) * K ≤ q * (2 * (R : ℝ) + 1) := by linarith
  have e : (9 / 10) * K * (ν / q) = ((9 / 10) * K * ν) / q := by ring
  rw [e, div_le_iff₀ hq0]
  have hKν : 0 ≤ K * ν := mul_nonneg (by linarith) hν0
  have h_a := mul_le_mul_of_nonneg_right hSig hq0.le
  have h_b := mul_le_mul_of_nonneg_right hqr hν0
  nlinarith

open Classical in
/-- **L4.3 sub-step (first moment, one pair)** (PDF p. 33): for `(a, b) ∈ B*_{q₀}`,
the valid `g₁ ∈ I^{(s₁)}` for fixed `g₀` form a progression `g₁min + q₀ s` with modulus
`a ≤ E_{q₀} ≤ Q_AP`, free of `S_bad`, and span `H ∈ [X₀ L_N(1/3,−1/5), X₀ e^{−29(ln ln N)²}]`;
`gcd(g₀, a) > B^{1/4}` has probability `≤ L_N(1/3,−0.44) ≪ ν`; then Lemma 3.5(4)(a) and
Lemma 3.5(3) (`nu` continuity) give `E_I[Y_{a,b}] = (1 + O(e^{−27(ln ln N)²}))ν_{a,b}/q₀
≥ ν_{a,b}/(2q₀)`. -/
-- UNCHECKED statement: `zbar` cast to `ℝ` as the first argument of `nu`; order `(y*, u₀) = (.2, .1)`
-- of `tbar` as in `Yab`; exact fibre/average bookkeeping (via `lemma_3_5_4a`, `lemma_3_5_3_continuity`).
theorem mu_step_exp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / (2 * q) ≤
        (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := by
  classical
  obtain ⟨N₁, h1⟩ := mu_exp_fibre hC
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs w hw => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨A', hA'sub, hA'card, hfib⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q s hs w hw
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hApos : 0 < A.card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).1⟩
  have hBpos : 0 < B1.card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).2⟩
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hAr : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hBr : (0 : ℝ) < B1.card := by exact_mod_cast hBpos
  have hI : ((P.subBlock s).card : ℝ) = A.card * B1.card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  have hsumP : ∑ g ∈ P.subBlock s, P.Yab q s w g =
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    unfold Params.subBlock; rw [Finset.sum_product]
  have hnn : ∀ g0 ∈ A, 0 ≤ ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := fun g0 _ =>
    Finset.sum_nonneg fun g1 _ => (Params.Yab_mem hP hL hs hw (g0, g1)).1
  have hge : (A'.card : ℝ) * ((9 / 10) * (B1.card : ℝ) * (ν / q)) ≤
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    calc (A'.card : ℝ) * ((9 / 10) * (B1.card : ℝ) * (ν / q))
        = ∑ _g0 ∈ A', ((9 / 10) * (B1.card : ℝ) * (ν / q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g0 ∈ A', ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := Finset.sum_le_sum hfib
      _ ≤ ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA'sub fun g0 hg0 _ => hnn g0 hg0
  have hA'r : (9 / 10) * (A.card : ℝ) ≤ A'.card := by
    have : (9 : ℝ) * A.card ≤ 10 * A'.card := by exact_mod_cast hA'card
    linarith
  rw [hsumP, hI, div_le_div_iff₀ (by linarith) (mul_pos hAr hBr)]
  set S0 := ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) with hS0
  have hk : 0 ≤ (9 / 10) * (B1.card : ℝ) * (ν / q) := by
    have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
    exact mul_nonneg (mul_nonneg (by norm_num) hBr.le) this
  have h2' := mul_le_mul_of_nonneg_right hA'r hk
  have hS : (81 / 100) * ((A.card : ℝ) * B1.card * (ν / q)) ≤ S0 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right hS hq0.le
  have e : (A.card : ℝ) * B1.card * (ν / q) * q = A.card * B1.card * ν := by field_simp
  have hpos := mul_nonneg (mul_nonneg hAr.le hBr.le) hν0
  nlinarith

/-- **L4.3 sub-step (`ν_{a,b}` lower bound)** (PDF p. 33): `ν_{a,b} ≥ L_N(1/3,−0.17)`
by Lemma 2.8(4) (`TunedGood`) and Lemma 3.5(3) (`lemma_3_5_3_bounds`). -/
-- UNCHECKED statement: the exponent `−0.17` (Lemma 3.5(3) as formalised gives `L13(−0.97)` from its
-- 3rd/4th conjunct; the paper's `−0.17` needs the first conjunct `ZP^{4u₀−1}/(4u₀)!`); if this is
-- not derivable, the constant `3.82` in `lemma_4_3_step_mu` is the thing to re-check.
theorem mu_step_nu (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      L13 P.N (-0.17) ≤
        nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 := by
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs w hw => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  have hb := h1 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  obtain ⟨hg0, hg0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hg1, hg1'⟩ := Params.blockStart_range hP hL hq' hs2
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hBq := (Params.top_range hP hL hqtop hq2).1
  have hw' := Finset.mem_filter.1 hw
  have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  have hT' : P.TunedGood (P.zbar q s w) P.J 0.16 := hT
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  rw [htb]
  obtain ⟨hu1, hu2, -, -, hy5, hy6, h4u, hz, h8⟩ := hT'
  -- positivity of `z̄`
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hGr : (P.G : ℝ) ≤ P.blockStart s.1 := by exact_mod_cast hg0
  have hGr' : (P.blockStart s.1 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg0'
  have hGs : (P.G : ℝ) ≤ P.blockStart s.2 := by exact_mod_cast hg1
  have hGs' : (P.blockStart s.2 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg1'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hbs1 : (0 : ℝ) ≤ P.blockStart s.1 := by linarith
  have hzpos : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) := by
    have e : ((P.zbar q s w : ℚ) : ℝ) =
        ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
      unfold Params.zbar zrat
      first | (push_cast; done) | (push_cast; ring)
    rw [e]
    refine div_pos ?_ hq0
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * P.blockStart s.2 :=
      mul_le_mul hb1 hGs hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * P.blockStart s.1 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hGr' hbs1 (by linarith)
    nlinarith [mul_pos hEpos hG0]
  have hU := hL.U
  have hadm' : P.Admissible (P.tuned (P.zbar q s w) P.J).2 (P.tuned (P.zbar q s w) P.J).1 :=
    ⟨hy5, hy6, hu1, hu2, by linarith, h8⟩
  have hbb := hb _ _ hadm' ((P.zbar q s w : ℚ) : ℝ) hzpos (hz.trans (by norm_num))
  exact (Params.nu_rat_Lbound hP hL hy5 hy6 (le_trans (le_max_left _ _) hu1) h4u).trans hbb.2.2.2

/-- Numerics: `E²/100 · L_N(1/3,−0.17)/(2q) ≥ L_N(1/3, 3.82)`, since `E² ≥ q e^{4Λ−12}`. -/
theorem mu_numeric {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    L13 P.N 3.82 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by
  obtain ⟨hE, -, h1000⟩ := Params.E_log hP hL hBq hqQ
  have hlam := hL.lam
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold L13
  generalize Lambda13 (P.N : ℝ) = Λ at hlam hE ⊢
  have hE0 : (0 : ℝ) < P.Efun q := by linarith
  -- UNCHECKED: name/direction of `Real.le_log_iff_exp_le`
  have hEe : exp (log (q : ℝ) / 2 + 2 * Λ - 6) ≤ P.Efun q := (Real.le_log_iff_exp_le hE0).1 hE
  have hE2 : (q : ℝ) * exp (4 * Λ - 12) ≤ (P.Efun q : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (exp_pos _).le hEe 2
    have e : exp (log (q : ℝ) / 2 + 2 * Λ - 6) ^ 2 = q * exp (4 * Λ - 12) := by
      rw [← exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (log (q : ℝ) / 2 + 2 * Λ - 6) = log q + (4 * Λ - 12) := by
        push_cast; ring
      rw [this, exp_add, exp_log hq0]
    rwa [e] at h
  have hexp : (200 : ℝ) ≤ exp (0.01 * Λ - 12) := by
    have h2 : (45 : ℝ) ≤ exp ((0.01 * Λ - 12) / 2) := by
      have := add_one_le_exp ((0.01 * Λ - 12) / 2)
      linarith
    calc (200 : ℝ) ≤ 45 * 45 := by norm_num
      _ ≤ exp ((0.01 * Λ - 12) / 2) * exp ((0.01 * Λ - 12) / 2) :=
        mul_le_mul h2 h2 (by norm_num) (exp_pos _).le
      _ = exp (0.01 * Λ - 12) := by rw [← exp_add]; congr 1; ring
  have hkey : 200 * exp (3.82 * Λ) ≤ exp (4 * Λ - 12) * exp (-0.17 * Λ) := by
    have e : exp (4 * Λ - 12) * exp (-0.17 * Λ) = exp (3.82 * Λ) * exp (0.01 * Λ - 12) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hexp (exp_pos (3.82 * Λ)).le
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  have hb := exp_pos (-0.17 * Λ)
  have h5 : (q : ℝ) * exp (4 * Λ - 12) * exp (-0.17 * Λ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-0.17 * Λ) := mul_le_mul_of_nonneg_right hE2 hb.le
  have h6 := mul_le_mul_of_nonneg_left hkey hq0.le
  nlinarith [h5, h6]

/-- `mu_numeric` for all admissible primes. -/
theorem mu_numeric_ev : EvParams fun P => ∀ q ∈ P.admPrimes,
    L13 P.N 3.82 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q hq
  subst hPN
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hq
  have hqtop : P.Q0 < 2 * q := by omega
  exact mu_numeric hP hL hqp (Params.top_range hP hL hqtop hq2).1 hq2

/-- **L4.3 (first moment, assembled)**: `μ_rat = ∑_{(a,b) ∈ B*} E_I[Y_{a,b}]
≥ |B*| · L_N(1/3,−0.17)/(2q₀) ≥ (E²/100) · L_N(1/3,−0.17)/(2q₀)`. -/
theorem mu_lower_E (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) ≤ P.μrat q s := by
  have H := (mu_step_card hC).and ((mu_step_exp hC).and (mu_step_nu hC))
  refine H.mono fun P _ ⟨hcard, hexp, hnu⟩ => ?_
  intro q s hs
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have h1 : ∀ w ∈ P.Bstar q s, L13 P.N (-0.17) / (2 * q) ≤
      (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := fun w hw =>
    (div_le_div_of_nonneg_right (hnu q s hs w hw) (by linarith)).trans (hexp q s hs w hw)
  have h2 := Finset.card_nsmul_le_sum (P.Bstar q s) _ _ h1
  rw [nsmul_eq_mul] at h2
  have hnn : 0 ≤ L13 P.N (-0.17) / (2 * q) := by unfold L13; positivity
  have h3 := mul_le_mul_of_nonneg_right (hcard q s hs) hnn
  have h4 : P.μrat q s =
      ∑ w ∈ P.Bstar q s, (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := by
    unfold Params.μrat Params.Wrat
    rw [Finset.sum_comm, Finset.sum_div]
  rw [h4]
  exact h3.trans h2

theorem dvd_of_isCoprime_mul {M a n : ℤ} (h : IsCoprime M a) (hd : M ∣ a * n) : M ∣ n := by
  obtain ⟨u, v, huv⟩ := h
  have e : n = M * (u * n) + v * (a * n) := by linear_combination (-n) * huv
  have h2 : M ∣ M * (u * n) + v * (a * n) :=
    dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd v)
  rwa [← e] at h2

/-- A subset of a set of diameter `≤ D` whose elements are pairwise congruent mod `M` has at
most `D/M + 1` elements. -/
theorem card_le_of_dvd {A F : Finset ℕ} {D M : ℕ} (hM : 0 < M)
    (hD : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ D) (hF : F ⊆ A)
    (hdiv : ∀ x ∈ F, ∀ y ∈ F, (M : ℤ) ∣ (x : ℤ) - y) : F.card ≤ D / M + 1 := by
  classical
  rcases F.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]; simp
  have key := Params.card_class_le hM hD (x0 : ZMod M)
  refine le_trans (Finset.card_le_card ?_) key
  intro x hx
  refine Finset.mem_filter.2 ⟨hF hx, ?_⟩
  have h1 := hdiv x hx x0 hx0
  have h2 : (((x : ℤ) - x0 : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 h1
  push_cast at h2
  exact sub_eq_zero.1 h2

theorem nat_div_add_one_le {D m : ℕ} (hm : 0 < m) (h : m ≤ D) :
    (((D / m + 1 : ℕ)) : ℝ) ≤ 2 * (D : ℝ) / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((D / m : ℕ) : ℝ) ≤ (D : ℝ) / m := Nat.cast_div_le
  have h3 : (m : ℝ) ≤ D := by exact_mod_cast h
  push_cast
  rw [le_div_iff₀ hmr]
  have hmne : (m : ℝ) ≠ 0 := hmr.ne'
  have e : (D : ℝ) / m * m = D := by field_simp
  have h4 : ((D / m : ℕ) : ℝ) * m ≤ D := by
    calc _ ≤ (D : ℝ) / m * m := mul_le_mul_of_nonneg_right h1 hmr.le
      _ = D := e
  nlinarith

theorem fiber_card_le {B : Finset ℕ} {D M : ℕ} (hM : 0 < M)
    (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D) {a b : ℤ} (hc : IsCoprime (M : ℤ) a) (x : ℕ) :
    (B.filter fun y : ℕ => (M : ℤ) ∣ a * y - b * x).card ≤ D / M + 1 := by
  classical
  refine card_le_of_dvd hM hB (Finset.filter_subset _ _) ?_
  intro y hy y' hy'
  have h1 := (Finset.mem_filter.1 hy).2
  have h2 := (Finset.mem_filter.1 hy').2
  have h3 : (M : ℤ) ∣ a * ((y : ℤ) - y') := by
    have := dvd_sub h1 h2
    have e : a * (y : ℤ) - b * x - (a * y' - b * x) = a * ((y : ℤ) - y') := by ring
    rwa [e] at this
  exact dvd_of_isCoprime_mul hc h3

/-- Pure counting for the pruning step: the pairs `(g₀, g₁) ∈ A × B` (blocks of diameter `≤ D`)
with `q p² ∣ a g₁ − b g₀` number at most `21 |A||B|/(q p)` if `p ∣ a` and `21 |A||B|/(q p²)`
otherwise. -/
theorem prune_count {A B : Finset ℕ} {D q p : ℕ} (hq : q.Prime) (hp : p.Prime) {a b : ℤ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ D) (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D)
    (hDA : D ≤ A.card) (hDB : D ≤ B.card) (hqa : ¬ (q : ℤ) ∣ a)
    (hab : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b) (hD : q * p ^ 2 ≤ D) :
    (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
      (A.card : ℝ) * B.card *
        (21 / (q : ℝ) * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) := by
  classical
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := hp.pos
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hcq : IsCoprime (q : ℤ) a := (Irreducible.coprime_iff_not_dvd hqz.irreducible).2 hqa
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpD : p ≤ D := le_trans (le_trans (Nat.le_self_pow (n := 2) (by norm_num) p)
    (Nat.le_mul_of_pos_left _ hq0)) hD
  have hqD : q ≤ D := le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp0 2)) hD
  have hDr : (D : ℝ) ≤ A.card := by exact_mod_cast hDA
  have hDr' : (D : ℝ) ≤ B.card := by exact_mod_cast hDB
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hpa : (p : ℤ) ∣ a
  · rw [if_pos hpa]
    have hpb : ¬ (p : ℤ) ∣ b := hab.resolve_left (not_not.2 hpa)
    set A' := A.filter fun x => p ∣ x with hA'
    have hsub : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q) ⊆
        (A' ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 := by
      intro g hg
      obtain ⟨hgm, hq1, hp2⟩ := Finset.mem_filter.1 hg
      have hn : (q : ℤ) * ((a * g.2 - b * g.1) / q) = a * g.2 - b * g.1 :=
        Int.mul_ediv_cancel' hq1
      have hp1 : (p : ℤ) ∣ a * g.2 - b * g.1 := by
        have := Dvd.dvd.mul_left ((dvd_pow_self (p : ℤ) two_ne_zero).trans hp2) (q : ℤ)
        rwa [hn] at this
      have hbg : (p : ℤ) ∣ b * g.1 := by
        have h0 : (p : ℤ) ∣ a * g.2 := Dvd.dvd.mul_right hpa _
        have h := dvd_sub h0 hp1
        have e : a * g.2 - (a * g.2 - b * g.1) = b * g.1 := by ring
        rwa [e] at h
      have hg1 : (p : ℤ) ∣ (g.1 : ℤ) := (hpz.dvd_or_dvd hbg).resolve_left hpb
      have hgm' := Finset.mem_product.1 hgm
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨hgm'.1, Int.natCast_dvd_natCast.1 hg1⟩, hgm'.2⟩, hq1⟩
    have hcard1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card ≤ A'.card * (D / q + 1) :=
      (Finset.card_le_card hsub).trans (Params.card_filter_prod_fst_le A' B
        (fun x y => (q : ℤ) ∣ a * y - b * x) (D / q + 1)
        (fun x _ => fiber_card_le (b := b) hq0 hB hcq x))
    have hA'card : A'.card ≤ D / p + 1 :=
      card_le_of_dvd hp0 hA (Finset.filter_subset _ _) fun x hx y hy =>
        dvd_sub (Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 hx).2)
          (Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 hy).2)
    have h1 : (A'.card : ℝ) ≤ 2 * D / p :=
      le_trans (by exact_mod_cast hA'card) (nat_div_add_one_le hp0 hpD)
    have h2 : (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
        (A'.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    have h3 := nat_div_add_one_le hq0 hqD
    have hDD : (D : ℝ) * D ≤ (A.card : ℝ) * B.card := mul_le_mul hDr hDr' hD0 (Nat.cast_nonneg _)
    have hk : (0 : ℝ) ≤ 1 / ((q : ℝ) * p) := (one_div_pos.2 (mul_pos hqr hpr)).le
    calc _ ≤ (A'.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := h2
      _ ≤ (2 * D / p) * (2 * D / q) :=
          mul_le_mul h1 h3 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * ((D : ℝ) * D) * (1 / ((q : ℝ) * p)) := by ring
      _ ≤ 21 * ((A.card : ℝ) * B.card) * (1 / ((q : ℝ) * p)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hk
      _ = (A.card : ℝ) * B.card * (21 / (q : ℝ) * (1 / (p : ℝ))) := by ring
  · rw [if_neg hpa]
    have hM0 : 0 < q * p ^ 2 := Nat.mul_pos hq0 (pow_pos hp0 2)
    have hMc : (((q * p ^ 2 : ℕ)) : ℤ) = (q : ℤ) * (p : ℤ) ^ 2 := by push_cast; ring
    have hcM : IsCoprime (((q * p ^ 2 : ℕ)) : ℤ) a := by
      have h1 : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 hpa
      rw [hMc]
      exact hcq.mul_left h1.pow_left
    have hsub : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q) ⊆
        (A ×ˢ B).filter fun g : ℕ × ℕ => (((q * p ^ 2 : ℕ)) : ℤ) ∣ a * g.2 - b * g.1 := by
      intro g hg
      obtain ⟨hgm, hq1, hp2⟩ := Finset.mem_filter.1 hg
      have hn : (q : ℤ) * ((a * g.2 - b * g.1) / q) = a * g.2 - b * g.1 :=
        Int.mul_ediv_cancel' hq1
      refine Finset.mem_filter.2 ⟨hgm, ?_⟩
      have := mul_dvd_mul_left (q : ℤ) hp2
      rw [hn] at this
      rw [hMc]
      exact this
    have hcard1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card ≤ A.card * (D / (q * p ^ 2) + 1) :=
      (Finset.card_le_card hsub).trans (Params.card_filter_prod_fst_le A B
        (fun x y => (((q * p ^ 2 : ℕ)) : ℤ) ∣ a * y - b * x) (D / (q * p ^ 2) + 1)
        (fun x _ => fiber_card_le (b := b) hM0 hB hcM x))
    have h3 := nat_div_add_one_le hM0 hD
    rw [Nat.cast_mul, Nat.cast_pow] at h3
    have h2 : (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
        (A.card : ℝ) * ((D / (q * p ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    have hMr : (0 : ℝ) < (q : ℝ) * (p : ℝ) ^ 2 := mul_pos hqr (pow_pos hpr 2)
    have h4 : (2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2) ≤
        (B.card : ℝ) * (21 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) := by
      calc (2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2)
          ≤ (2 * (B.card : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) hMr.le
        _ = (B.card : ℝ) * (2 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) := by ring
        _ ≤ (B.card : ℝ) * (21 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) hqr.le) (by positivity))
              (Nat.cast_nonneg _)
    calc _ ≤ (A.card : ℝ) * ((D / (q * p ^ 2) + 1 : ℕ) : ℝ) := h2
      _ ≤ (A.card : ℝ) * ((2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ ≤ (A.card : ℝ) * ((B.card : ℝ) * (21 / (q : ℝ) * (1 / (p : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = _ := by ring

open Classical in
/-- **L4.3 sub-step (pruning, one pair and one prime)** (PDF p. 34): for
`(a, b) ∈ B*_{q₀}` and `p ∈ P(ȳ_{a,b})`, the probability over `I` that `q₀ ∣ ag₁ − bg₀` and
`p² ∣ z_{a,b}` is `≤ 21/(p q₀)` if `p ∣ a` and `≤ 21/(p² q₀)` if `p ∤ a` (progression of `g₁`
modulo `q₀`, then modulo `p²` resp. `p`, with the span `H ≥ q₀p²`). -/
-- UNCHECKED statement: constant 21 and the case split are read off the garbled paper line
-- (`21_{p|a}/(p q0) + 21_{p∤a}/(p² q0)`); the page image (p. 34) confirms this shape.
theorem prune_step_pair (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ p ∈ dyadicPrimes (P.tbar q s w).2,
      ∑ g ∈ P.subBlock s, P.pruneInd q s w p g ≤
        (P.subBlock s).card * (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs w hw p hpP
  subst hPN
  obtain ⟨hy, hyQ⟩ := Params.tbar_range hP hL hs hw
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  have hpp : p.Prime := (Weight.mem_primes.1 hpP).1
  have hpy : p ≤ (P.tbar q s w).2 := (Weight.mem_primes.1 hpP).2.2
  have hpQ : p ≤ P.Q0 := hpy.trans hyQ
  have hDpq : q * p ^ 2 ≤ (P.G + 1) / P.nG :=
    calc q * p ^ 2 ≤ P.Q0 * P.Q0 ^ 2 := Nat.mul_le_mul hq2 (Nat.pow_le_pow_left hpQ 2)
      _ = P.Q0 ^ 3 := by ring
      _ ≤ _ := hQ3
  -- `0 < a < q₀`, so `q₀ ∤ a`
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw'.1
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.E_le hP hL hBq hq2
  have hlam := hL.lam
  have hL1 : (1 : ℝ) < L13 P.N 6.9 := by
    unfold L13
    have := add_one_le_exp (6.9 * Lambda13 (P.N : ℝ))
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwq : (w.1 : ℝ) < q := by
    rw [le_div_iff₀ (by linarith)] at hEq
    have := mul_lt_mul_of_pos_left hL1 hEpos
    linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < w.1 := by linarith
    exact_mod_cast this
  have hwq' : w.1 < (q : ℤ) := by exact_mod_cast hwq
  have hqa : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq')
  -- primitivity
  have hab : ¬ (p : ℤ) ∣ w.1 ∨ ¬ (p : ℤ) ∣ w.2 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have h3 := Int.dvd_gcd h1 h2
    rw [hw'.2.1] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hcount := prune_count (A := P.block s.1) (B := P.block s.2) (D := (P.G + 1) / P.nG)
    (q := q) (p := p) hqp hpp (a := w.1) (b := w.2)
    (fun x hx y hy hxy => Params.block_diam hx hy hxy)
    (fun x hx y hy hxy => Params.block_diam hx hy hxy)
    (Params.block_card_ge hs1) (Params.block_card_ge hs2) hqa hab hDpq
  have hsum : ∑ g ∈ P.subBlock s, P.pruneInd q s w p g ≤
      ((((P.block s.1 ×ˢ P.block s.2).filter fun g : ℕ × ℕ => (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧
        (p : ℤ) ^ 2 ∣ (w.1 * g.2 - w.2 * g.1) / q).card : ℕ) : ℝ) := by
    unfold Params.subBlock
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun g _ => ?_
    unfold Params.pruneInd
    by_cases h : P.Yab q s w g ≠ 0 ∧ (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w
    · rw [if_pos h]
      have hY := h.1
      unfold Params.Yab at hY
      by_cases hc : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
      · have hcond : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧
            (p : ℤ) ^ 2 ∣ (w.1 * g.2 - w.2 * g.1) / q := ⟨hc.2, h.2⟩
        exact (if_pos hcond).symm.le
      · rw [if_neg hc] at hY
        exact absurd rfl hY
    · rw [if_neg h]
      split_ifs <;> norm_num
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * (P.block s.2).card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hI]
  exact hsum.trans hcount

theorem card_dyadicPrimes_le (y : ℕ) : (dyadicPrimes y).card ≤ y := by
  unfold dyadicPrimes dyadicInts
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Nat.card_Ioc]; omega

/-- One pair `(a, b)`: the sum over `p ∈ P(y)` of `21/q · (1/p if p ∣ a else 1/p²)` is at most
`21/q · (2 W + 4)/y`, where `W` bounds the number of primes of `P(y)` dividing `a`
(`p > y/2`, `|P(y)| ≤ y`). -/
theorem prune_sum_pair_bound {y : ℕ} {a : ℤ} {q : ℝ} (hq : 0 < q) (hy : 0 < y) {Wm : ℝ}
    (hW : (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) ≤ Wm) :
    ∑ p ∈ dyadicPrimes y, (21 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
      21 / q * (2 * Wm + 4) / (y : ℝ) := by
  classical
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hyne : (y : ℝ) ≠ 0 := hy0.ne'
  have h21 : (0 : ℝ) ≤ 21 / q := div_nonneg (by norm_num) hq.le
  have term : ∀ p ∈ dyadicPrimes y, 21 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2) ≤
      21 / q * ((if (p : ℤ) ∣ a then 2 / (y : ℝ) else 0) + 4 / (y : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpp, h1, h2⟩ := Weight.mem_primes.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h1' : (y : ℝ) < 2 * p := by exact_mod_cast h1
    refine mul_le_mul_of_nonneg_left ?_ h21
    have e1 : 1 / (p : ℝ) ≤ 2 / y := by
      rw [div_le_div_iff₀ hp0 hy0]; linarith
    have e2 : 1 / (p : ℝ) ^ 2 ≤ 4 / (y : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.2 h1') (add_pos hy0 (by linarith : (0 : ℝ) < 2 * p))]
    have e3 : (0 : ℝ) ≤ 4 / (y : ℝ) ^ 2 := by positivity
    have e4 : (0 : ℝ) ≤ 2 / (y : ℝ) := by positivity
    split_ifs <;> linarith
  calc ∑ p ∈ dyadicPrimes y, (21 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))
      ≤ ∑ p ∈ dyadicPrimes y, 21 / q * ((if (p : ℤ) ∣ a then 2 / (y : ℝ) else 0) + 4 / (y : ℝ) ^ 2) :=
        Finset.sum_le_sum term
    _ = 21 / q * (2 / (y : ℝ) * (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) +
          ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ 21 / q * (2 / (y : ℝ) * Wm + 4 / (y : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ h21
        have hP : ((dyadicPrimes y).card : ℝ) ≤ y := by exact_mod_cast card_dyadicPrimes_le y
        have h1 : 2 / (y : ℝ) * (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) ≤
            2 / (y : ℝ) * Wm := mul_le_mul_of_nonneg_left hW (by positivity)
        have h2 : ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2) ≤ 4 / y := by
          calc ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2)
              ≤ (y : ℝ) * (4 / (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hP (by positivity)
            _ = 4 / y := by field_simp <;> ring
        linarith
    _ = 21 / q * (2 * Wm + 4) / (y : ℝ) := by ring

/-- `|B_q| ≤ E_q²` (for `E_q ≥ 1`). -/
theorem Bq_card_le (P : Params) (q : ℕ) (hE : 1 ≤ P.Efun q) :
    (P.Bq q).card ≤ P.Efun q * P.Efun q := by
  unfold Params.Bq
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hE0 : (0 : ℚ) < P.Efun q := Nat.cast_pos.2 (by omega)
  apply Nat.mul_le_mul
  · have h1 : 0 < ⌈(3 : ℚ) * P.Efun q / 4⌉ := Int.ceil_pos.2 (by linarith)
    omega
  · have h1 : 0 < ⌈(P.Efun q : ℚ) / 8⌉ := Int.ceil_pos.2 (by linarith)
    have h2 : ⌊(P.Efun q : ℚ) / 4⌋ < (P.Efun q : ℤ) + 1 :=
      Int.floor_lt.2 (by push_cast; linarith)
    omega

open Classical in
/-- **L4.3 sub-step (pruning, sum over pairs and primes)** (PDF p. 34): since
`p > ȳ_{a,b}/2 ≥ B^{0.99}/2` (`TunedGood`), `ω(a) ≤ ln N` and `|B*| ≤ E²`, the double sum is
`≪ B^{−0.9}E²/q₀`. -/
theorem prune_step_sum (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
      (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
        (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, polylog_le_L13 231 1 (δ := 1) (by norm_num)]
    with N hL hK P hPN hP q s hs
  subst hPN
  rw [pow_one, one_mul] at hK
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  obtain ⟨-, -, hqD⟩ := Params.skew_numerics hP hL hq'
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, hE2, hE0⟩ := Params.E_log hP hL hBq hq2
  have hlam := hL.lam
  have hlogN := hL.logN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hLpos : 0 < log (P.N : ℝ) := by linarith
  -- a point `g` of the sub-block
  have hD : 0 < (P.G + 1) / P.nG := lt_of_lt_of_le hqp.pos hqD
  obtain ⟨g0, hg0m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (Params.block_card_ge hs1))
  obtain ⟨g1, hg1m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (Params.block_card_ge hs2))
  have hgs : (g0, g1) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  -- `B^{0.99} ≤ ȳ` for every `(a, b) ∈ B*`
  have hw_y : ∀ w ∈ P.Bstar q s, (P.B : ℝ) ^ (0.99 : ℝ) ≤ ((P.tbar q s w).2 : ℝ) := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have e := (hw'.2.2.2.2 (g0, g1) hgs).symm
    have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
    rw [e]
    obtain ⟨-, -, -, -, h5, -, -, -, -⟩ := hT
    exact h5
  -- `ln` bounds
  have hΛle : Lambda13 (P.N : ℝ) ≤ log (P.N : ℝ) := by
    rw [Lambda13_eq_div (x := (P.N : ℝ)) (by linarith)]
    apply div_le_self (by linarith)
    have := hL.U
    nlinarith
  have hqN : log (q : ℝ) ≤ log (P.N : ℝ) :=
    log_le_log hq0 (by exact_mod_cast hq2.trans Params.Q0_le_N)
  have hl2 : (0.69 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  have hEn : 1000 ≤ P.Efun q := by exact_mod_cast hE0
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hlogE : log (P.Efun q : ℝ) ≤ 3 * log (P.N : ℝ) := by linarith
  -- per pair
  have hperw : ∀ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
      (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
        21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    intro w hw
    have hyB := hw_y w hw
    obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts (Finset.mem_filter.1 hw).1
    have hBpos : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have hy0 : (0 : ℝ) < ((P.tbar q s w).2 : ℝ) := lt_of_lt_of_le hBpos hyB
    have hy : 0 < (P.tbar q s w).2 := by exact_mod_cast hy0
    have ha0 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
    have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
    have hmpos : (0 : ℝ) < m := by rw [hmr]; linarith
    have hm0 : m ≠ 0 := by intro h; rw [h] at hmpos; simp at hmpos
    have hsub : ((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1) ⊆
        m.primeFactors := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hpp := (Weight.mem_primes.1 hp1).1
      rw [hm] at hp2
      exact Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd_natCast.1 hp2, hm0⟩
    have hω := card_primeFactors_mul_log_two_le m
    have hlm : log (m : ℝ) ≤ 3 * log (P.N : ℝ) := by
      refine le_trans (log_le_log hmpos ?_) hlogE
      rw [hmr]; exact hb2
    have hcard : (((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1).card : ℝ)
        ≤ 5 * log (P.N : ℝ) := by
      have h1 : (((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1).card : ℝ) ≤
          m.primeFactors.card := by exact_mod_cast Finset.card_le_card hsub
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_right (lt_of_lt_of_le h h1) (by linarith : (0 : ℝ) < log 2)
      nlinarith [mul_pos hLpos (sub_pos.2 hl2)]
    have h1 := prune_sum_pair_bound (a := w.1) hq0 hy hcard
    refine h1.trans ?_
    calc 21 / (q : ℝ) * (2 * (5 * log (P.N : ℝ)) + 4) / ((P.tbar q s w).2 : ℝ)
        = 21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / ((P.tbar q s w).2 : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg (by norm_num) hq0.le) (by linarith)) hBpos hyB
  -- numerics: `21 (10 ln N + 4) ≤ B^{0.09}`
  have hkey : 21 * (10 * log (P.N : ℝ) + 4) ≤ (P.B : ℝ) ^ (0.09 : ℝ) := by
    rw [Real.rpow_def_of_pos hB0]
    have h1 : exp (Lambda13 (P.N : ℝ)) ≤ exp (log (P.B : ℝ) * 0.09) :=
      exp_le_exp.2 (by linarith)
    linarith
  have hBpos : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have hrp : (P.B : ℝ) ^ (-0.9 : ℝ) = (P.B : ℝ) ^ (0.09 : ℝ) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    rw [← Real.rpow_sub hB0]; norm_num
  have hcardB : ((P.Bstar q s).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 := by
    have h1 : (P.Bstar q s).card ≤ P.Efun q * P.Efun q :=
      (Finset.card_filter_le _ _).trans (Bq_card_le P q (by omega))
    have h2 : ((P.Bstar q s).card : ℝ) ≤ ((P.Efun q * P.Efun q : ℕ) : ℝ) := by exact_mod_cast h1
    calc ((P.Bstar q s).card : ℝ) ≤ ((P.Efun q * P.Efun q : ℕ) : ℝ) := h2
      _ = (P.Efun q : ℝ) ^ 2 := by push_cast; ring
  have hc0 : (0 : ℝ) ≤ 21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) hq0.le) (by linarith)) hBpos.le
  calc ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
        (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))
      ≤ ∑ _w ∈ P.Bstar q s, 21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) :=
        Finset.sum_le_sum hperw
    _ = (P.Bstar q s).card * (21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) := by
        simp
    _ ≤ (P.Efun q : ℝ) ^ 2 * (21 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardB hc0
    _ = (P.Efun q : ℝ) ^ 2 / q * (21 * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) := by
        ring
    _ ≤ (P.Efun q : ℝ) ^ 2 / q * ((P.B : ℝ) ^ (0.09 : ℝ) / (P.B : ℝ) ^ (0.99 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkey hBpos.le) (by positivity)
    _ = (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) := by rw [hrp]

/-- Numerics: `E²/q · B^{−0.9} ≤ 10^{−8} · (E²/100 · L_N(1/3,−0.17)/(2q))`. -/
theorem prune_numeric {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (hBq : P.B < q) :
    (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) ≤
      1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hBr : (P.B : ℝ) ^ (-0.9 : ℝ) ≤ L13 P.N (-0.17) / (2 * 10 ^ 10) := by
    rw [Real.rpow_def_of_pos hB0, le_div_iff₀ (by norm_num)]
    unfold L13
    generalize Lambda13 (P.N : ℝ) = Λ at hlam hlogB ⊢
    have h1 : exp (log (P.B : ℝ) * (-0.9)) ≤ exp (-16.2 * Λ + 18) :=
      exp_le_exp.2 (by linarith)
    have h2 : (2 * 10 ^ 10 : ℝ) ≤ exp (16.03 * Λ - 18) := by
      have hy : (80000 : ℝ) ≤ (16.03 * Λ - 18) / 2 := by linarith
      have hq2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (16.03 * Λ - 18) / 2 by linarith)
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 80000) hy
      have h3 : (150000 : ℝ) ≤ exp ((16.03 * Λ - 18) / 2) := by nlinarith [hy, hsq, hq2]
      calc (2 * 10 ^ 10 : ℝ) ≤ 150000 * 150000 := by norm_num
        _ ≤ exp ((16.03 * Λ - 18) / 2) * exp ((16.03 * Λ - 18) / 2) :=
          mul_le_mul h3 h3 (by norm_num) (exp_pos _).le
        _ = exp (16.03 * Λ - 18) := by rw [← exp_add]; congr 1; ring
    have e : exp (-0.17 * Λ) = exp (-16.2 * Λ + 18) * exp (16.03 * Λ - 18) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    calc exp (log (P.B : ℝ) * (-0.9)) * (2 * 10 ^ 10)
        ≤ exp (-16.2 * Λ + 18) * (2 * 10 ^ 10) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ ≤ exp (-16.2 * Λ + 18) * exp (16.03 * Λ - 18) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hE0 : 0 ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
  calc (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ)
      ≤ (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / (2 * 10 ^ 10)) :=
        mul_le_mul_of_nonneg_left hBr hE0
    _ = 1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
        -- UNCHECKED: `field_simp; ring` closes this identity
        field_simp
        ring

/-- `prune_numeric` for all admissible primes. -/
theorem prune_numeric_ev : EvParams fun P => ∀ q ∈ P.admPrimes,
    (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) ≤
      1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q hq
  subst hPN
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hq
  have hqtop : P.Q0 < 2 * q := by omega
  exact prune_numeric hP hL hqp (Params.top_range hP hL hqtop hq2).1

/-- **L4.3 step (first moment)** (PDF p. 33): along each progression of `g₁`,
Lemma 3.5(4)(a),(3) give `E_I[Y_{a,b}] = (1 + O(e^{−27(ln ln N)²}))ν_{a,b}/q₀`, with
`ν_{a,b} ≥ L_N(1/3,−0.17)`; summing over `B*_{q₀}` gives `μ_rat ≥ L_N(1/3,3.82)`. -/
theorem lemma_4_3_step_mu (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    L13 P.N 3.82 ≤ P.μrat q s := by
  have H := (mu_lower_E hC).and mu_numeric_ev
  refine H.mono fun P _ ⟨hlow, hnum⟩ => ?_
  intro q s hs
  exact (hnum q hs.2.1).trans (hlow q s hs)

/-! ### Second moment: off-diagonal pairs (depth 2) -/

/-- `D_{w,w'} = |a b' − a' b| / q₀` for two points of the same lattice `Λ_{q₀, r}`. -/
noncomputable def pairD (q : ℕ) (w w' : ℤ × ℤ) : ℝ := |((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)| / q

namespace Params

variable (P : Params)

/-- `D_min = (E_{q₀}²/q₀) e^{−35 (ln ln N)²}`. -/
noncomputable def Dmin (q : ℕ) : ℝ := (P.Efun q : ℝ) ^ 2 / q * exp (-35 * P.llN ^ 2)

/-- `L_G = ⌊(G+1)/M_G⌋`, the (minimal) length of a block `I^{(s)}` (PDF p. 32). -/
noncomputable def LG : ℕ := (P.G + 1) / P.nG

/-- `T_min = ⌈L_N(1/3, −0.19) L_G / E_{q₀}⌉` (PDF p. 33). -/
noncomputable def Tmin (q : ℕ) : ℕ := ⌈L13 P.N (-0.19) * (P.LG : ℝ) / P.Efun q⌉₊

open Classical in
/-- The vertical boundary strips `I_bdry`: `g₀` within `E_{q₀} T_min` of an endpoint of
`I^{(s₀)}` (the block `I^{(s)}` ends just before `blockStart (s+1)`). -/
noncomputable def Ibdry (q : ℕ) (s : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (P.subBlock s).filter fun g =>
    g.1 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
      P.blockStart (s.1 + 1) ≤ g.1 + P.Efun q * P.Tmin q

theorem Ibdry_subset (q : ℕ) (s : ℕ × ℕ) : P.Ibdry q s ⊆ P.subBlock s :=
  Finset.filter_subset _ _

end Params

namespace Params

variable (P : Params)

/-- `ν_{a,b} = ν(z̄_{a,b}; ȳ_{a,b}, ū_{a,b})`. -/
noncomputable def nuB (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : ℝ :=
  nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1

theorem nuB_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : 0 ≤ P.nuB q s w := nu_nonneg43 _ _ _

end Params

/-- The numerical facts about an admissible `q₀` used throughout the second-moment steps. -/
theorem localSetting_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    q.Prime ∧ q ≤ P.Q0 ∧ P.B < q ∧ (P.Efun q : ℝ) < q ∧ (1000 : ℝ) ≤ P.Efun q := by
  obtain ⟨-, hadm, -, -⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  exact ⟨hqp, hq2, hBq, Params.Efun_lt hP hL hBq hq2, hE0⟩

/-- Facts about `z̄_{a,b}` for `(a, b) ∈ B_q` in a local setting: it is tuned-good (rational case),
lies in `[B⁴⁰, N]` and in `[E G/(4q), 2 E G/q]`, and has numerator and denominator `≤ N²`. -/
theorem zbar_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    P.TunedGood (P.zbar q s w) P.J 0.16 ∧
    (P.B : ℝ) ^ 40 ≤ ((P.zbar q s w : ℚ) : ℝ) ∧ ((P.zbar q s w : ℚ) : ℝ) ≤ P.N ∧
    (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((P.zbar q s w : ℚ) : ℝ) ∧
    ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q ∧
    ((P.zbar q s w).num ≤ (P.N : ℤ) ^ 2 ∧ (P.zbar q s w).den ≤ P.N ^ 2) := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨hg0, hg0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hg1, hg1'⟩ := Params.blockStart_range hP hL hq' hs2
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hT : P.TunedGood (P.zbar q s w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw hg0 hg0' hg1 hg1'
  obtain ⟨hlow, hup, -⟩ := Params.lnh_zrat hP hL hq' hw
    (g := (P.blockStart s.1, P.blockStart s.2)) hg0 hg0' hg1 hg1'
  have hnd := Params.zrat_numden hP hL hq' hw
    (g := (P.blockStart s.1, P.blockStart s.2)) hg0 hg0' hg1 hg1'
  have hlow' : (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((P.zbar q s w : ℚ) : ℝ) := hlow
  have hup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q := hup
  have hnd' : (P.zbar q s w).num ≤ (P.N : ℤ) ^ 2 ∧ (P.zbar q s w).den ≤ P.N ^ 2 := hnd
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have h2G : (2 * (P.G : ℝ) + 1) ≤ P.N := by
    have h := Params.two_G_le hP hL
    have hl := hL.logN
    have : log (2 * (P.G : ℝ) + 1) ≤ log (P.N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hL.N_pos).1 this
  have hXN : ((P.zbar q s w : ℚ) : ℝ) ≤ P.N := by
    refine hup'.trans ?_
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hEq.le (show (0 : ℝ) ≤ 2 * P.G by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * (P.G : ℝ) ≤ P.N by linarith) hq0.le
    linarith only [h1, h2]
  have hXpos : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) hlow'
  obtain ⟨hBl1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hU := hL.U
  have hT2 := hT
  obtain ⟨hu, -, -, -, hyB, -, -, hz, -⟩ := hT2
  have hlogB : (100000 : ℝ) ≤ log (P.B : ℝ) := by linarith
  have hys : 0.99 * log (P.B : ℝ) ≤ log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hyB
    rwa [Real.log_rpow hB0] at this
  have hκ := Params.κ0_bounds.2
  have hu11 : (11 : ℝ) ≤ ((P.tuned (P.zbar q s w) P.J).1 : ℝ) := by
    have := le_trans (le_max_right _ _) hu
    linarith
  have ht : 0.98 * log (P.B : ℝ) ≤
      log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have ht0 : (0 : ℝ) ≤ log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hu11 ht0
  have hz' := (abs_le.1 hz).2
  have hlogX : 40 * log (P.B : ℝ) ≤ log ((P.zbar q s w : ℚ) : ℝ) := by
    linarith
  have hBX : (P.B : ℝ) ^ 40 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    refine (Real.log_le_log_iff (pow_pos hB0 _) hXpos).1 ?_
    rw [Real.log_pow]
    push_cast
    exact hlogX
  exact ⟨hT, hBX, hXN, hlow', hup', hnd'⟩

/-- If `q ∣ a b' − b a'` and `q ∤ b` then `(a', b')` lies on the lattice `Λ_{q, a b⁻¹ mod q}`. -/
theorem inLam_of_cross {q : ℕ} (hq : q.Prime) {w w' : ℤ × ℤ} (hw2 : ¬ (q : ℤ) ∣ w.2)
    (h : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) :
    Params.InLam q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val w' := by
  have := Fact.mk hq
  show (q : ℤ) ∣ w'.1 - ((((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val : ℕ) : ℤ) * w'.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h ⊢
  have hw2' : (w.2 : ZMod q) ≠ 0 := by
    intro h0; exact hw2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hinv := mul_inv_cancel₀ hw2'
  linear_combination (-((w.2 : ZMod q)⁻¹)) * h - (w'.1 : ZMod q) * hinv

/-- The coordinates of a point of `B_q` are positive and less than `q`. -/
theorem Bq_coord_lt {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    0 < w.1 ∧ w.1 < (q : ℤ) ∧ 0 < w.2 ∧ w.2 < (q : ℤ) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < w.1 := by linarith
    exact_mod_cast this
  · have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  · have : (0 : ℝ) < w.2 := by linarith
    exact_mod_cast this
  · have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this

open Classical in
/-- For `w ∈ B*`, at most `E²/(31q)` points of `B*` lie on the lattice through `w`
(`q ∣ a b' − b a'`): they lie in `Λ_{q,r} ∩ B_q` with `r = a b⁻¹` non-skewed (L3.6(2)). -/
theorem partner_card_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs hw'.1
  have hqb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  have hns : P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := hw'.2.2.2.1
  have hsub : ((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) ⊆
      P.latBox q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw''
    obtain ⟨hwB, hdvd⟩ := Finset.mem_filter.1 hw''
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hwB).1, inLam_of_cross hqp hqb hdvd⟩
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    (latBox_two_sided hP hL hqp hBq hq2 hns).2

/-- `∑_{(a,b) ∈ B*} ∑_{g ∈ I} Y_{a,b}(g) = |I| μ_rat`. -/
theorem sum_Yab_eq (P : Params) (q : ℕ) (s : ℕ × ℕ) (hc : 0 < (P.subBlock s).card) :
    ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g =
      (P.subBlock s).card * P.μrat q s := by
  have hcne : ((P.subBlock s).card : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h : ∑ g ∈ P.subBlock s, P.Wrat q s g = (P.subBlock s).card * P.μrat q s := by
    unfold Params.μrat; field_simp
  rw [← h]; unfold Params.Wrat; exact Finset.sum_comm

/-- Summing a bound `F(w,w') ≤ H(w) ρ(w')` over `w' ∈ S` with `c(w,w')`, then over `w ∈ S`. -/
theorem sum_filter_le {ι : Type*} (S : Finset ι) (c : ι → ι → Prop)
    (dec : ∀ w w', Decidable (c w w')) (F : ι → ι → ℝ) (H ρ : ι → ℝ) (K : ℝ)
    (hH : ∀ w ∈ S, 0 ≤ H w)
    (hF : ∀ w ∈ S, ∀ w' ∈ S, c w w' → F w w' ≤ H w * ρ w')
    (hK : ∀ w ∈ S, ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, ρ w' ≤ K) :
    ∑ w ∈ S, ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, F w w' ≤ K * ∑ w ∈ S, H w := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  calc ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, F w w'
      ≤ ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, H w * ρ w' :=
        Finset.sum_le_sum fun w' hw' => by
          have := (@Finset.mem_filter ι (c w) (dec w) S w').1 hw'
          exact hF w hw w' this.1 this.2
    _ = H w * ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, ρ w' := (Finset.mul_sum _ _ _).symm
    _ ≤ H w * K := mul_le_mul_of_nonneg_left (hK w hw) (hH w hw)
    _ = K * H w := mul_comm _ _


open Classical in
/-- `w ∈ B*`: at most `1 + 32 D_m/9` points `w'` of `B*` lie on the lattice through `w` with
`D_{w,w'} < D_m` (a wedge `|a b' − b a'| < q D_m` of `Λ_{q,r} ∩ B_q`, `wedge_count`). -/
theorem small_partner_card {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) {Dm : ℝ} (hDm : 0 ≤ Dm) :
    (((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < Dm).card : ℝ) ≤ 1 + 32 * Dm / 9 := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs hw'.1
  have hqb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  have hmem : ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      w' ∈ P.latBoxPrim q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw'' hdvd
    have h := Finset.mem_filter.1 hw''
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h.1, inLam_of_cross hqp hqb hdvd⟩, h.2.1⟩
  have hself : (q : ℤ) ∣ w.1 * w.2 - w.2 * w.1 := by
    have : w.1 * w.2 - w.2 * w.1 = 0 := by ring
    rw [this]; exact dvd_zero _
  have hwmem := hmem w hw hself
  have hsub : ((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < Dm) ⊆ P.latBoxPrim q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw''
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hw''
    exact hmem w' h1 h2
  have hsm : ∀ w' ∈ ((P.Bstar q s).filter fun w' : ℤ × ℤ =>
      (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < Dm),
      |(w.2 : ℝ) * w'.1 - w'.2 * w.1| < q * Dm := by
    intro w' hw''
    obtain ⟨-, -, hD⟩ := Finset.mem_filter.1 hw''
    unfold pairD at hD
    rw [div_lt_iff₀ hq0] at hD
    have e : (w.2 : ℝ) * w'.1 - w'.2 * w.1 = -(((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e, abs_neg]
    linarith
  have hc := Params.wedge_count hqp.pos _ hsub hwmem (q * Dm) (mul_nonneg hq0.le hDm) hsm
  have e : 32 * ((q : ℝ) * Dm) / (9 * q) = 32 * Dm / 9 := by field_simp
  rw [e] at hc
  exact hc

/-! ### Depth-3 leaves for the second moment -/

/-! ### Shift averaging along a direction (for the pair bounds) -/

/-- **Shift averaging.** If `ρ` is invariant under the translations `h ↦ h − t v` (`t < T`) and
`S + {0, …, T−1}·v ⊆ E`, then `∑_{g ∈ S} ρ f ≤ T⁻¹ ∑_{h ∈ E} ρ(h) ∑_{t<T} f(h − t v)`: each of the
`T` shifts of `S` is a subset of `E`, and `ρ` is unchanged along the shifts. -/
theorem shift_avg (S E : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (T : ℕ) (hT : 0 < T)
    (ρ f : ℤ × ℤ → ℝ) (hρ : ∀ h, ∀ t : ℕ, t < T → ρ (h - t • v) = ρ h)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hf0 : ∀ h, 0 ≤ f h)
    (hSE : ∀ g ∈ S, ∀ t : ℕ, t < T → g + t • v ∈ E) :
    ∑ g ∈ S, ρ g * f g ≤ (1 / (T : ℝ)) * ∑ h ∈ E, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) := by
  classical
  have key : ∀ t : ℕ, t < T →
      ∑ g ∈ S, ρ g * f g ≤ ∑ h ∈ E, ρ h * f (h - t • v) := by
    intro t ht
    have hinj : Function.Injective (fun g : ℤ × ℤ => g + t • v) := fun x y h => by
      simpa using h
    have h1 : ∑ g ∈ S, ρ g * f g = ∑ h ∈ S.image (fun g => g + t • v), ρ h * f (h - t • v) := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun g _ => ?_
      have e : g + t • v - t • v = g := by simp
      rw [e, ← hρ (g + t • v) t ht, e]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => mul_nonneg (hρ0 h) (hf0 _))
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    exact hSE g hg t ht
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : (T : ℝ) * ∑ g ∈ S, ρ g * f g ≤
      ∑ t ∈ Finset.range T, ∑ h ∈ E, ρ h * f (h - t • v) := by
    calc (T : ℝ) * ∑ g ∈ S, ρ g * f g = ∑ _t ∈ Finset.range T, ∑ g ∈ S, ρ g * f g := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t ht => key t (Finset.mem_range.1 ht)
  have hswap : ∑ t ∈ Finset.range T, ∑ h ∈ E, ρ h * f (h - t • v) =
      ∑ h ∈ E, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  rw [hswap] at hsum
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hTpos]
  linarith

/-- **Lemma 3.5(4)(a) + continuity along an arithmetic progression with an arbitrary modulus `m`**
(the common core of `fibre_window_sharp` and of the interior-fibre bounds `far_pair`): if
`z₀ ± m R` is a window with `z₀ − mR` in the admissible range and `ẑ` is within `e^{−29(ln ln N)²}`
of `z₀`, then `∑_{|t| ≤ R} w̃(z₀ + m t) = (1 ± 4e^{−27(ln ln N)²})(2R+1) ν(ẑ)`. -/
theorem ap_window_sharp (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y u z0 R m : ℕ, ∀ zb : ℝ, P.Admissible y u → (0 : ℝ) < z0 →
      |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 →
      (omega m : ℝ) ≤ 2 * Real.log P.N → (Nat.gcd z0 m : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) →
      m ≤ QAP y u → (∀ f ∈ Fbad P.N y u, ¬ f ∣ m) →
      ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |zb - z0| ≤ exp (-29 * P.llN ^ 2) * z0 →
      |∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + m * t) : ℝ) -
          (2 * (R : ℝ) + 1) * nu zb y u| ≤
        4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu zb y u) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4a hC
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN y u z0 R m zb hAdm hz0pos hlog' hω hgcd hQAP hF hHlow
    hHup hdist => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hL := h3 P hP hN3
  have h4a := h1 P hP hN1
  have hcont := h2 P hP hN2
  have hAP : AP4Hyp P y u z0 m := ⟨hAdm, hω, hgcd, le_trans hlog' (by norm_num)⟩
  have key : ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |avgW y u z0 m R - nu (z0 : ℝ) y u| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) y u :=
    h4a y u z0 R m hAP hQAP hF
  have hkey := key hHlow hHup
  have hcn := hcont y u hAdm (z0 : ℝ) hz0pos (le_trans hlog' (by norm_num)) zb hdist
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have e27 : exp (-27 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have he28le : exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have he27nn : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  have hν0 : 0 ≤ nu (z0 : ℝ) y u := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu zb y u := nu_nonneg43 _ _ _
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkey
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) y u ≤ 2 * nu zb y u := by linarith
  have g1 := mul_le_mul_of_nonneg_left hν0le he27nn
  have g2 := mul_le_mul_of_nonneg_right he28le hν0
  have hfin : |avgW y u z0 m R - nu zb y u| ≤ 4 * exp (-27 * P.llN ^ 2) * nu zb y u := by
    rw [abs_le]
    constructor <;> linarith only [hk1, hk2, hc1, hc2, g1, g2]
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + m * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW y u z0 m R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1 : (0 : ℝ) < 2 * R + 1 := by positivity
  rw [hS]
  have e : (2 * (R : ℝ) + 1) * avgW y u z0 m R - (2 * (R : ℝ) + 1) * nu zb y u =
      (2 * (R : ℝ) + 1) * (avgW y u z0 m R - nu zb y u) := by ring
  rw [e, abs_mul, abs_of_pos hR1]
  calc (2 * (R : ℝ) + 1) * |avgW y u z0 m R - nu zb y u|
      ≤ (2 * (R : ℝ) + 1) * (4 * exp (-27 * P.llN ^ 2) * nu zb y u) :=
        mul_le_mul_of_nonneg_left hfin hR1.le
    _ = 4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu zb y u) := by ring

/-- **Two-sided shift averaging.** `S ⊆ Slow ∪ Shigh`; points of `Slow` are shifted forward along
`v`, points of `Shigh` backward; `ρ` is invariant under both. If along every shifted line the
`f`-sums are `≤ C T ν̄` then `∑_S ρ f ≤ C ν̄ (∑_{Elow} ρ + ∑_{Ehigh} ρ)`. -/
theorem pair_shift (S Slow Shigh Elow Ehigh : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (T : ℕ) (hT : 0 < T)
    (ρ f : ℤ × ℤ → ℝ) (hρm : ∀ h, ∀ t : ℕ, t < T → ρ (h - t • v) = ρ h)
    (hρp : ∀ h, ∀ t : ℕ, t < T → ρ (h + t • v) = ρ h)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hf0 : ∀ h, 0 ≤ f h)
    (hS : S ⊆ Slow ∪ Shigh)
    (hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow)
    (hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh)
    (C ν : ℝ) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hAPlow : ∀ h ∈ Elow, ρ h ≠ 0 → ∑ t ∈ Finset.range T, f (h - t • v) ≤ C * T * ν)
    (hAPhigh : ∀ h ∈ Ehigh, ρ h ≠ 0 → ∑ t ∈ Finset.range T, f (h + t • v) ≤ C * T * ν) :
    ∑ g ∈ S, ρ g * f g ≤ C * ν * (∑ h ∈ Elow, ρ h + ∑ h ∈ Ehigh, ρ h) := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : ∑ g ∈ S, ρ g * f g ≤ ∑ g ∈ Slow ∪ Shigh, ρ g * f g :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun g _ _ => mul_nonneg (hρ0 g) (hf0 g))
  have h2 : ∑ g ∈ Slow ∪ Shigh, ρ g * f g ≤ ∑ g ∈ Slow, ρ g * f g + ∑ g ∈ Shigh, ρ g * f g :=
    by
    have h := Finset.sum_union_inter (s₁ := Slow) (s₂ := Shigh) (f := fun g => ρ g * f g)
    have h0 : 0 ≤ ∑ g ∈ Slow ∩ Shigh, ρ g * f g :=
      Finset.sum_nonneg fun g _ => mul_nonneg (hρ0 g) (hf0 g)
    linarith
  have hsl := shift_avg Slow Elow v T hT ρ f hρm hρ0 hf0 hlow
  have hsh := shift_avg Shigh Ehigh (-v) T hT ρ f
    (fun h t ht => by simpa [sub_neg_eq_add] using hρp h t ht) hρ0 hf0
    (fun g hg t ht => by simpa [sub_eq_add_neg] using hhigh g hg t ht)
  have e1 : (1 / (T : ℝ)) * ∑ h ∈ Elow, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) ≤
      C * ν * ∑ h ∈ Elow, ρ h := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    by_cases hz : ρ h = 0
    · rw [hz]; simp
    have := mul_le_mul_of_nonneg_left (hAPlow h hh hz) (hρ0 h)
    have e : (1 / (T : ℝ)) * (ρ h * ∑ t ∈ Finset.range T, f (h - t • v)) =
        (ρ h * ∑ t ∈ Finset.range T, f (h - t • v)) / T := by ring
    rw [e, div_le_iff₀ hTpos]
    nlinarith
  have e2 : (1 / (T : ℝ)) * ∑ h ∈ Ehigh, ρ h * ∑ t ∈ Finset.range T, f (h - t • (-v)) ≤
      C * ν * ∑ h ∈ Ehigh, ρ h := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' : ∑ t ∈ Finset.range T, f (h - t • (-v)) = ∑ t ∈ Finset.range T, f (h + t • v) :=
      Finset.sum_congr rfl fun t _ => by simp [sub_neg_eq_add]
    rw [hh']
    by_cases hz : ρ h = 0
    · rw [hz]; simp
    have := mul_le_mul_of_nonneg_left (hAPhigh h hh hz) (hρ0 h)
    have e : (1 / (T : ℝ)) * (ρ h * ∑ t ∈ Finset.range T, f (h + t • v)) =
        (ρ h * ∑ t ∈ Finset.range T, f (h + t • v)) / T := by ring
    rw [e, div_le_iff₀ hTpos]
    nlinarith
  linarith

namespace Params

variable (P : Params)

open Classical in
/-- `ρ_{a,b}(g) = w̃(z_{a,b}(g)) · 1[q₀ ∣ a g₁ − b g₀]`: `Y_{a,b}` without the indicator `q₀ ∤ g₀g₁`
(it is invariant under translations of `g` by `(a', b')` with `q₀ ∣ a b' − a' b`). -/
noncomputable def Rho (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : ℝ :=
  if (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then
    (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) else 0

theorem Rho_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : 0 ≤ P.Rho q s w g := by
  unfold Rho
  split_ifs
  · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  · exact le_rfl

theorem Yab_le_Rho (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : P.Yab q s w g ≤ P.Rho q s w g := by
  unfold Yab Rho
  by_cases h : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
  · rw [if_pos h, if_pos h.2]
  · rw [if_neg h]
    exact P.Rho_nonneg q s w g |> fun h0 => by unfold Rho at h0; exact h0

end Params

/-- The tuned pair of a point of `B*` is in the range of `wt_le_one`. -/
theorem tbar_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    2 ^ 100 ≤ (P.tbar q s w).2 ∧ 10 ≤ (P.tbar q s w).1 := by
  obtain ⟨g', hgs, hg0, hg0', hg1, hg1'⟩ := Params.exists_mem_subBlock hP hL hs
  obtain ⟨-, hadm, -, -⟩ := hs
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hw' := Finset.mem_filter.1 hw
  have e := (hw'.2.2.2.2 g' hgs).symm
  have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  have hb := hT.bounds hP hL
  rw [e]; exact hb

theorem Params.Rho_le_one {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g : ℕ × ℕ) :
    P.Rho q s w g ≤ 1 := by
  obtain ⟨hy, hu⟩ := tbar_bounds hP hL hs hw
  unfold Params.Rho
  split_ifs
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one
  · exact zero_le_one

/-- For `q ∤ g₀` and `q ∤ b`, `ρ = Y`. -/
theorem Params.Rho_eq_Yab {P : Params} {q : ℕ} (hqp : q.Prime) (s : ℕ × ℕ) {w : ℤ × ℤ}
    (hb : ¬ (q : ℤ) ∣ w.2) (g : ℕ × ℕ) (hg0 : ¬ q ∣ g.1) : P.Rho q s w g = P.Yab q s w g := by
  unfold Params.Rho Params.Yab
  by_cases h : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
  · have hc : ¬ q ∣ g.1 * g.2 := by
      intro hd
      rcases (Nat.Prime.dvd_mul hqp).1 hd with h1 | h1
      · exact hg0 h1
      · have h2 : (q : ℤ) ∣ w.2 * g.1 := by
          have h3 : (q : ℤ) ∣ w.1 * g.2 := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 h1) _
          have := dvd_sub h3 h
          have e : w.1 * (g.2 : ℤ) - (w.1 * g.2 - w.2 * g.1) = w.2 * g.1 := by ring
          rwa [e] at this
        have hqz := Nat.prime_iff_prime_int.1 hqp
        rcases hqz.dvd_or_dvd h2 with h4 | h4
        · exact hb h4
        · exact hg0 (Int.natCast_dvd_natCast.1 h4)
    rw [if_pos h, if_pos ⟨hc, h⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

open Classical in
/-- Generic trivial column bound: a `[0,1]`-valued function supported on the valid
`g₁` (`q₀ ∣ a g₁ − b g₀`) sums to at most `2|I^{(s₁)}|/q₀` over `I^{(s₁)}`. -/
theorem col_trivial_gen {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1) (hF0 : ∀ g1, 0 ≤ F g1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0) :
    ∑ g1 ∈ P.block s.2, F g1 ≤ 2 * ((P.block s.2).card : ℝ) / q := by
  classical
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hQ3 := Params.Q0_cube_le hP hL
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  have hKq : (q : ℝ) ≤ ((P.block s.2).card : ℝ) := by
    have : q ≤ (P.block s.2).card := by
      have h1 : q ≤ q * q * q := by
        have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        calc q = q * 1 := by ring
          _ ≤ q * (q * q) := Nat.mul_le_mul_left q this
          _ = q * q * q := by ring
      exact h1.trans (hq3.trans hcardD)
    exact_mod_cast this
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ (P.block s.2).filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
      fun x hx y hy hxy => Params.block_diam hx hy hxy
    have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have h1 : ∑ g1 ∈ V, F g1 ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V F 1 (fun g1 _ => hF1 g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ (((P.G + 1) / P.nG / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : (((P.G + 1) / P.nG / q : ℕ) : ℝ) ≤ (((P.G + 1) / P.nG : ℕ) : ℝ) / q :=
      Nat.cast_div_le
    have h4 : (((P.G + 1) / P.nG : ℕ) : ℝ) ≤ ((P.block s.2).card : ℝ) := by exact_mod_cast hcardD
    have h6 : (1 : ℝ) ≤ ((P.block s.2).card : ℝ) / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h7 : (((P.G + 1) / P.nG : ℕ) : ℝ) / q ≤ ((P.block s.2).card : ℝ) / q :=
      div_le_div_of_nonneg_right h4 hq0.le
    rw [hsumV]
    have e : 2 * ((P.block s.2).card : ℝ) / q = 2 * (((P.block s.2).card : ℝ) / q) := by ring
    rw [e]
    linarith

open Classical in
/-- **L4.3 depth-3 leaf (`ν` comparability on `B*`)** (PDF p. 33, Lemma 3.5(3)): for
`(a, b), (a', b') ∈ B*`, `ν_{a',b'} ≤ (ln N)^5 ν_{a,b}`: `lemma_3_5_3_comparability'` with
`k = J`, `X = z̄_{a,b}`, `X' = z̄_{a',b'}` (`zbar_facts`), and `|ln z̄' − ln z̄| ≤ ln 8 ≤ Υ`, since
`E G/(4q) ≤ z̄ ≤ 2 E G/q`. -/
theorem nu_comp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s,
      P.nuB q s w' ≤ (log (P.N : ℝ)) ^ 5 * P.nuB q s w := by
  have H := (lemma_3_5_3_comparability' hC.pnt).and Params.evLargeN
  refine H.mono fun P hP ⟨hcomp, hL⟩ => ?_
  intro q s hs w hw w' hw'
  obtain ⟨hT, hBX, hXN, hlow, hup, hnd⟩ := zbar_facts hP hL hs (Finset.mem_filter.1 hw).1
  obtain ⟨hT', hBX', hXN', hlow', hup', hnd'⟩ := zbar_facts hP hL hs (Finset.mem_filter.1 hw').1
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hXpos : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
    div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)
  have hXp : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow
  have hXp' : (0 : ℝ) < ((P.zbar q s w' : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow'
  have e8 : 2 * (P.Efun q : ℝ) * P.G / q = 8 * ((P.Efun q : ℝ) * P.G / (4 * q)) := by
    ring
  have h8 : ((P.zbar q s w' : ℚ) : ℝ) ≤ 8 * ((P.zbar q s w : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup'; linarith
  have h8' : ((P.zbar q s w : ℚ) : ℝ) ≤ 8 * ((P.zbar q s w' : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow' (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup; linarith
  have hl8 : log (8 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
  have hU := hL.U
  have hlog : |log ((P.zbar q s w' : ℚ) : ℝ) - log ((P.zbar q s w : ℚ) : ℝ)| ≤ Ups (P.N : ℝ) := by
    have a1 := Real.log_le_log hXp' h8
    have a2 := Real.log_le_log hXp h8'
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp.ne'] at a1
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp'.ne'] at a2
    rw [abs_le]; constructor <;> linarith
  have hJ := Params.four_le_J hP hL
  exact hcomp P.J (P.zbar q s w) (P.zbar q s w') 0.16 0.16 (by omega) le_rfl (by norm_num)
    (by norm_num) hT hT' hBX hXN hBX' hXN' hlog hnd hnd'


/-- Re-indexing of an arithmetic progression of length `2R+1` as a symmetric window:
`∑_{t<2R+1} F(z − tδ) = ∑_{|t'| ≤ R} F(z_c + t'·|δ|)` with `z_c = z − Rδ`. -/
theorem sum_range_AP (F : ℤ → ℝ) (z δ : ℤ) (R : ℕ) :
    ∑ t ∈ Finset.range (2 * R + 1), F (z - t * δ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, F ((z - R * δ) + (δ.natAbs : ℤ) * t) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have habs : (δ.natAbs : ℤ) = δ := Int.natAbs_of_nonneg hδ
    rw [habs]
    refine Finset.sum_bij (fun t _ => (R : ℤ) - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; (try simp only at h); omega
    · intro t' ht'
      simp only [Finset.mem_Icc] at ht'
      refine ⟨(R - t').toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · (try simp only); omega
    · intro t _; congr 1; ring
  · have habs : (δ.natAbs : ℤ) = -δ := Int.ofNat_natAbs_of_nonpos hδ.le
    rw [habs]
    refine Finset.sum_bij (fun t _ => (t : ℤ) - R) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; (try simp only at h); omega
    · intro t' ht'
      simp only [Finset.mem_Icc] at ht'
      refine ⟨(t' + R).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · (try simp only); omega
    · intro t _; congr 1; ring

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Interior fibre, one line** (the per-point input of `far_pair`): for `(a,b), (a',b') ∈ B*` on
one lattice with `D = |ab' − a'b|/q₀ ≥ D_min`, and a valid `g ∈ I`, the `w̃`-sum of `z_{a,b}` along
`T = 2⌊T_min/2⌋+1` points `g − t σ (a', b')` is `≤ (1 + 4e^{−27(ln ln N)²}) T ν_{a,b}`
(`ap_window_sharp` with modulus `D`; here `H = 2D⌊T_min/2⌋ ∈ [X₀ L_N(1/3,−1/5), X₀ e^{−29(ln ln N)²}]`
since `D_min T_min ≫ X₀ L_N(1/3,−0.2)` and `D T_min ≪ X₀ e^{−29(ln ln N)²}`). -/
theorem pair_AP (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      P.Dmin q ≤ pairD q w w' → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuB q s w := by
  classical
  obtain ⟨N₁, h1⟩ := ap_window_sharp hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₃, fun P hP hN q s hs w hw w' hw' hcr hDm σ hσ g hg hv => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) hN)
  have hap := h1 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  obtain ⟨hT, hBX, hXN, hzlow, hzup, hnd⟩ := zbar_facts hP hL hs hwB
  -- constants
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hBl1, hBl2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hE1', hE2', -⟩ := Params.E_log hP hL hBq hq2
  have hqtop : P.Q0 < 2 * q := by
    obtain ⟨-, hadm, -, -⟩ := hs
    simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
    omega
  obtain ⟨-, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  -- the cross determinant
  obtain ⟨δ, hδ⟩ := hcr
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hpD : pairD q w w' = |(δ : ℝ)| := by
    unfold pairD
    rw [hδ]; push_cast
    rw [abs_mul, abs_of_pos hq0]
    field_simp
  have hDne : δ ≠ 0 := by
    intro h0
    have : (0 : ℝ) < P.Dmin q := by
      unfold Params.Dmin
      have : 0 < (P.Efun q : ℝ) ^ 2 / q := by positivity
      exact mul_pos this (exp_pos _)
    rw [hpD, h0] at hDm
    simp at hDm
    linarith
  set D : ℕ := δ.natAbs with hDdef
  have hDr : (D : ℝ) = |(δ : ℝ)| := by
    rw [hDdef, Nat.cast_natAbs, Int.cast_abs]
  have hDpos : 0 < D := Int.natAbs_pos.2 hDne
  have hDposr : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hDlow : P.Dmin q ≤ D := by rw [hDr, ← hpD]; exact hDm
  -- `D ≤ E²/(4q)`
  have hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
    have e1 : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = q * δ := by rw [hδ]; push_cast; ring
    push_cast at e1
    have p1 : (w.1 : ℝ) * w'.2 ≤ (P.Efun q : ℝ) * (P.Efun q / 4) :=
      mul_le_mul ha2 hb2' (by linarith) (by linarith)
    have p2 : (w.2 : ℝ) * w'.1 ≤ (P.Efun q / 4 : ℝ) * (P.Efun q) :=
      mul_le_mul hb2 ha2' (by linarith) (by linarith)
    have p3 : 0 ≤ (w.1 : ℝ) * w'.2 := mul_nonneg (by linarith) (by linarith)
    have p4 : 0 ≤ (w.2 : ℝ) * w'.1 := mul_nonneg (by linarith) (by linarith)
    have : |(q : ℝ) * δ| ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
      rw [← e1, abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hq0] at this
    rw [hDr]; linarith
  -- sizes of the block and of `q`
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  set d := (P.G + 1) / P.nG with hd
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 1 ≤ P.G := by
      have h1 : 2 ≤ q * q * q :=
        le_trans hqp.two_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hqp.pos hqp.pos))
      have h2 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      omega
    exact_mod_cast this
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have hdup : (d : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : (d : ℝ) * exp (30 * P.llN ^ 2) ≤ P.G + 1 :=
      le_trans (mul_le_mul_of_nonneg_left hnGa (Nat.cast_nonneg _)) hdr
    have e : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by rw [← exp_add]; norm_num
    have h2 : (d : ℝ) ≤ (P.G + 1) * exp (-30 * P.llN ^ 2) := by
      have e2 : exp (-30 * P.llN ^ 2) * ((d : ℝ) * exp (30 * P.llN ^ 2)) = d := by
        rw [mul_left_comm, e, mul_one]
      have := mul_le_mul_of_nonneg_left h1 (exp_pos (-30 * P.llN ^ 2)).le
      rw [e2] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (show (P.G : ℝ) + 1 ≤ 2 * P.G by linarith)
      (exp_pos (-30 * P.llN ^ 2)).le]
  -- numerics with large exponents
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have hexp1 : ∀ x : ℝ, 1000 ≤ x → 1000 ≤ exp x := fun x hx => by
    linarith [add_one_le_exp x]
  have he30 : exp (-30 * P.llN ^ 2) ≤ e29 / 512 := by
    have h : exp (-30 * P.llN ^ 2) * 512 ≤ e29 := by
      have h2 : (512 : ℝ) ≤ exp (P.llN ^ 2) := by
        have := add_one_le_exp (P.llN ^ 2); linarith
      have e : exp (-30 * P.llN ^ 2) * exp (P.llN ^ 2) = e29 := by
        rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-30 * P.llN ^ 2)).le
      linarith
    linarith
  have hL190 : L13 P.N (-0.19) ≤ e29 / 64 := by
    unfold L13
    have h : exp (-0.19 * Lambda13 (P.N : ℝ)) * 64 ≤ e29 := by
      have h2 : (64 : ℝ) ≤ exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) := by
        have := add_one_le_exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ))
        nlinarith [sq_nonneg P.llN]
      have e : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) =
          e29 := by rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
      linarith
    linarith
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have hL2 : 12 * (P.nG : ℝ) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) := by
    unfold L13
    have h1 : exp 11 * exp (30 * P.llN ^ 2 + 1) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤
        exp (-35 * P.llN ^ 2) * exp (-0.19 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith [sq_nonneg P.llN])
    have h2 : (12 : ℝ) ≤ exp 11 := by have := add_one_le_exp (11 : ℝ); linarith
    have h3 := mul_le_mul h2 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    linarith
  -- `X = E G / q`
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hzlow' : X / 4 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    have : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
    linarith
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * d := by
    have h1 : (P.G : ℝ) + 1 < P.nG * (d + 1) := by
      have : P.G + 1 < P.nG * (d + 1) := Nat.lt_mul_div_succ _ P.nG_pos
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ d := by
      have : 1 ≤ d := by
        have h1' : 1 ≤ q * q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
    nlinarith
  set Xd : ℝ := (P.Efun q : ℝ) * d / q with hXd
  have hXXd : X ≤ 2 * P.nG * Xd := by
    have : X = (P.Efun q : ℝ) * P.G / q := rfl
    rw [this, hXd]
    have h := mul_le_mul_of_nonneg_left hGnd hEpos.le
    rw [div_le_iff₀ hq0]
    have e : 2 * (P.nG : ℝ) * ((P.Efun q : ℝ) * d / q) * q = 2 * P.nG * ((P.Efun q : ℝ) * d) := by
      field_simp
    rw [e]; linarith only [h]
  have hzup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * X := by
    have : 2 * (P.Efun q : ℝ) * P.G / q = 2 * X := by rw [hX]; ring
    linarith
  -- `E ≤ e29 G / 1000`
  have hEG : 1000 * (P.Efun q : ℝ) ≤ e29 * P.G := by
    have h1 : exp 2001 ≤ exp (-29 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by linarith only [hlam2, ht105, sq_nonneg P.llN])
    have h2 : (2001 : ℝ) ≤ exp 2001 := by
      have := add_one_le_exp (2001 : ℝ); linarith
    rw [exp_add, ← he29] at h1
    have h3 : 2001 ≤ e29 * ((q : ℝ) * q) :=
      h2.trans (h1.trans (mul_le_mul_of_nonneg_left hq2e he29p.le))
    have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
      have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
      exact_mod_cast this
    have h4 : (q : ℝ) ≤ q * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      exact le_mul_of_one_le_left hq0.le this
    have h5 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h6 := mul_le_mul_of_nonneg_left hGq he29p.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
    have h8 := mul_le_mul_of_nonneg_left hG1 he29p.le
    linarith only [h5, h6, h7, h8]
  -- the point `g` and the value `z`
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  obtain ⟨z, hz⟩ := hv
  have hzr : (q : ℝ) * z = (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at this; linarith
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have hqzb : (q : ℝ) * zb = (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by
    rw [ezb]; field_simp
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d := by
    exact ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d := by
    exact ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hzz : |(z : ℝ) - zb| ≤ 2 * X * exp (-30 * P.llN ^ 2) := by
    have hq' : (q : ℝ) * ((z : ℝ) - zb) =
        (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) := by
      linarith
    have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
      mul_le_mul ha2 (by linarith [hg2r.2]) (by linarith [hg2r.1]) (by linarith)
    have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
      mul_le_mul (by linarith) (by linarith [hg1r.2]) (by linarith [hg1r.1]) (by linarith)
    have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
      mul_nonneg (by linarith) (by linarith [hg2r.1])
    have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
      mul_nonneg (by linarith) (by linarith [hg1r.1])
    have h5 : |(q : ℝ) * ((z : ℝ) - zb)| ≤ P.Efun q * d := by
      rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    rw [abs_mul, abs_of_pos hq0] at h5
    have h6 : (P.Efun q : ℝ) * d ≤ (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hdup hEpos.le
    have h7 : (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) =
        (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) := by
      rw [hX]; field_simp
    have : (q : ℝ) * |(z : ℝ) - zb| ≤ (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) := by
      rw [h7]; linarith
    exact le_of_mul_le_mul_left this hq0
  -- the progression
  set R := P.Tmin q / 2 with hR
  set δ' : ℤ := σ * δ with hδ'
  have hδ'abs : δ'.natAbs = D := by
    rw [hδ', Int.natAbs_mul]
    rcases hσ with h | h <;> simp [h, hDdef]
  have hTr1 : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q + 1 := by
    unfold Params.Tmin Params.LG
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hTr0 : L13 P.N (-0.19) * d / P.Efun q ≤ (P.Tmin q : ℝ) := by
    unfold Params.Tmin Params.LG
    exact Nat.le_ceil _
  have hd2G : (d : ℝ) ≤ 2 * P.G := by
    have : (d : ℝ) ≤ P.G + 1 := by
      have h1 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      exact_mod_cast h1
    linarith
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hRge : (P.Tmin q : ℝ) - 1 ≤ 2 * R := by
    have : P.Tmin q ≤ 2 * (P.Tmin q / 2) + 1 := by omega
    have h' : (P.Tmin q : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hEq' : (P.Efun q : ℝ) * P.G = X * q := by rw [hX]; field_simp
  -- `R D ≤ e29 X / 256`
  have hRD : (R : ℝ) * D ≤ e29 * X / 128 := by
    have h1 : (R : ℝ) * D * q ≤ (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) := by
      have := mul_le_mul hRle hDup (by positivity) (by positivity)
      calc (R : ℝ) * D * q = R * (D * q) := by ring
        _ ≤ _ := this
    have h2 : (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) ≤
        (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) := by
      have := mul_le_mul_of_nonneg_right hTr1 (show (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / 8 by positivity)
      linarith only [this]
    have h3 : (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) =
        L13 P.N (-0.19) * d * P.Efun q / 8 + (P.Efun q : ℝ) ^ 2 / 8 := by
      field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 8 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 8 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 8 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 8000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      nlinarith
    have h6 : (R : ℝ) * D * q ≤ e29 * X / 128 * q := by
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      nlinarith
    exact le_of_mul_le_mul_right h6 hq0
  -- the centre `z_c`
  set zcZ : ℤ := z - R * δ' with hzcZ
  have hzcR : ((zcZ : ℤ) : ℝ) = (z : ℝ) - R * (δ' : ℝ) := by rw [hzcZ]; push_cast; ring
  have hδ'D : |(δ' : ℝ)| = D := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hδ'abs]
  have hzcz : |((zcZ : ℤ) : ℝ) - z| ≤ R * D := by
    rw [hzcR]
    have : (z : ℝ) - R * δ' - z = -(R * δ') := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hR0, hδ'D]
  have hzcb : |((zcZ : ℤ) : ℝ) - zb| ≤ e29 * X / 64 := by
    have h1 := abs_sub_le (((zcZ : ℤ) : ℝ)) (z : ℝ) zb
    have h2 : 2 * X * exp (-30 * P.llN ^ 2) ≤ e29 * X / 256 := by
      linarith only [mul_le_mul_of_nonneg_left he30 hXpos.le]
    linarith only [h1, hzcz, hzz, hRD, h2, mul_pos he29p hXpos]
  have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
  obtain ⟨hzc1, hzc2⟩ := abs_le.1 hzcb
  have hzcpos : X / 8 ≤ ((zcZ : ℤ) : ℝ) := by
    linarith only [hzc1, hzlow', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzcup : ((zcZ : ℤ) : ℝ) ≤ 3 * X := by
    linarith only [hzc2, hzup', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzc0 : 0 ≤ zcZ := by
    have : (0 : ℝ) ≤ ((zcZ : ℤ) : ℝ) := by linarith only [hzcpos, hXpos]
    exact_mod_cast this
  set z0 : ℕ := zcZ.toNat with hz0
  have hz0Z : (z0 : ℤ) = zcZ := Int.toNat_of_nonneg hzc0
  have hz0R : (z0 : ℝ) = ((zcZ : ℤ) : ℝ) := by rw [← hz0Z]; simp
  have hz0pos : (0 : ℝ) < z0 := by rw [hz0R]; linarith only [hzcpos, hXpos]
  have hdist : |zb - z0| ≤ e29 * z0 := by
    rw [hz0R, abs_sub_comm]
    have : e29 * X / 64 ≤ e29 * ((zcZ : ℤ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hzcpos he29p.le, mul_pos he29p hXpos]
    linarith only [hzcb, this]
  -- the tuned pair
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  rw [← htb] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  set y := (P.tbar q s w).2 with hy
  set u := (P.tbar q s w).1 with hu
  have hU := hL.U
  have hAdm : P.Admissible y u := ⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩
  have hy1 : (1 : ℝ) ≤ y := by
    have : 1 ≤ y := le_trans (Nat.one_le_two_pow) hybd
    exact_mod_cast this
  have hu10 : (10 : ℝ) ≤ u := by exact_mod_cast hubd
  -- logarithmic condition at the centre
  have hlogc : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 := by
    have hzbX : X / 8 ≤ zb := by linarith only [hzlow', hXpos]
    have hz0X : X / 8 ≤ (z0 : ℝ) := by rw [hz0R]; exact hzcpos
    have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < X / 8) hzbX hz0X
    have h2 : |zb - (z0 : ℝ)| ≤ e29 * X / 64 := by rw [hz0R, abs_sub_comm]; exact hzcb
    have h3 : |zb - (z0 : ℝ)| / (X / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : e29 * X / 64 ≤ 1 / 2 * (X / 8) := by
        linarith only [mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
      linarith only [h2, this]
    have h4 : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤
        |4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb| + |Real.log zb - Real.log z0| := by
      have := abs_add_le (4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb)
        (Real.log zb - Real.log z0)
      have e : 4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb + (Real.log zb - Real.log z0) =
          4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0 := by ring
      rwa [e] at this
    linarith only [h4, hlog, h1, h3]
  -- `D` is small
  have hDN : D ≤ P.N := by
    have h1 : (D : ℝ) ≤ q := by
      have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
      have h8 := pow_le_pow_left₀ hEpos.le h7 2
      refine le_of_mul_le_mul_right ?_ hq0
      linarith only [hDup, h8, sq_nonneg (q : ℝ)]
    have h2 : D ≤ q := by exact_mod_cast h1
    exact h2.trans (hq2.trans Params.Q0_le_N)
  have hωD : (omega D : ℝ) ≤ 2 * Real.log P.N := omega_le_two_log hDpos hDN
  have hDexp : (D : ℝ) ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have hE2 : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      have h1 := pow_le_pow_left₀ hEpos.le hEle 2
      have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
          q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [sq, ← exp_add]
        have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2)
            = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
        rw [this, exp_add, exp_log hq0]
      linarith only [h1, h2]
    have h3 : (D : ℝ) * q ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      linarith only [hDup, hE2, mul_pos hq0 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4))]
    have h4 : (D : ℝ) * q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) * q := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 hq0
  have hqBe : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
    (exp_le_exp.2 hBl1).trans (le_of_eq (exp_log hB0))
  have hDy : (D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) := by
    refine hDexp.trans ?_
    calc exp (4 * Lambda13 (P.N : ℝ) + 4)
        ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * (0.99 * (3 / 10))) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 * (3 / 10) : ℝ) := by
          rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 * (3 / 10) : ℝ) :=
          Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul hB0.le] <;> norm_num
      _ ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
  have hgcd : (Nat.gcd z0 D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hDpos (Nat.gcd_dvd_right z0 D)) hDy
  have hyy0 : (0 : ℝ) < y := by linarith
  have hQAP : D ≤ QAP y u := by
    unfold QAP x1
    apply Nat.le_floor
    refine hDy.trans ?_
    have e : ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) =
        (y : ℝ) ^ ((u : ℝ) / 2 - 1 / 16) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hyy0.le,
        ← Real.rpow_add hyy0]
      congr 1; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hFb : ∀ f ∈ Fbad P.N y u, ¬ f ∣ D := by
    intro f hf hfd
    have hf1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hf).1).1
    have hfD : f ≤ D := Nat.le_of_dvd hDpos hfd
    have hDfl : D ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := by
      apply Nat.le_floor
      refine hDy.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    omega
  -- the window
  have hLq : 8 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
    have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
    exact_mod_cast this
  have hq1r : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hqqq : (8 : ℝ) ≤ (q : ℝ) * q * q := by
    have h2 : (4 : ℝ) ≤ q * q := by nlinarith only [hq1r]
    have := mul_le_mul h2 hq1r (by norm_num) (by positivity)
    linarith only [this]
  have hG2 : (q : ℝ) * q * q / 2 ≤ P.G := by linarith
  have hLG : 4 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * d := by
    have hqdr : (q : ℝ) * q * q ≤ d := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL19pos.le
    have h3 : 8 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL19pos.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    linarith only [h1, h4, h7, hq0]
  have hT4 : (4 : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q := by
    rw [le_div_iff₀ hEpos]; linarith only [hLG]
  have hTmin4 : (4 : ℝ) ≤ P.Tmin q := hT4.trans hTr0
  have hX_Dmin : P.Dmin q * (L13 P.N (-0.19) * d / P.Efun q) =
      exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd := by
    unfold Params.Dmin; rw [hXd]; field_simp
  have h2R : (P.Tmin q : ℝ) / 2 ≤ 2 * R := by linarith only [hRge, hTmin4]
  have hDR : exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd / 2 ≤ 2 * D * R := by
    have h1 : P.Dmin q * (L13 P.N (-0.19) * d / P.Efun q) ≤ D * P.Tmin q :=
      mul_le_mul hDlow hTr0 (by positivity) hDposr.le
    have h2 : (D : ℝ) * (P.Tmin q / 2) ≤ D * (2 * R) := mul_le_mul_of_nonneg_left h2R hDposr.le
    linarith only [h1, h2, hX_Dmin]
  have hXd0 : 0 ≤ Xd := by rw [hXd]; positivity
  have hzcDR : ((z0 : ℝ) - D * R) * L13 P.N (-1 / 5) ≤ 2 * (D : ℝ) * R := by
    have hL15 : 0 ≤ L13 P.N (-1 / 5) := by unfold L13; positivity
    have h1 : ((z0 : ℝ) - D * R) * L13 P.N (-1 / 5) ≤ (3 * X) * L13 P.N (-1 / 5) := by
      refine mul_le_mul_of_nonneg_right ?_ hL15
      have : 0 ≤ (D : ℝ) * R := by positivity
      rw [hz0R]; linarith only [hzcup, this]
    have h2 : (3 * X) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd / 2 := by
      have h3 := mul_le_mul_of_nonneg_right hXXd hL15
      have h4 := mul_le_mul_of_nonneg_left hL2 hXd0
      linarith only [h3, h4]
    linarith only [h1, h2, hDR]
  have hDT : (D : ℝ) * P.Tmin q ≤ e29 * X / 64 := by
    have h1 : (D : ℝ) * P.Tmin q * q ≤
        ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) := by
      have := mul_le_mul hDup hTr1 (Nat.cast_nonneg _) (by positivity)
      calc (D : ℝ) * P.Tmin q * q = (D * q) * P.Tmin q := by ring
        _ ≤ _ := this
    have h3 : ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) =
        L13 P.N (-0.19) * d * P.Efun q / 4 + (P.Efun q : ℝ) ^ 2 / 4 := by field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 4 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 4 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 4 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 4000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      linarith only [this]
    have h6 : (D : ℝ) * P.Tmin q * q ≤ e29 * X / 64 * q := by
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      have h7 : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEGX]
      linarith only [h1, h3, h4, h5, h7, mul_nonneg he29p.le (mul_nonneg hEpos.le hG0.le)]
    exact le_of_mul_le_mul_right h6 hq0
  have hzcUp : 2 * (D : ℝ) * R ≤ ((z0 : ℝ) - D * R) * e29 := by
    have h1 : 2 * (D : ℝ) * R ≤ D * P.Tmin q := by
      have := mul_le_mul_of_nonneg_left hRle hDposr.le
      linarith only [this]
    have h2 : (D : ℝ) * R ≤ e29 * X / 128 := by linarith only [hRD]
    have h3 : X / 16 ≤ (z0 : ℝ) - D * R := by
      rw [hz0R]
      linarith only [hzcpos, h2, mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
    have h4 := mul_le_mul_of_nonneg_right h3 he29p.le
    linarith only [h2, h4, mul_pos he29p hXpos]
  -- apply the progression lemma
  have key := hap y u z0 R D zb hAdm hz0pos hlogc hωD hgcd hQAP hFb hzcDR hzcUp hdist
  -- re-index the sum
  have hterm : ∀ t : ℕ, (w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q =
      z - t * δ' := by
    intro t
    have e : w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1)) =
        q * (z - t * δ') := by
      rw [hδ']; linear_combination hz - (t : ℤ) * σ * hδ
    rw [e]; exact Int.mul_ediv_cancel_left _ hqne
  have hsum : ∑ t ∈ Finset.range (2 * R + 1),
      (wt y u ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) := by
    simp only [hterm]
    have := sum_range_AP (fun x : ℤ => (wt y u x : ℝ)) z δ' R
    rw [this, hδ'abs, hz0Z, hzcZ]
  have hnu : P.nuB q s w = nu zb y u := rfl
  obtain ⟨-, hk2⟩ := abs_le.1 key
  have hcast : ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  show ∑ t ∈ Finset.range (2 * R + 1), _ ≤ _
  rw [hsum, hcast, hnu]
  linarith

open Classical in
/-- **L4.3 depth-3 leaf (uniform comparison along one lattice)** (PDF pp. 33–34): for
`(a, b) ∈ B*` (so `r = a b⁻¹` is non-skewed), `∑_{a' ∈ Λ_{q₀,r} ∩ B*} ν_{a'} ≤
(1 + O(e^{−27(ln ln N)²})) μ_rat` (sub-boxes, Möbius over `gcd`, jump thresholds). -/
-- UNCHECKED statement.
theorem far_lattice (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        P.nuB q s w' ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s := by
  sorry

/-! ### Divisor sums `∑_{d ∣ a} d^{-1/2}` (for `fibre_good_g0_sharp`) -/

/-- Rank bound: `∑_{p ∈ S} p^{-1/2} ≤ 2 √|S|` for a finite set of positive integers. -/
theorem sum_inv_sqrt_le_two_sqrt_card (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∑ p ∈ S, 1 / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (S.card : ℝ) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl _ (hlt m h)
    have hs' : ∀ p ∈ s, 1 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hm1 : 1 ≤ m := hS m (Finset.mem_insert_self _ _)
    have ih' := ih hs'
    -- `|s| + 1 ≤ m`
    have hsub : s ⊆ Finset.Ico 1 m := fun p hp =>
      Finset.mem_Ico.2 ⟨hs' p hp, hlt p hp⟩
    have hcard : s.card + 1 ≤ m := by
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    rw [Finset.sum_insert hms, Finset.card_insert_of_notMem hms]
    have hcast : ((s.card + 1 : ℕ) : ℝ) = (s.card : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hn0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    have hmr : (s.card : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hcard
    generalize (s.card : ℝ) = n at ih' hn0 hmr ⊢
    obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt n := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt (n + 1) := ⟨_, rfl⟩
    rw [← hu] at ih'
    rw [← hv]
    have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
    have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.2 (by linarith)
    have hu2 : u * u = n := by rw [hu]; exact Real.mul_self_sqrt hn0
    have hv2 : v * v = n + 1 := by rw [hv]; exact Real.mul_self_sqrt (by linarith)
    have hvm : v ≤ Real.sqrt (m : ℝ) := by rw [hv]; exact Real.sqrt_le_sqrt hmr
    have h1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / v :=
      one_div_le_one_div_of_le hv0 hvm
    have h2 : 1 / v ≤ 2 * v - 2 * u := by
      rw [div_le_iff₀ hv0]
      nlinarith [sq_nonneg (v - u)]
    linarith

/-- The arithmetic function `n ↦ n^{-1/2}`. -/
noncomputable def invSqrtAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else 1 / Real.sqrt (n : ℝ), by simp⟩

theorem invSqrtAF_apply (n : ℕ) (hn : n ≠ 0) : invSqrtAF n = 1 / Real.sqrt (n : ℝ) := by
  simp [invSqrtAF, hn]

theorem invSqrtAF_mul (m n : ℕ) : invSqrtAF (m * n) = invSqrtAF m * invSqrtAF n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [invSqrtAF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invSqrtAF]
  rw [invSqrtAF_apply _ (by positivity), invSqrtAF_apply _ hm.ne', invSqrtAF_apply _ hn.ne']
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

theorem invSqrtAF_isMultiplicative : invSqrtAF.IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => invSqrtAF_mul m n⟩
  rw [invSqrtAF_apply 1 one_ne_zero]; simp

theorem invSqrtAF_pow (p i : ℕ) : invSqrtAF (p ^ i) = invSqrtAF p ^ i := by
  induction i with
  | zero => simp [invSqrtAF_isMultiplicative.1]
  | succ i ih => rw [pow_succ, invSqrtAF_mul, ih, pow_succ]

/-- `∑_{d ∣ a} d^{-1/2} ≤ exp (8 √ω(a))`. -/
theorem sum_divisors_inv_sqrt_le (a : ℕ) (ha : 0 < a) :
    ∑ d ∈ a.divisors, 1 / Real.sqrt (d : ℝ) ≤ Real.exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) := by
  classical
  have hmul : ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul invSqrtAF_isMultiplicative
  have hsum : ∑ d ∈ a.divisors, 1 / Real.sqrt (d : ℝ) =
      ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) a := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd =>
      (invSqrtAF_apply d (Nat.pos_of_mem_divisors hd).ne').symm
  rw [hsum, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmul ha.ne']
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  have hfac : ∀ p ∈ a.primeFactors,
      ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) (p ^ (a.factorization p)) ≤
        Real.exp (4 * (1 / Real.sqrt (p : ℝ))) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]
    have hx : invSqrtAF p = 1 / Real.sqrt (p : ℝ) := invSqrtAF_apply p hpp.ne_zero
    simp only [invSqrtAF_pow, hx]
    set x : ℝ := 1 / Real.sqrt (p : ℝ) with hxdef
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have h : Real.sqrt ((4 / 3) ^ 2) ≤ Real.sqrt (p : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsp : 0 < Real.sqrt (p : ℝ) := by linarith
    have hx0 : 0 ≤ x := by positivity
    have hx34 : x ≤ 3 / 4 := by
      rw [hxdef, div_le_iff₀ hsp]; linarith
    have hx1 : x ≠ 1 := by intro h; linarith
    rw [geom_sum_eq hx1]
    have h1 : (x ^ (a.factorization p + 1) - 1) / (x - 1) ≤ 1 / (1 - x) := by
      have hpow : 0 ≤ x ^ (a.factorization p + 1) := pow_nonneg hx0 _
      have e : (x ^ (a.factorization p + 1) - 1) / (x - 1) =
          (1 - x ^ (a.factorization p + 1)) / (1 - x) := by
        rw [div_eq_div_iff (by intro h; apply hx1; linarith) (by intro h; apply hx1; linarith)]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : 1 / (1 - x) ≤ 1 + 4 * x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (4 * x)]))
  calc ∏ p ∈ a.primeFactors,
        ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) (p ^ (a.factorization p))
      ≤ ∏ p ∈ a.primeFactors, Real.exp (4 * (1 / Real.sqrt (p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) hfac
        rw [ArithmeticFunction.coe_zeta_mul_apply]
        exact Finset.sum_nonneg fun d hd => by
          rw [invSqrtAF_apply d (Nat.pos_of_mem_divisors hd).ne']; positivity
    _ = Real.exp (4 * ∑ p ∈ a.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        have := sum_inv_sqrt_le_two_sqrt_card a.primeFactors fun p hp =>
          (Nat.prime_of_mem_primeFactors hp).one_le
        linarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 leaf (good `g₀`, sharp)** (PDF p. 33): outside a proportion
`≤ e^{−27(ln ln N)²}` of the block `I^{(s₀)}`, `q₀ ∤ g₀` and `gcd(g₀, a) ≤ B^{1/4}`. The second
condition uses `#{g : gcd(g, a) > T} ≤ ∑_{d ∣ a, d > T} (D/d + 1)` with `1/d ≤ d^{-1/2}T^{-1/2}`,
`∑_{d ∣ a} d^{-1/2} ≤ exp (8 √ω(a))` and `ω(a) ≤ Λ_{1/3}²/256` (from `a ≤ E_q`, `ln Q₀ ≲ Λ_{2/3}`). -/
theorem fibre_good_g0_tiny (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-Lambda13 (P.N : ℝ))) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs w hw
  subst hPN
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨hE1', hE2', hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw'.1
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw1pos.le
  have har : (a : ℝ) = (w.1 : ℝ) := by rw [ha, Int.cast_natCast]
  have hapos : 0 < a := by
    have : (0 : ℝ) < a := by rw [har]; linarith
    exact_mod_cast this
  have haq : a < q := by
    have : (a : ℝ) < q := by rw [har]; linarith
    exact_mod_cast this
  have haN : a ≤ P.N := by
    have := Params.Q0_le_N (P := P)
    omega
  have hq0nat : 0 < q := hqp.pos
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlogN := hL.logN
  -- sizes
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L : ℕ, L = (P.block s.1).card := ⟨_, rfl⟩
  have hDL : D ≤ L := by rw [hD, hL']; exact Params.block_card_ge hs1
  have hqD3 : q * q * q ≤ D := by
    rw [hD]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hqq1 : 1 ≤ q := by omega
  have hqle : q ≤ D := by
    refine le_trans ?_ hqD3
    calc q = q * 1 * 1 := by ring
      _ ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hqq1) hqq1
  have hdiam : ∀ x ∈ P.block s.1, ∀ y ∈ P.block s.1, y ≤ x → x - y ≤ D := by
    intro x hx y hy hxy
    rw [hD]; exact Params.block_diam hx hy hxy
  -- (1) multiples of `q`
  set B1 := (P.block s.1).filter (fun g => q ∣ g) with hB1def
  have hB1c : B1.card ≤ D / q + 1 := by
    have := Params.card_class_le hq0nat hdiam (0 : ZMod q)
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x q).symm
  set ε := exp (-Lambda13 (P.N : ℝ)) with hε
  have hε0 : 0 < ε := exp_pos _
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hB1
      _ = (P.B : ℝ) := exp_log hB0
      _ ≤ q := by exact_mod_cast hBq.le
  have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0nat
  have hεq : 4 ≤ ε * q := by
    have h1 : ε * exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ ε * q :=
      mul_le_mul_of_nonneg_left hqB hε0.le
    have h2 : exp 3 ≤ exp (-Lambda13 (P.N : ℝ) + (18 * Lambda13 (P.N : ℝ) - 20)) :=
      exp_le_exp.2 (by nlinarith [hL.lam])
    rw [exp_add, ← hε] at h2
    have h3 := add_one_le_exp (3 : ℝ)
    linarith
  have hDr : (D : ℝ) ≤ L := by exact_mod_cast hDL
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hqL : (q : ℝ) * q * q ≤ L := by
    have : q * q * q ≤ L := hqD3.trans hDL
    exact_mod_cast this
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hapos' : (0 : ℝ) < a := by exact_mod_cast hapos
  -- (1) multiples of `q`
  have hB1R : (B1.card : ℝ) ≤ ε / 2 * L := by
    have h2 : 1 ≤ D / q := (Nat.le_div_iff_mul_le hq0nat).2 (by omega)
    have h3 : D / q * q ≤ D := Nat.div_mul_le_self D q
    have h4 : B1.card ≤ 2 * (D / q) := by omega
    have h5 : B1.card * q ≤ 2 * D := by
      calc B1.card * q ≤ 2 * (D / q) * q := Nat.mul_le_mul_right q h4
        _ = 2 * (D / q * q) := by ring
        _ ≤ 2 * D := by omega
    have h5r : (B1.card : ℝ) * q ≤ 2 * D := by exact_mod_cast h5
    have hB0' : (0 : ℝ) ≤ B1.card := Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_left hεq hB0'
    nlinarith
  -- (2) large gcd, by the divisor-sum bound
  have hgi : ∀ g : ℕ, Int.gcd (g : ℤ) w.1 = Nat.gcd g a := by
    intro g; rw [ha]; first | exact Int.gcd_natCast_natCast g a | rfl
  set T : ℝ := (P.B : ℝ) ^ ((1 : ℝ) / 4) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hB0 _
  have hTlow : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 4) ≤ T := by
    have h1 : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
      (exp_le_exp.2 hB1).trans (le_of_eq (exp_log hB0))
    calc exp ((18 * Lambda13 (P.N : ℝ) - 20) / 4)
        = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ T := Real.rpow_le_rpow (exp_pos _).le h1 (by norm_num)
  have hsT : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ≤ Real.sqrt T := by
    have h : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ^ 2 ≤ T := by
      rw [← Real.exp_nat_mul]
      refine le_trans (le_of_eq ?_) hTlow
      congr 1; push_cast; ring
    calc exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8)
        = Real.sqrt (exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ^ 2) :=
          (Real.sqrt_sq (exp_pos _).le).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt h
  have hsT0 : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set B2 := (P.block s.1).filter
    (fun g : ℕ => T < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)) with hB2def
  set F := a.divisors.filter (fun d : ℕ => T < (d : ℝ)) with hF
  have hsubB2 : B2 ⊆ F.biUnion (fun d => (P.block s.1).filter (fun g => d ∣ g)) := by
    intro g hg
    obtain ⟨hgb, hgT⟩ := Finset.mem_filter.1 hg
    rw [hgi g] at hgT
    refine Finset.mem_biUnion.2 ⟨Nat.gcd g a, Finset.mem_filter.2 ⟨?_, hgT⟩,
      Finset.mem_filter.2 ⟨hgb, Nat.gcd_dvd_left _ _⟩⟩
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hapos.ne'⟩
  have hcls : ∀ d ∈ F, ((P.block s.1).filter (fun g => d ∣ g)).card ≤ D / d + 1 := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    have := Params.card_class_le hdpos hdiam (0 : ZMod d)
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x d).symm
  have hB2c : (B2.card : ℝ) ≤
      ∑ d ∈ F, ((D : ℝ) * ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T)) + 1) := by
    have h1 := (Finset.card_le_card hsubB2).trans Finset.card_biUnion_le
    have h2 : B2.card ≤ ∑ d ∈ F, (D / d + 1) :=
      h1.trans (Finset.sum_le_sum hcls)
    have h2r : (B2.card : ℝ) ≤ ∑ d ∈ F, (((D / d : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    refine h2r.trans (Finset.sum_le_sum fun d hd => ?_)
    obtain ⟨hdd, hdT⟩ := Finset.mem_filter.1 hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have h3 : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := Nat.cast_div_le
    have h4 : 1 / (d : ℝ) ≤ (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T) := by
      have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdr
      have hle : Real.sqrt T ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hdT.le
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt hdr.le
      calc 1 / (d : ℝ) = 1 / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by rw [hsq]
        _ ≤ 1 / (Real.sqrt (d : ℝ) * Real.sqrt T) :=
          one_div_le_one_div_of_le (mul_pos hsd hsT0) (mul_le_mul_of_nonneg_left hle hsd.le)
        _ = _ := by rw [one_div_mul_one_div]
    have h5 : (D : ℝ) / d = (D : ℝ) * (1 / d) := by ring
    have h6 := mul_le_mul_of_nonneg_left h4 hD0
    linarith
  -- the divisor sum
  have hσ : ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) ≤ exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => by positivity)).trans (sum_divisors_inv_sqrt_le a hapos)
  -- `ω(a) ≤ Λ²/256`
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hΛ0 : 0 < Lambda13 (P.N : ℝ) := by linarith
  have hlogN1 : 1 < Real.log (P.N : ℝ) := by linarith
  have hUps : Ups (P.N : ℝ) * P.llN = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlogN1
  obtain ⟨-, e2⟩ := hL.scales
  have hΛ23t : Lambda23 (P.N : ℝ) * P.llN = Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) := by
    rw [e2, ← hUps]; ring
  have hΛ230 : 0 ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_nonneg (by linarith [hL.U]) hΛ0.le
  have hΛ23 : Lambda23 (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) := by
    rw [← hΛ23t]
    exact mul_le_mul_of_nonneg_left ht105 hΛ230
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hωl := card_primeFactors_mul_log_two_le a
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hω0 : (0 : ℝ) ≤ a.primeFactors.card := Nat.cast_nonneg _
  have hlogaE : Real.log a ≤ Real.log (P.Efun q : ℝ) :=
    Real.log_le_log hapos' (by rw [har]; exact hb2)
  have hωΛ : (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) / 256 := by
    have h1 : (a.primeFactors.card : ℝ) * (1 / 2) ≤ Real.log a := by
      have := mul_le_mul_of_nonneg_left hl2.le hω0
      linarith
    have hlq3 : Real.log (q : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := hlq2.trans hQ2
    have hsq := mul_le_mul_of_nonneg_left hΛ1 hΛ0.le
    nlinarith
  have h8ω : 8 * Real.sqrt (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) / 2 := by
    have h : Real.sqrt (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) / 16 := by
      calc Real.sqrt (a.primeFactors.card : ℝ)
          ≤ Real.sqrt ((Lambda13 (P.N : ℝ) / 16) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = _ := Real.sqrt_sq (by linarith)
    linarith
  -- the bound on `B2`
  have hFcard : (F.card : ℝ) ≤ a := by
    have : F.card ≤ a := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Nat.card_divisors_le_self a)
    exact_mod_cast this
  have hsum1 : ∑ d ∈ F, ((D : ℝ) * ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T)) + 1) =
      (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) + F.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by ring
  have hinvT : 1 / Real.sqrt T ≤ exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8)) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hsT
  have hexp : (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) ≤ ε / 4 * L := by
    have e1 : exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8)) *
        exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) ≤ ε / 4 := by
      rw [← exp_add]
      have h4 : 4 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
          8 * Real.sqrt (a.primeFactors.card : ℝ)) ≤ ε := by
        have h3 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
        calc 4 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ))
            ≤ exp 3 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (exp_pos _).le
          _ = exp (3 + (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ))) := (exp_add _ _).symm
          _ ≤ ε := exp_le_exp.2 (by linarith only [hlam2, h8ω, sq_nonneg P.llN, ht105])
      linarith
    have hσ0 : 0 ≤ ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) := Finset.sum_nonneg fun d _ => by positivity
    have e2' := mul_le_mul hinvT hσ hσ0 (exp_pos _).le
    calc (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ)
        ≤ L * (1 / Real.sqrt T * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hDr (by positivity)
      _ ≤ L * (ε / 4) := mul_le_mul_of_nonneg_left (e2'.trans e1) hL0
      _ = ε / 4 * L := by ring
  have haL : (a : ℝ) ≤ ε / 4 * L := by
    have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq.le
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0nat
    have h2 : (4 : ℝ) * q ≤ ε * q * q := by
      have := mul_le_mul_of_nonneg_right hεq hq0r.le
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_right h2 hq0r.le
    have h3 : ε * q * q * q ≤ ε * L := by
      have := mul_le_mul_of_nonneg_left hqL hε0.le
      linarith only [this]
    have h5 : (q : ℝ) ≤ q * q := le_mul_of_one_le_left hq0r.le h1
    linarith only [haq', h4, h3, h5]
  have hB2R : (B2.card : ℝ) ≤ ε / 2 * L := by
    have := hB2c.trans (le_of_eq hsum1)
    linarith [hexp, hFcard, haL]
  -- assembly
  set A' := (P.block s.1).filter
    (fun g : ℕ => ¬ q ∣ g ∧ ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4)) with hA'
  have hsub : P.block s.1 ⊆ (A' ∪ B1) ∪ B2 := by
    intro g hg
    by_cases h1 : q ∣ g
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h1⟩))
    · by_cases h2 : T < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hg, h1, not_lt.1 h2⟩))
  have hcard : L ≤ A'.card + B1.card + B2.card := by
    rw [hL']
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcardR : (L : ℝ) ≤ A'.card + B1.card + B2.card := by exact_mod_cast hcard
  have hLc : (L : ℝ) = ((P.block s.1).card : ℝ) := by rw [hL']
  refine ⟨A', Finset.filter_subset _ _, ?_, fun g0 hg0 => (Finset.mem_filter.1 hg0).2⟩
  rw [← hLc]
  linarith


open Classical in
/-- `fibre_good_g0_tiny` with the weaker proportion `e^{−27(ln ln N)²}`. -/
theorem fibre_good_g0_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-27 * P.llN ^ 2)) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  refine ((fibre_good_g0_tiny hC).and Params.evLargeN).mono fun P hP ⟨hT, hL⟩ => ?_
  intro q s hs w hw
  obtain ⟨A', hsub, hcard, hg⟩ := hT q s hs w hw
  refine ⟨A', hsub, ?_, hg⟩
  have hle : exp (-Lambda13 (P.N : ℝ)) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog), (show (105 : ℝ) ≤ P.llN from hL.loglog)])
  have h0 : (0 : ℝ) ≤ ((P.block s.1).card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hle h0]

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 sub-step (first moment, one fibre, sharp)**: as `mu_exp_fibre` with relative loss
`5 e^{−27(ln ln N)²}` (`fibre_window_sharp`, and `2q₀ ≤ e^{−27(ln ln N)²} |I^{(s₁)}|` as `q₀ > B`). -/
theorem mu_exp_fibre_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-27 * P.llN ^ 2)) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', (1 - 5 * exp (-27 * P.llN ^ 2)) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) ≤
        ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
  classical
  obtain ⟨N₁, h1⟩ := fibre_good_g0_sharp hC
  obtain ⟨N₂, h2⟩ := fibre_window_sharp hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q s hs w hw
  refine ⟨A', hA'sub, hA'card, fun g0 hg0 => ?_⟩
  obtain ⟨hg0q, hg0gcd⟩ := hA'good g0 hg0
  have hg0m : g0 ∈ P.block s.1 := hA'sub hg0
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  -- sizes of the block
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
      (le_trans (le_of_eq (by ring)) hQ3)
  have h200 : 200 * q ≤ (P.block s.2).card := by
    have : 200 ≤ q * q := by nlinarith
    exact le_trans (Nat.mul_le_mul_right q this) (le_trans hq3 hcardD)
  have hqc : q ≤ (P.block s.2).card := by omega
  have hne : (P.block s.2).Nonempty := Finset.card_pos.1 (by omega)
  have hS := Params.block_eq_Icc hne
  -- the pair `(a, b)`
  have ha0 : 0 ≤ w.1 := by
    have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  obtain ⟨c, R, hc, hmem, hcardle⟩ := exists_window hS hqp hqc (b := w.2) (g0 := g0) ha
  -- `z₀ ≥ 0`
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hnum : 0 ≤ w.1 * (c : ℤ) - w.2 * (g0 : ℤ) := by
    have hcr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
    have hgr : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
    have hG0 : (0 : ℝ) < P.G := (Params.G_log hP hL).2.2
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * c :=
      mul_le_mul hb1 hcr hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hgr (Nat.cast_nonneg _) (by linarith)
    have : (0 : ℝ) ≤ (w.1 : ℝ) * c - (w.2 : ℝ) * g0 := by
      nlinarith [mul_pos hEpos hG0]
    exact_mod_cast this
  have hz0 : 0 ≤ Params.zab g0 c q w + (m : ℤ) * R := by
    have : 0 ≤ Params.zab g0 c q w := Int.ediv_nonneg hnum (by positivity)
    have : (0 : ℤ) ≤ (m : ℤ) * R := by positivity
    omega
  have hz : (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) = Params.zab g0 c q w + m * R :=
    Int.toNat_of_nonneg hz0
  have hwin := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hlow := Params.Yab_window_lower hqp hg0q hb hm hc hmem hz
    (fun g1 => (Params.Yab_mem hP hL hs0 hw (g0, g1)).1)
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  set Sg := ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) with hSg
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
    exact exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hKle : K ≤ q * (2 * (R : ℝ) + 1) + 2 * q := by rw [hK]; exact_mod_cast hcardle
  -- `q > B`, so `ε q² ≥ 2`
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hlam2' : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hεq : 2 ≤ ε * ((q : ℝ) * q) := by
    have h1 : ε * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ ε * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e hε0.le
    have h2 : exp 1 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg P.llN, hlam2', (show (105 : ℝ) ≤ P.llN from hL.loglog)])
    rw [exp_add] at h2
    have h3 := add_one_le_exp (1 : ℝ)
    rw [← hε] at h2
    linarith
  -- `2q ≤ ε K`
  have h2qK : 2 * (q : ℝ) ≤ ε * K := by
    have h1 : ε * ((q : ℝ) * q * q) ≤ ε * K := mul_le_mul_of_nonneg_left hKq3 hε0.le
    have h2 := mul_le_mul_of_nonneg_right hεq hq0.le
    linarith
  have hwin' := abs_le.1 hwin
  have hlow' : (1 - 4 * ε) * ((2 * (R : ℝ) + 1) * ν) ≤ Sg := by
    have := hwin'.1
    linarith [hlow]
  have hqR : (1 - ε) * K ≤ q * (2 * (R : ℝ) + 1) := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact Nat.cast_nonneg _
  have h4 : 0 ≤ 1 - 4 * ε := by linarith
  have hfin : (1 - 5 * ε) * K * ν ≤ q * Sg := by
    have a1 := mul_le_mul_of_nonneg_left hlow' hq0.le
    have a2 := mul_le_mul_of_nonneg_left hqR (mul_nonneg h4 hν0)
    have hKν : 0 ≤ ε * (ε * (K * ν)) :=
      mul_nonneg hε0.le (mul_nonneg hε0.le (mul_nonneg hK0 hν0))
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ hq0]
  linarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 sub-step (column upper bound)**: for `(a, b) ∈ B*` and `g₀ ∈ I^{(s₀)}` with `q₀ ∤ g₀`,
`gcd(g₀, a) ≤ B^{1/4}`, the valid `g₁ ∈ I^{(s₁)}` (a progression `c + q₀ k`) carry
`∑_{g₁} Y_{a,b}(g₀, g₁) ≤ 2 |I^{(s₁)}| ν_{a,b}/q₀`: the symmetric window is controlled by
`fibre_window_sharp`, the at most three remaining valid points by `Y ≤ 1` and `ν ≥ L_N(1/3,−0.17)`. -/
theorem col_upper (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ 2 * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) := by
  classical
  obtain ⟨N₂, h2⟩ := fibre_window_sharp hC
  obtain ⟨N₄, h4⟩ := mu_step_nu hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₂ (max N₄ N₃), fun P hP hN q s hs w hw g0 hg0m hg0q hg0gcd => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  -- sizes of the block
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
      (le_trans (le_of_eq (by ring)) hQ3)
  have h200 : 200 * q ≤ (P.block s.2).card := by
    have : 200 ≤ q * q := by nlinarith
    exact le_trans (Nat.mul_le_mul_right q this) (le_trans hq3 hcardD)
  have hqc : q ≤ (P.block s.2).card := by omega
  have hne : (P.block s.2).Nonempty := Finset.card_pos.1 (by omega)
  have hS := Params.block_eq_Icc hne
  -- the pair `(a, b)`
  have ha0 : 0 ≤ w.1 := by
    have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  obtain ⟨c, R, hc, hmem, hcardle⟩ := exists_window hS hqp hqc (b := w.2) (g0 := g0) ha
  -- `z₀ ≥ 0`
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hnum : 0 ≤ w.1 * (c : ℤ) - w.2 * (g0 : ℤ) := by
    have hcr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
    have hgr : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
    have hG0 : (0 : ℝ) < P.G := (Params.G_log hP hL).2.2
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * c :=
      mul_le_mul hb1 hcr hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hgr (Nat.cast_nonneg _) (by linarith)
    have : (0 : ℝ) ≤ (w.1 : ℝ) * c - (w.2 : ℝ) * g0 := by
      nlinarith [mul_pos hEpos hG0]
    exact_mod_cast this
  have hz0 : 0 ≤ Params.zab g0 c q w + (m : ℤ) * R := by
    have : 0 ≤ Params.zab g0 c q w := Int.ediv_nonneg hnum (by positivity)
    have : (0 : ℤ) ≤ (m : ℤ) * R := by positivity
    omega
  have hz : (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) = Params.zab g0 c q w + m * R :=
    Int.toNat_of_nonneg hz0
  have hwin := h2 P hP (le_trans (le_max_left _ _) hN) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hweq := Params.Yab_window_eq (P := P) (s := s) hqp hg0q hb hm hc hz
  have hνlow := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
    exact exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the valid second coordinates
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) = ∑ g1 ∈ V, P.Yab q s w (g0, g1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    unfold Params.Yab
    rw [if_neg]
    intro h
    exact hn (Finset.mem_filter.2 ⟨hg1, h.2⟩)
  set W := (Finset.range (2 * R + 1)).image (fun k => c + q * k) with hW
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hqp.pos (by omega)
  have hWcard : W.card = 2 * R + 1 := by
    rw [hW, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hWV : W ⊆ V := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ?_⟩
    have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
        (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by push_cast; ring
    rw [e]
    exact dvd_add hc (dvd_mul_right _ _)
  have hSigW : ∑ g1 ∈ W, P.Yab q s w (g0, g1) =
      ∑ k ∈ Finset.range (2 * R + 1), P.Yab q s w (g0, c + q * k) :=
    Finset.sum_image hinj
  have hVcls : V ⊆ (P.block s.2).filter (fun x => (x : ZMod q) = (c : ZMod q)) := by
    intro x hx
    obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxb, ?_⟩
    haveI := Fact.mk hqp
    have h1 : (q : ℤ) ∣ w.1 * ((x : ℤ) - c) := by
      have e : w.1 * ((x : ℤ) - c) = (w.1 * x - w.2 * g0) - (w.1 * c - w.2 * g0) := by ring
      rw [e]; exact dvd_sub hxd hc
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd h1 with h | h
    · exact absurd h ha
    · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
      push_cast at h2
      exact sub_eq_zero.1 h2
  have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
    fun x hx y hy hxy => Params.block_diam hx hy hxy
  have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
    (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
  have hDq : (P.G + 1) / P.nG / q ≤ 2 * R + 3 := by
    refine Nat.div_le_of_le_mul ?_
    have := hcardD.trans hcardle
    nlinarith
  have hsd : (V \ W).card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card hWV
    omega
  have hYle : ∀ g1, P.Yab q s w (g0, g1) ≤ 1 := fun g1 =>
    (Params.Yab_mem hP hL hs0 hw (g0, g1)).2
  have hsdY : ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ 3 := by
    calc ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ ((V \ W).card : ℝ) := by
          have := Finset.sum_le_card_nsmul (V \ W) (fun g1 => P.Yab q s w (g0, g1)) 1
            (fun g1 _ => hYle g1)
          simpa using this
      _ ≤ 3 := by exact_mod_cast hsd
  have hsplit : ∑ g1 ∈ V, P.Yab q s w (g0, g1) =
      ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) + ∑ g1 ∈ W, P.Yab q s w (g0, g1) :=
    (Finset.sum_sdiff hWV).symm
  -- window size
  have hq2R : q * (2 * R) ≤ (P.G + 1) / P.nG := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    simpa using this
  have hqRr : (q : ℝ) * (2 * R + 1) ≤ K + q := by
    have h1 : q * (2 * R) ≤ (P.block s.2).card := hq2R.trans hcardD
    have h2 : (q : ℝ) * (2 * R) ≤ K := by rw [hK]; exact_mod_cast h1
    linarith
  -- `q` is huge
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hKν : 6 * (q : ℝ) ≤ K * ν := by
    have h6 : (6 : ℝ) ≤ exp (36 * Lambda13 (P.N : ℝ) - 40) * L13 P.N (-0.17) := by
      unfold L13
      rw [← exp_add]
      have h1 : exp 5 ≤ exp (36 * Lambda13 (P.N : ℝ) - 40 + -0.17 * Lambda13 (P.N : ℝ)) :=
        exp_le_exp.2 (by nlinarith [hL.lam])
      have h2 := add_one_le_exp (5 : ℝ)
      linarith
    have h7 : (6 : ℝ) ≤ (q : ℝ) * q * ν := by
      have h8 := mul_le_mul hq2e hνlow (by unfold L13; positivity) (by positivity)
      linarith
    have h9 := mul_le_mul_of_nonneg_left h7 hq0.le
    have h10 := mul_le_mul_of_nonneg_right hKq3 hν0
    nlinarith
  have hqK : (10 : ℝ) ^ 6 * q ≤ K := by
    have h20' : (1048576 : ℝ) ≤ q := by exact_mod_cast h20
    nlinarith
  -- assembling
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  set T := ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
    (wt (P.tbar q s w).2 (P.tbar q s w).1
      ((((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) + m * t) : ℝ) with hT
  have hTle : T ≤ (1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν) := by nlinarith
  have hSV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ T + 3 := by
    rw [hsumV, hsplit, hSigW, ← hweq]
    linarith
  have hqT : (q : ℝ) * T ≤ (11 / 10) * ν * (K + q) := by
    have h1 := mul_le_mul_of_nonneg_left hTle hq0.le
    have h2 : (q : ℝ) * ((1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν)) =
        (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) := by ring
    have h3 : (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) ≤ (11 / 10) * ν * (K + q) := by
      have h4 : (1 + 4 * ε) * ν ≤ (11 / 10) * ν := by nlinarith
      calc (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) ≤ (11 / 10) * ν * ((q : ℝ) * (2 * R + 1)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ (11 / 10) * ν * (K + q) := mul_le_mul_of_nonneg_left hqRr (by positivity)
    linarith
  rw [mul_div_assoc', le_div_iff₀ hq0]
  have hνq : ν * q * 10 ^ 6 ≤ ν * K := by
    have := mul_le_mul_of_nonneg_left hqK hν0
    linarith only [this]
  have hKν0 : 0 ≤ ν * K := mul_nonneg hν0 (by linarith only [hqK, hq0])
  linarith only [mul_le_mul_of_nonneg_right hSV hq0.le, hqT, hνq, hKν, hKν0]

namespace Params

variable {P : Params}

/-- The blocks are at least `D = ⌊(G+1)/M_G⌋` apart: `start s + D ≤ start (s+1)`. -/
theorem blockStart_succ_ge (s : ℕ) :
    P.blockStart s + (P.G + 1) / P.nG ≤ P.blockStart (s + 1) := by
  have hn := P.nG_pos
  unfold blockStart
  have e : (s + 1) * (P.G + 1) + P.nG - 1 = (s * (P.G + 1) + P.nG - 1) + (P.G + 1) := by
    have : (s + 1) * (P.G + 1) = s * (P.G + 1) + (P.G + 1) := by ring
    rw [this]
    generalize s * (P.G + 1) = X
    omega
  rw [e]
  have h : (s * (P.G + 1) + P.nG - 1) / P.nG + (P.G + 1) / P.nG ≤
      ((s * (P.G + 1) + P.nG - 1) + (P.G + 1)) / P.nG := by
    rw [Nat.le_div_iff_mul_le hn, add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  omega

end Params

open Classical in
/-- `2 E T_min + 1 ≤ 2.01 L_N(1/3,−0.19) L_G` (`L_G = ⌊(G+1)/M_G⌋`): the boundary shifts are tiny
compared with a block. -/
theorem ET_le_d {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    2 * ((P.Efun q * P.Tmin q : ℕ) : ℝ) + 1 ≤
      (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hQ3 : P.Q0 ^ 3 ≤ P.LG := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ P.LG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  set ET := P.Efun q * P.Tmin q with hET
  have hTmin : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * (P.LG : ℝ) / P.Efun q + 1 := by
    unfold Params.Tmin
    exact (Nat.ceil_lt_add_one (by unfold L13; positivity)).le
  have hETR : (ET : ℝ) ≤ L13 P.N (-0.19) * P.LG + P.Efun q := by
    have h1 := mul_le_mul_of_nonneg_left hTmin hEpos.le
    have e : (P.Efun q : ℝ) * (L13 P.N (-0.19) * P.LG / P.Efun q + 1) =
        L13 P.N (-0.19) * P.LG + P.Efun q := by field_simp
    rw [hET]; push_cast
    linarith
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hLq : 1000 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hLd : 1000 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * P.LG := by
    have hqdr : (q : ℝ) * q * q ≤ P.LG := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL190.le
    have h3 : 1000 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL190.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    nlinarith
  have hE1000 : (1000 : ℝ) ≤ P.Efun q := hE0
  nlinarith

open Classical in
/-- The vertical boundary strip: `g₀ ∈ I^{(s₀)}` within `E T_min` of an endpoint. -/
theorem strip_card_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    (((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
          P.blockStart (s.1 + 1) ≤ g0 + P.Efun q * P.Tmin q).card : ℝ) ≤
      (201 / 100) * L13 P.N (-0.19) * ((P.block s.1).card : ℝ) := by
  have hs1 : s.1 < P.nG := hs.2.2.1
  have hDA : P.LG ≤ (P.block s.1).card := P.block_card_ge hs1
  set ET := P.Efun q * P.Tmin q with hET
  have hcnt : (((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + ET ∨ P.blockStart (s.1 + 1) ≤ g0 + ET).card) ≤ 2 * ET + 1 := by
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((P.block s.1).filter fun g0 : ℕ => g0 < P.blockStart s.1 + ET).card ≤ ET := by
      have hsub : ((P.block s.1).filter fun g0 : ℕ => g0 < P.blockStart s.1 + ET) ⊆
          Finset.Ico (P.blockStart s.1) (P.blockStart s.1 + ET) := by
        intro g hg
        obtain ⟨hgb, hgl⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_Ico.2 ⟨(P.blockStart_le_of_mem hgb).1, hgl⟩
      simpa using Finset.card_le_card hsub
    have h2 : ((P.block s.1).filter fun g0 : ℕ => P.blockStart (s.1 + 1) ≤ g0 + ET).card ≤
        ET + 1 := by
      have hsucc := Params.blockStart_succ_ge (P := P) s.1
      have hsub : ((P.block s.1).filter fun g0 : ℕ => P.blockStart (s.1 + 1) ≤ g0 + ET) ⊆
          Finset.Icc (P.blockStart (s.1 + 1) - ET) (P.blockStart (s.1 + 1)) := by
        intro g hg
        obtain ⟨hgb, hgl⟩ := Finset.mem_filter.1 hg
        have := (P.blockStart_le_of_mem hgb).2
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    omega
  have hcntR : ((((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + ET ∨ P.blockStart (s.1 + 1) ≤ g0 + ET).card : ℕ) : ℝ) ≤
      2 * (ET : ℝ) + 1 := by exact_mod_cast hcnt
  have hfin := ET_le_d hP hL hs
  have hDr : (P.LG : ℝ) ≤ (P.block s.1).card := by exact_mod_cast hDA
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  calc _ ≤ 2 * (ET : ℝ) + 1 := hcntR
    _ ≤ (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := hfin
    _ ≤ (201 / 100) * L13 P.N (-0.19) * ((P.block s.1).card : ℝ) :=
        mul_le_mul_of_nonneg_left hDr (by positivity)

namespace Params

variable {P : Params}

/-- `I^{(s)} = [blockStart s, blockStart (s+1))`: membership from the two inequalities. -/
theorem block_mem_of_between {s x : ℕ} (hs : s < P.nG) (h1 : P.blockStart s ≤ x)
    (h2 : x < P.blockStart (s + 1)) : x ∈ P.block s := by
  have hn := P.nG_pos
  unfold blockStart at h1 h2
  have hdm0 := Nat.div_add_mod (s * (P.G + 1) + P.nG - 1) P.nG
  have hml0 := Nat.mod_lt (s * (P.G + 1) + P.nG - 1) hn
  have hdm1 := Nat.div_mul_le_self ((s + 1) * (P.G + 1) + P.nG - 1) P.nG
  generalize (s * (P.G + 1) + P.nG - 1) / P.nG = k0 at h1 hdm0
  generalize ((s + 1) * (P.G + 1) + P.nG - 1) / P.nG = k1 at h2 hdm1
  have hA : s * (P.G + 1) ≤ k0 * P.nG := by rw [mul_comm k0]; omega
  have hk0x : k0 ≤ x - P.G := by omega
  have hk1x : (x - P.G) + 1 ≤ k1 := by omega
  have hx1 : s * (P.G + 1) ≤ (x - P.G) * P.nG :=
    hA.trans (Nat.mul_le_mul_right _ hk0x)
  have hx2 : ((x - P.G) + 1) * P.nG ≤ k1 * P.nG := Nat.mul_le_mul_right _ hk1x
  have hx3 : (x - P.G) * P.nG < (s + 1) * (P.G + 1) := by
    have e : ((x - P.G) + 1) * P.nG = (x - P.G) * P.nG + P.nG := by ring
    omega
  have hs1 : (s + 1) * (P.G + 1) ≤ P.nG * (P.G + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hx4 : x - P.G < P.G + 1 := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.nG) ?_
    calc (x - P.G) * P.nG < (s + 1) * (P.G + 1) := hx3
      _ ≤ P.nG * (P.G + 1) := hs1
      _ = (P.G + 1) * P.nG := by ring
  unfold block
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  unfold blockIdx
  exact Nat.div_eq_of_lt_le hx1 hx3

end Params

open Classical in
/-- **Trivial column bound**: `∑_{g₁} Y_{a,b}(g₀, g₁) ≤ 2|I^{(s₁)}|/q₀` (`Y ≤ 1` and the valid `g₁`
form one residue class mod `q₀`). -/
theorem col_trivial : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1,
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ 2 * ((P.block s.2).card : ℝ) / q := by
  classical
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨N₃, fun P hP hN q s hs w hw g0 hg0 => ?_⟩
  have hL := h3 P hP hN
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hQ3 := Params.Q0_cube_le hP hL
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) = ∑ g1 ∈ V, P.Yab q s w (g0, g1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    unfold Params.Yab
    rw [if_neg]
    intro h
    exact hn (Finset.mem_filter.2 ⟨hg1, h.2⟩)
  have hKq : (q : ℝ) ≤ ((P.block s.2).card : ℝ) := by
    have : q ≤ (P.block s.2).card := by
      have h1 : q ≤ q * q * q := by
        have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        calc q = q * 1 := by ring
          _ ≤ q * (q * q) := Nat.mul_le_mul_left q this
          _ = q * q * q := by ring
      exact h1.trans (hq3.trans hcardD)
    exact_mod_cast this
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ (P.block s.2).filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
      fun x hx y hy hxy => Params.block_diam hx hy hxy
    have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have hYle : ∀ g1, P.Yab q s w (g0, g1) ≤ 1 := fun g1 =>
      (Params.Yab_mem hP hL hs0 hw (g0, g1)).2
    have h1 : ∑ g1 ∈ V, P.Yab q s w (g0, g1) ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V (fun g1 => P.Yab q s w (g0, g1)) 1 (fun g1 _ => hYle g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ (((P.G + 1) / P.nG / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : (((P.G + 1) / P.nG / q : ℕ) : ℝ) ≤ (((P.G + 1) / P.nG : ℕ) : ℝ) / q :=
      Nat.cast_div_le
    have h4 : (((P.G + 1) / P.nG : ℕ) : ℝ) ≤ ((P.block s.2).card : ℝ) := by exact_mod_cast hcardD
    have h6 : (1 : ℝ) ≤ ((P.block s.2).card : ℝ) / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h7 : (((P.G + 1) / P.nG : ℕ) : ℝ) / q ≤ ((P.block s.2).card : ℝ) / q :=
      div_le_div_of_nonneg_right h4 hq0.le
    rw [hsumV]
    have e : 2 * ((P.block s.2).card : ℝ) / q = 2 * (((P.block s.2).card : ℝ) / q) := by ring
    rw [e]
    linarith

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Sharp column upper bound**: `col_upper` with the constant `1 + 7 e^{−27(ln ln N)²}`
(the three leftover valid points and the `q`-rounding are negligible against `K ν/q`). -/
theorem col_upper_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤
        (1 + 7 * exp (-27 * P.llN ^ 2)) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) := by
  classical
  obtain ⟨N₂, h2⟩ := fibre_window_sharp hC
  obtain ⟨N₄, h4⟩ := mu_step_nu hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₂ (max N₄ N₃), fun P hP hN q s hs w hw g0 hg0m hg0q hg0gcd => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  -- sizes of the block
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
      (le_trans (le_of_eq (by ring)) hQ3)
  have h200 : 200 * q ≤ (P.block s.2).card := by
    have : 200 ≤ q * q := by nlinarith
    exact le_trans (Nat.mul_le_mul_right q this) (le_trans hq3 hcardD)
  have hqc : q ≤ (P.block s.2).card := by omega
  have hne : (P.block s.2).Nonempty := Finset.card_pos.1 (by omega)
  have hS := Params.block_eq_Icc hne
  -- the pair `(a, b)`
  have ha0 : 0 ≤ w.1 := by
    have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  obtain ⟨c, R, hc, hmem, hcardle⟩ := exists_window hS hqp hqc (b := w.2) (g0 := g0) ha
  -- `z₀ ≥ 0`
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hnum : 0 ≤ w.1 * (c : ℤ) - w.2 * (g0 : ℤ) := by
    have hcr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
    have hgr : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
    have hG0 : (0 : ℝ) < P.G := (Params.G_log hP hL).2.2
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * c :=
      mul_le_mul hb1 hcr hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hgr (Nat.cast_nonneg _) (by linarith)
    have : (0 : ℝ) ≤ (w.1 : ℝ) * c - (w.2 : ℝ) * g0 := by
      nlinarith [mul_pos hEpos hG0]
    exact_mod_cast this
  have hz0 : 0 ≤ Params.zab g0 c q w + (m : ℤ) * R := by
    have : 0 ≤ Params.zab g0 c q w := Int.ediv_nonneg hnum (by positivity)
    have : (0 : ℤ) ≤ (m : ℤ) * R := by positivity
    omega
  have hz : (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) = Params.zab g0 c q w + m * R :=
    Int.toNat_of_nonneg hz0
  have hwin := h2 P hP (le_trans (le_max_left _ _) hN) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hweq := Params.Yab_window_eq (P := P) (s := s) hqp hg0q hb hm hc hz
  have hνlow := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
    exact exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the valid second coordinates
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) = ∑ g1 ∈ V, P.Yab q s w (g0, g1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    unfold Params.Yab
    rw [if_neg]
    intro h
    exact hn (Finset.mem_filter.2 ⟨hg1, h.2⟩)
  set W := (Finset.range (2 * R + 1)).image (fun k => c + q * k) with hW
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hqp.pos (by omega)
  have hWcard : W.card = 2 * R + 1 := by
    rw [hW, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hWV : W ⊆ V := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ?_⟩
    have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
        (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by push_cast; ring
    rw [e]
    exact dvd_add hc (dvd_mul_right _ _)
  have hSigW : ∑ g1 ∈ W, P.Yab q s w (g0, g1) =
      ∑ k ∈ Finset.range (2 * R + 1), P.Yab q s w (g0, c + q * k) :=
    Finset.sum_image hinj
  have hVcls : V ⊆ (P.block s.2).filter (fun x => (x : ZMod q) = (c : ZMod q)) := by
    intro x hx
    obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxb, ?_⟩
    haveI := Fact.mk hqp
    have h1 : (q : ℤ) ∣ w.1 * ((x : ℤ) - c) := by
      have e : w.1 * ((x : ℤ) - c) = (w.1 * x - w.2 * g0) - (w.1 * c - w.2 * g0) := by ring
      rw [e]; exact dvd_sub hxd hc
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd h1 with h | h
    · exact absurd h ha
    · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
      push_cast at h2
      exact sub_eq_zero.1 h2
  have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
    fun x hx y hy hxy => Params.block_diam hx hy hxy
  have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
    (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
  have hDq : (P.G + 1) / P.nG / q ≤ 2 * R + 3 := by
    refine Nat.div_le_of_le_mul ?_
    have := hcardD.trans hcardle
    nlinarith
  have hsd : (V \ W).card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card hWV
    omega
  have hYle : ∀ g1, P.Yab q s w (g0, g1) ≤ 1 := fun g1 =>
    (Params.Yab_mem hP hL hs0 hw (g0, g1)).2
  have hsdY : ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ 3 := by
    calc ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ ((V \ W).card : ℝ) := by
          have := Finset.sum_le_card_nsmul (V \ W) (fun g1 => P.Yab q s w (g0, g1)) 1
            (fun g1 _ => hYle g1)
          simpa using this
      _ ≤ 3 := by exact_mod_cast hsd
  have hsplit : ∑ g1 ∈ V, P.Yab q s w (g0, g1) =
      ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) + ∑ g1 ∈ W, P.Yab q s w (g0, g1) :=
    (Finset.sum_sdiff hWV).symm
  -- window size
  have hq2R : q * (2 * R) ≤ (P.G + 1) / P.nG := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    simpa using this
  have hqRr : (q : ℝ) * (2 * R + 1) ≤ K + q := by
    have h1 : q * (2 * R) ≤ (P.block s.2).card := hq2R.trans hcardD
    have h2 : (q : ℝ) * (2 * R) ≤ K := by rw [hK]; exact_mod_cast h1
    linarith
  -- `q` is huge
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hlam2' : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hεq2 : 2 ≤ ε * ((q : ℝ) * q) := by
    have h1 : ε * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ ε * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e hε0.le
    have h2 : exp 1 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg P.llN, hlam2', (show (105 : ℝ) ≤ P.llN from hL.loglog)])
    rw [exp_add] at h2
    have h3 := add_one_le_exp (1 : ℝ)
    rw [← hε] at h2
    linarith
  have hqε : 2 * (q : ℝ) ≤ ε * K := by
    have h1 := mul_le_mul_of_nonneg_left hKq3 hε0.le
    have h2 := mul_le_mul_of_nonneg_right hεq2 hq0.le
    linarith
  have hνq2 : 3 ≤ ε * ((q : ℝ) * q * ν) := by
    have h8 := mul_le_mul hq2e hνlow (by unfold L13; positivity) (by positivity)
    have h9 : 3 ≤ ε * (exp (36 * Lambda13 (P.N : ℝ) - 40) * L13 P.N (-0.17)) := by
      unfold L13
      rw [← exp_add]
      have h1 : exp 2 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40 +
          -0.17 * Lambda13 (P.N : ℝ))) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg P.llN, hlam2', (show (105 : ℝ) ≤ P.llN from hL.loglog), hL.lam])
      rw [exp_add, ← hε] at h1
      have h2 := add_one_le_exp (2 : ℝ)
      linarith
    have := mul_le_mul_of_nonneg_left h8 hε0.le
    linarith
  have h3q : 3 * (q : ℝ) ≤ ε * (K * ν) := by
    have h1 := mul_le_mul_of_nonneg_right hνq2 hq0.le
    have h2 := mul_le_mul_of_nonneg_left hKq3 (mul_nonneg hε0.le hν0)
    nlinarith
  -- assembling
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  set T := ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
    (wt (P.tbar q s w).2 (P.tbar q s w).1
      ((((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) + m * t) : ℝ) with hT
  have hTle : T ≤ (1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν) := by nlinarith
  have hSV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ T + 3 := by
    rw [hsumV, hsplit, hSigW, ← hweq]
    linarith
  have hqT : (q : ℝ) * T ≤ (1 + 4 * ε) * ν * (K + q) := by
    have h1 := mul_le_mul_of_nonneg_left hTle hq0.le
    have h2 : (q : ℝ) * ((1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν)) =
        (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) := by ring
    have h3 : (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) ≤ (1 + 4 * ε) * ν * (K + q) :=
      mul_le_mul_of_nonneg_left hqRr (by positivity)
    linarith
  rw [mul_div_assoc', le_div_iff₀ hq0]
  have hε2 : 1 + 4 * ε ≤ 2 := by linarith
  have hA : (1 + 4 * ε) * ν ≤ 2 * ν := mul_le_mul_of_nonneg_right hε2 hν0
  have hA' := mul_le_mul_of_nonneg_right hA hq0.le
  have hB := mul_le_mul_of_nonneg_left hqε hν0
  nlinarith [mul_le_mul_of_nonneg_right hSV hq0.le]

open Classical in
/-- **L4.3 depth-3 leaf (boundary strip, one pair)** (PDF p. 33): for `(a, b) ∈ B*`,
`E_I[1_{I_bdry} Y_{a,b}] ≤ 3 L_N(1/3,−0.19) ν_{a,b}/q₀`. The strip has `≤ 2 E_{q₀}T_min + 1`
values of `g₀`, a proportion `≤ 2.01 L_N(1/3,−0.19)` (`strip_card_le`, with `L_G = ⌊(G+1)/M_G⌋`);
on a good `g₀` the column sum is `≤ (1+7e^{−27(ln ln N)²})|I^{(s₁)}| ν/q₀` (`col_upper_sharp`),
the bad `g₀` (`fibre_good_g0_tiny`, a proportion `≤ e^{−Λ}`) contribute at most
`2|I^{(s₁)}|/q₀` each (`col_trivial`), and `ν ≥ L_N(1/3,−0.17)`. -/
theorem bdry_fibre (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w / q) := by
  classical
  have H := ((((fibre_good_g0_tiny hC).and (col_upper_sharp hC)).and col_trivial).and
    (mu_step_nu hC)).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨⟨hgood, hcol⟩, htriv⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  have hstripR := strip_card_le hP hL hs
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
    exact exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  set strip := A.filter (fun g0 : ℕ =>
    g0 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
      P.blockStart (s.1 + 1) ≤ g0 + P.Efun q * P.Tmin q) with hstrip
  have hIb : P.Ibdry q s = strip ×ˢ B1 := by
    ext g
    simp only [Params.Ibdry, Params.subBlock, Finset.mem_filter, Finset.mem_product, hstrip, hA, hB1]
    tauto
  have hsum : ∑ g ∈ P.Ibdry q s, P.Yab q s w g =
      ∑ g0 ∈ strip, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    rw [hIb, Finset.sum_product]
  have hper : ∀ g0 ∈ strip, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0
    have hg0A : g0 ∈ A := (Finset.mem_filter.1 hg0).1
    by_cases h : g0 ∈ A'
    · rw [if_pos h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      exact hcol q s hs w hw g0 hg0A hq' hgcd
    · rw [if_neg h]
      have h1 := htriv q s hs w hw g0 hg0A
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  have hs1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs1
  have hite : ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q) ≤
      ((A \ A').card : ℝ) * (2 * K / q) := by
    have h0 : 0 ≤ 2 * K / q := by positivity
    calc ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q)
        ≤ ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g0 _ _ => by split_ifs <;> simp [h0])
      _ = ∑ g0 ∈ A \ A', (if g0 ∈ A' then 0 else 2 * K / q) +
          ∑ g0 ∈ A', (if g0 ∈ A' then 0 else 2 * K / q) := (Finset.sum_sdiff hA'sub).symm
      _ = ((A \ A').card : ℝ) * (2 * K / q) := by
          rw [Finset.sum_eq_zero (fun x hx => if_pos hx), add_zero,
            Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_sdiff.1 hx).2),
            Finset.sum_const, nsmul_eq_mul]
  -- the bad `g₀`
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have hΛ : 10000 ≤ Lambda13 (P.N : ℝ) := by
    have := hL.lam; linarith
  have hexp : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * L13 P.N (-0.17) := by
    unfold L13
    rw [← exp_add]
    have h1 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
    have h2 : exp 3 * exp (-Lambda13 (P.N : ℝ)) ≤ exp (-0.19 * Lambda13 (P.N : ℝ) +
        -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    linarith
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have h2e : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * ν :=
    hexp.trans (mul_le_mul_of_nonneg_left hνlow hL190.le)
  -- assemble
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hsum, hI]
  have hAK : 0 ≤ (A.card : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK0
  have hqν : 0 ≤ ν / q := div_nonneg hν0 hq0.le
  have t1 : (strip.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) ≤
      (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) :=
    mul_le_mul_of_nonneg_right hstripR (by positivity)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤
      exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) :=
    mul_le_mul_of_nonneg_right hBd (by positivity)
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t3 : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) ≤
      (1 / 2) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by
    have e : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) =
        (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
    have e2 : (1 / 2 : ℝ) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) =
        ((1 / 2) * (L13 P.N (-0.19) * ν)) * ((A.card : ℝ) * (K / q)) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hAq
  have hM : 0 ≤ L13 P.N (-0.19) * A.card * (K * (ν / q)) := by positivity
  have e3 : (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) =
      (201 / 100) * (1 + 7 * ε) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  have e4 : 3 * L13 P.N (-0.19) * ((A.card : ℝ) * K) * (ν / q) =
      3 * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  rw [e4]
  rw [e3] at t1
  have h6 := mul_le_mul_of_nonneg_right hε1 hM
  linarith [hs1, hite, t1, t2, t3, h6]

open Classical in
/-- **Total mass of `ρ_{w'}`** over `I`: `∑_{g ∈ I} ρ_{a',b'}(g) ≤ (1 + 8e^{−27(ln ln N)²}) |I| ν'/q₀`
(sharp column bound on the good `g₀`, `col_trivial_gen` on the `≤ e^{−Λ}|I^{(s₀)}|` bad ones). -/
theorem rho_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ g ∈ P.subBlock s, P.Rho q s w g ≤
        (1 + 8 * exp (-27 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w / q) := by
  classical
  have H := ((((fibre_good_g0_tiny hC).and (col_upper_sharp hC)).and (mu_step_nu hC)).and
    Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨hgood, hcol⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  -- `b ≠ 0 mod q`
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  have hsum : ∑ g ∈ P.subBlock s, P.Rho q s w g =
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Rho q s w (g0, g1) := by
    unfold Params.subBlock; rw [Finset.sum_product]
  have hper : ∀ g0 ∈ A, ∑ g1 ∈ B1, P.Rho q s w (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0A
    by_cases h : g0 ∈ A'
    · rw [if_pos h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      calc ∑ g1 ∈ B1, P.Rho q s w (g0, g1) = ∑ g1 ∈ B1, P.Yab q s w (g0, g1) :=
            Finset.sum_congr rfl fun g1 _ => Params.Rho_eq_Yab hqp s hb (g0, g1) hq'
        _ ≤ _ := hcol q s hs w hw g0 hg0A hq' hgcd
    · rw [if_neg h]
      have h1 := col_trivial_gen hP hL hs hw g0 (fun g1 => P.Rho q s w (g0, g1))
        (fun g1 => Params.Rho_le_one hP hL hs hw _) (fun g1 => P.Rho_nonneg q s w _)
        (fun g1 hn => by unfold Params.Rho; rw [if_neg hn])
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  rw [hsum]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hite : ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) =
      ((A \ A').card : ℝ) * (2 * K / q) := by
    rw [← Finset.sum_sdiff hA'sub,
      Finset.sum_eq_zero (s := A') (fun x hx => if_pos hx), add_zero,
      Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_sdiff.1 hx).2),
      Finset.sum_const, nsmul_eq_mul]
  rw [hite]
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have hL170 : 0 ≤ L13 P.N (-0.17) := by unfold L13; positivity
  have h2e : 2 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * ν := by
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2 : exp 1 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * L13 P.N (-0.17) := by
      unfold L13
      rw [hε, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog), (show (105 : ℝ) ≤ P.llN from hL.loglog)])
    have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    have h4 := mul_le_mul_of_nonneg_left hνlow hε0.le
    linarith
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hI]
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := by
    calc ((A \ A').card : ℝ) * (2 * K / q) ≤
          (exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ)) * (2 * K / q) :=
          mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
      _ ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := mul_le_mul_of_nonneg_right h2e hAq
  have e3 : (1 + 8 * ε) * ((A.card : ℝ) * K) * (ν / q) =
      (A.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) + (ε * ν) * ((A.card : ℝ) * (K / q)) := by ring
  rw [e3]
  linarith
namespace Params

variable {P : Params}

/-- Every element of `I^{(s)}` is below `blockStart (s+1)`. -/
theorem block_lt_of_mem {s x : ℕ} (hx : x ∈ P.block s) : x < P.blockStart (s + 1) := by
  have hn := P.nG_pos
  unfold block at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨h1, h2⟩ := blockIdx_eq hx.1 hx.2
  have hG := (Finset.mem_Icc.1 hx.1).1
  unfold blockStart
  set k1 := ((s + 1) * (P.G + 1) + P.nG - 1) / P.nG with hk1
  have hdm := Nat.div_add_mod ((s + 1) * (P.G + 1) + P.nG - 1) P.nG
  have hml := Nat.mod_lt ((s + 1) * (P.G + 1) + P.nG - 1) hn
  rw [← hk1] at hdm
  have hge : (s + 1) * (P.G + 1) ≤ k1 * P.nG := by rw [mul_comm k1]; omega
  have hxk : x - P.G < k1 := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_right P.nG hc
    omega
  omega

end Params

open Classical in
/-- Generic class count: a `[0,1]`-valued function supported on the valid `g₁` sums over a set of
diameter `≤ Dd` to at most `Dd/q₀ + 1`. -/
theorem col_class_gen {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1) (hF0 : ∀ g1, 0 ≤ F g1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0)
    (Bset : Finset ℕ) (Dd : ℕ) (hdiam : ∀ x ∈ Bset, ∀ y ∈ Bset, y ≤ x → x - y ≤ Dd) :
    ∑ g1 ∈ Bset, F g1 ≤ (Dd : ℝ) / q + 1 := by
  classical
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := Bset.filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ Bset, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ Bset.filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hVc : V.card ≤ Dd / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have h1 : ∑ g1 ∈ V, F g1 ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V F 1 (fun g1 _ => hF1 g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ ((Dd / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : ((Dd / q : ℕ) : ℝ) ≤ (Dd : ℝ) / q := Nat.cast_div_le
    rw [hsumV]
    linarith

open Classical in
/-- `2 E T_min + 1 ≤ L_G` (so the boundary shifts fit in a block). -/
theorem ET_lt_LG {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) : 2 * (P.Efun q * P.Tmin q) + 1 ≤ P.LG := by
  have h := ET_le_d hP hL hs
  have hlam := hL.lam
  have hx : L13 P.N (-0.19) ≤ 1 / 200 := by
    unfold L13
    exact exp_le_inv_200 (by linarith only [hlam])
  have hd0 : (0 : ℝ) ≤ P.LG := Nat.cast_nonneg _
  have h2 : (201 / 100 : ℝ) * L13 P.N (-0.19) * P.LG ≤ P.LG := by
    have := mul_le_mul_of_nonneg_right hx hd0
    nlinarith
  push_cast at h
  have h3 : ((2 * (P.Efun q * P.Tmin q) + 1 : ℕ) : ℝ) ≤ (P.LG : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

open Classical in
set_option maxHeartbeats 1000000 in
/-- **L4.3 depth-3 leaf (interior fibres, `D ≥ D_min`)** (PDF p. 33):
Lemma 3.5(4)(a) and (3) along each interior fibre give
`E_I[1_{I∖I_bdry} Y_{a₁}Y_{a₂}] ≤ (1 + O(e^{−27(ln ln N)²}))ν_{a₁}ν_{a₂}/q₀`.
Proof: `Y_{a₁}Y_{a₂} ≤ f·ρ` with `ρ = w̃'(z₂)1[q ∣ a₂g₁ − b₂g₀]` invariant along `(a₂, b₂)`; shift
averaging (`pair_shift`) along the line bounds `∑ ρ f` by the progression sums of `f` (`pair_AP`,
i.e. `ap_window_sharp` with modulus `D`) times `∑ ρ` over two slightly overlapping halves of `I`
(`rho_total`, plus a class count for the overlap). -/
theorem far_pair (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      P.Dmin q ≤ pairD q w w' →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
        (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          (P.nuB q s w * P.nuB q s w' / q) := by
  classical
  have H := ((pair_AP hC).and (rho_total hC)).and ((mu_step_nu hC).and Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨hAP, hrho⟩, hnu, hL⟩ := hH
  intro q s hs w hw w' hw' hne hcr hDm
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  -- integer facts on `w'`
  have hEz : ((P.Efun q : ℕ) : ℝ) = (P.Efun q : ℝ) := rfl
  have hw1p : 0 ≤ w'.1 := by
    have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2p : 0 ≤ w'.2 := by
    have : (0 : ℝ) ≤ (w'.2 : ℝ) := by linarith
    exact_mod_cast this
  have hw1E : w'.1 ≤ (P.Efun q : ℤ) := by exact_mod_cast ha2'
  have hw2E : w'.2 ≤ (P.Efun q : ℤ) := by
    have : (w'.2 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  have hw1q : w'.1 < (q : ℤ) := by
    have : (w'.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hw1pos : 0 < w'.1 := by
    have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hqa' : ¬ (q : ℤ) ∣ w'.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hw1q)
  -- validity for `w'` implies validity for `w`
  have hvalid : ∀ g0 g1 : ℤ, (q : ℤ) ∣ w'.1 * g1 - w'.2 * g0 → (q : ℤ) ∣ w.1 * g1 - w.2 * g0 := by
    intro g0 g1 hv
    have e : w'.1 * (w.1 * g1 - w.2 * g0) =
        w.1 * (w'.1 * g1 - w'.2 * g0) + g0 * (w.1 * w'.2 - w.2 * w'.1) := by ring
    have hd : (q : ℤ) ∣ w'.1 * (w.1 * g1 - w.2 * g0) := by
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hcr _)
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd hd with h | h
    · exact absurd h hqa'
    · exact h
  -- the shift data
  set ET : ℕ := P.Efun q * P.Tmin q with hET
  have hETd : 2 * ET + 1 ≤ P.LG := ET_lt_LG hP hL hs0
  set R : ℕ := P.Tmin q / 2 with hR
  set T : ℕ := 2 * R + 1 with hTdef
  have hTpos : 0 < T := by omega
  have hTmin : ∀ t : ℕ, t < T → t ≤ P.Tmin q := by intro t ht; omega
  have hshift : ∀ t : ℕ, t < T → ((t : ℤ) * w'.1 ≤ ET ∧ (t : ℤ) * w'.2 ≤ ET) := by
    intro t ht
    have h1 : (t : ℤ) ≤ P.Tmin q := by exact_mod_cast hTmin t ht
    have hET' : (ET : ℤ) = (P.Efun q : ℤ) * (P.Tmin q : ℤ) := by rw [hET]; push_cast; ring
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have hE0' : (0 : ℤ) ≤ (P.Efun q : ℤ) := Nat.cast_nonneg _
    constructor
    · rw [hET']; nlinarith
    · rw [hET']; nlinarith
  -- block endpoints
  set st1 := P.blockStart s.1 with hst1
  set st1' := P.blockStart (s.1 + 1) with hst1'
  set st2 := P.blockStart s.2 with hst2
  set st2' := P.blockStart (s.2 + 1) with hst2'
  have hgap1 : st1 + P.LG ≤ st1' := Params.blockStart_succ_ge (P := P) s.1
  have hgap2 : st2 + P.LG ≤ st2' := Params.blockStart_succ_ge (P := P) s.2
  set mid : ℕ := (st2 + st2') / 2 with hmid
  -- the cast
  set ι : ℕ × ℕ → ℤ × ℤ := fun g => ((g.1 : ℤ), (g.2 : ℤ)) with hι
  have hιinj : Function.Injective ι := by
    intro a b h
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  set Iz := (P.subBlock s).image ι with hIz
  have hIz_mem : ∀ h : ℤ × ℤ, (st1 : ℤ) ≤ h.1 → h.1 < st1' → (st2 : ℤ) ≤ h.2 → h.2 < st2' →
      h ∈ Iz := by
    intro h h1 h2 h3 h4
    have n1 : 0 ≤ h.1 := le_trans (Int.natCast_nonneg _) h1
    have n2 : 0 ≤ h.2 := le_trans (Int.natCast_nonneg _) h3
    refine Finset.mem_image.2 ⟨(h.1.toNat, h.2.toNat), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨Params.block_mem_of_between hs1 (by omega) (by omega),
         Params.block_mem_of_between hs2 (by omega) (by omega)⟩
    · simp only [hι]
      exact Prod.ext (Int.toNat_of_nonneg n1) (Int.toNat_of_nonneg n2)
  have hIz_bd : ∀ h ∈ Iz, (st1 : ℤ) ≤ h.1 ∧ h.1 < st1' ∧ (st2 : ℤ) ≤ h.2 ∧ h.2 < st2' := by
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a2 := Params.block_lt_of_mem hg1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    simp only [hι]
    refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩
  -- the functions along the line
  obtain ⟨fz, hfz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      (wt (P.tbar q s w).2 (P.tbar q s w).1 ((w.1 * h.2 - w.2 * h.1) / q) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρz, hρz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      if (q : ℤ) ∣ w'.1 * h.2 - w'.2 * h.1 then
        (wt (P.tbar q s w').2 (P.tbar q s w').1 ((w'.1 * h.2 - w'.2 * h.1) / q) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfz0 : ∀ h, 0 ≤ fz h := fun h => by
    rw [hfz]; exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hρ0 : ∀ h, 0 ≤ ρz h := by
    intro h; rw [hρz]
    split_ifs
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
    · exact le_rfl
  have hYf : ∀ g : ℕ × ℕ, P.Yab q s w g ≤ fz (ι g) := by
    intro g
    rw [hfz]
    unfold Params.Yab
    split_ifs with h
    · exact le_of_eq rfl
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hRhoρ : ∀ g : ℕ × ℕ, P.Rho q s w' g = ρz (ι g) := by
    intro g; rw [hρz]; unfold Params.Rho; rfl
  have hYρ : ∀ g : ℕ × ℕ, P.Yab q s w' g ≤ ρz (ι g) := fun g =>
    (P.Yab_le_Rho q s w' g).trans (le_of_eq (hRhoρ g))
  -- step 1
  set S0 := P.subBlock s \ P.Ibdry q s with hS0
  set S := S0.image ι with hSdef
  have hstep1 : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤ ∑ h ∈ S, ρz h * fz h := by
    calc ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g
        ≤ ∑ g ∈ S0, ρz (ι g) * fz (ι g) := by
          refine Finset.sum_le_sum fun g _ => ?_
          calc P.Yab q s w g * P.Yab q s w' g = P.Yab q s w' g * P.Yab q s w g := mul_comm _ _
            _ ≤ ρz (ι g) * fz (ι g) :=
              mul_le_mul (hYρ g) (hYf g) (Params.Yab_mem hP hL hs0 hw g).1 (hρ0 _)
      _ = ∑ h ∈ S, ρz h * fz h := (Finset.sum_image (f := fun h => ρz h * fz h) (fun x _ y _ h => hιinj h)).symm
  -- the data for `pair_shift`
  set v : ℤ × ℤ := (w'.1, w'.2) with hv
  have hρm : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h - t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h - t • v).2 - w'.2 * (h - t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hρp : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h + t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h + t • v).2 - w'.2 * (h + t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hmidET : mid + ET + 1 ≤ st2' := by omega
  have hmidlow : st2 + ET ≤ mid := by omega
  set Slow := S.filter (fun h => h.2 < (mid : ℤ)) with hSlow
  set Shigh := S.filter (fun h => (mid : ℤ) ≤ h.2) with hShigh
  set Elow := Iz.filter (fun h => h.2 < (mid : ℤ) + ET) with hElow
  set Ehigh := Iz.filter (fun h => (mid : ℤ) - ET ≤ h.2) with hEhigh
  have hSsub : S ⊆ Slow ∪ Shigh := by
    intro h hh
    by_cases hc : h.2 < (mid : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, not_lt.1 hc⟩)
  -- data of a point of `S0`
  have hS0data : ∀ g0 ∈ S0, g0 ∈ P.subBlock s ∧ st1 + ET ≤ g0.1 ∧ g0.1 + ET < st1' ∧
      st1 ≤ g0.1 ∧ st2 ≤ g0.2 ∧ g0.2 < st2' := by
    intro g0 hg0
    obtain ⟨hsb, hnb⟩ := Finset.mem_sdiff.1 hg0
    have hnb' : ¬ (g0.1 < st1 + ET ∨ st1' ≤ g0.1 + ET) := fun h =>
      hnb (Finset.mem_filter.2 ⟨hsb, h⟩)
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hsb
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    push_neg at hnb'
    exact ⟨hsb, hnb'.1, hnb'.2, a1, a3, a4⟩
  have hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (g0.2 : ℤ) < mid := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 + t • v).1 = (g0.1 : ℤ) + t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 + t • v).2 = (g0.2 : ℤ) + t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  have hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (mid : ℤ) ≤ g0.2 := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 - t • v).1 = (g0.1 : ℤ) - t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 - t • v).2 = (g0.2 : ℤ) - t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  -- the line sums (from `pair_AP`)
  have hfm : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' - t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' - t • v).2 - w.2 * (ι g' - t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  have hfp : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' + t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' + t • v).2 - w.2 * (ι g' + t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  set C : ℝ := 1 + 4 * exp (-27 * P.llN ^ 2) with hC'
  set ν : ℝ := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hε0 : 0 < exp (-27 * P.llN ^ 2) := exp_pos _
  have hC0 : 0 ≤ C := by rw [hC']; positivity
  have hpt : ∀ h ∈ Elow ∪ Ehigh, ∃ g' ∈ P.subBlock s, h = ι g' := by
    intro h hh
    have : h ∈ Iz := by
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 this
    exact ⟨g', hg', rfl⟩
  have hAPlow : ∀ h ∈ Elow, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h - t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_left _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, if_neg hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP q s hs0 w hw w' hw' hcr hDm 1 (Or.inl rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' - t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfm g' t
      _ ≤ _ := h1
  have hAPhigh : ∀ h ∈ Ehigh, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h + t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_right _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, if_neg hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP q s hs0 w hw w' hw' hcr hDm (-1) (Or.inr rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' + t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfp g' t
      _ ≤ _ := h1
  have hmain := pair_shift S Slow Shigh Elow Ehigh v T hTpos ρz fz hρm hρp hρ0 hfz0 hSsub hlow
    hhigh C ν hC0 hν0 hAPlow hAPhigh
  -- the two halves
  have hunion : Elow ∪ Ehigh = Iz := by
    ext h
    constructor
    · intro hh
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    · intro hh
      by_cases hc : h.2 < (mid : ℤ) + ET
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, ?_⟩)
        have : (0 : ℤ) ≤ ET := Nat.cast_nonneg _
        omega
  have hsplit : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h =
      ∑ h ∈ Iz, ρz h + ∑ h ∈ Elow ∩ Ehigh, ρz h := by
    have := Finset.sum_union_inter (s₁ := Elow) (s₂ := Ehigh) (f := ρz)
    rw [hunion] at this
    linarith
  have hIzsum : ∑ h ∈ Iz, ρz h = ∑ g ∈ P.subBlock s, P.Rho q s w' g := by
    rw [hIz, Finset.sum_image (fun x _ y _ h => hιinj h)]
    exact Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
  set Wg := (P.subBlock s).filter
    (fun g : ℕ × ℕ => (mid : ℤ) - ET ≤ g.2 ∧ (g.2 : ℤ) < mid + ET) with hWg
  have hinter : Elow ∩ Ehigh = Wg.image ι := by
    ext h
    constructor
    · intro hh
      obtain ⟨hi1, hc2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).1
      obtain ⟨-, hc1⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).2
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hi1
      exact Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hc1, hc2⟩, rfl⟩
    · intro hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨hg1, c1, c2⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c1⟩⟩
  set Bw := (P.block s.2).filter (fun g1 : ℕ => (mid : ℤ) - ET ≤ g1 ∧ (g1 : ℤ) < mid + ET) with hBw
  have hWgprod : Wg = P.block s.1 ×ˢ Bw := by
    ext g
    constructor
    · intro hg
      obtain ⟨hsb, c1, c2⟩ := Finset.mem_filter.1 hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hsb
      exact Finset.mem_product.2 ⟨a, Finset.mem_filter.2 ⟨b, c1, c2⟩⟩
    · intro hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hg
      obtain ⟨b', c1, c2⟩ := Finset.mem_filter.1 b
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, b'⟩, c1, c2⟩
  have hoverlap : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤
      ((P.block s.1).card : ℝ) * (((2 * ET : ℕ) : ℝ) / q + 1) := by
    rw [hinter, Finset.sum_image (fun x _ y _ h => hιinj h)]
    have e : ∑ g ∈ Wg, ρz (ι g) = ∑ g ∈ Wg, P.Rho q s w' g :=
      Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
    rw [e, hWgprod, Finset.sum_product]
    calc ∑ g0 ∈ P.block s.1, ∑ g1 ∈ Bw, P.Rho q s w' (g0, g1)
        ≤ ∑ _g0 ∈ P.block s.1, (((2 * ET : ℕ) : ℝ) / q + 1) := by
          refine Finset.sum_le_sum fun g0 _ => ?_
          refine col_class_gen hP hL hs0 hw' g0 (fun g1 => P.Rho q s w' (g0, g1))
            (fun g1 => Params.Rho_le_one hP hL hs0 hw' _) (fun g1 => P.Rho_nonneg q s w' _)
            (fun g1 hn => ?_) Bw (2 * ET) ?_
          · show P.Rho q s w' (g0, g1) = 0
            unfold Params.Rho
            exact if_neg hn
          · intro x hx y hy hxy
            obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
            obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.1 hy
            omega
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- numerics
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  set ν' : ℝ := P.nuB q s w' with hν'
  have hν'0 : 0 ≤ ν' := P.nuB_nonneg q s w'
  have hν'low : L13 P.N (-0.17) ≤ ν' := hnu q s hs0 w' hw'
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hdK : (P.LG : ℝ) ≤ K := by rw [hK]; exact_mod_cast P.block_card_ge hs2
  have hETR : 2 * (ET : ℝ) ≤ (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := by
    have h := ET_le_d hP hL hs0
    rw [← hET] at h
    linarith
  have hlam := hL.lam
  have hL190pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hL170pos : 0 < L13 P.N (-0.17) := by unfold L13; positivity
  have hf1 : 5 * L13 P.N (-0.19) ≤ ε * L13 P.N (-0.17) := by
    unfold L13
    rw [hε, ← exp_add]
    have h1 : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp 5 ≤
        exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog)])
    have h2 : (6 : ℝ) ≤ exp 5 := by have := add_one_le_exp (5 : ℝ); linarith
    have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
    linarith [exp_pos (-0.19 * Lambda13 (P.N : ℝ))]
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hf2 : 2 ≤ ε * L13 P.N (-0.17) * ((q : ℝ) * q) := by
    have h1 : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤
        ε * L13 P.N (-0.17) * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e (mul_nonneg hε0.le hL170pos.le)
    have h2 : exp 1 ≤ ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
      have hx : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) =
          exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40)) := by
        unfold L13; rw [hε, exp_add, exp_add]
      rw [hx]; exact exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog)])
    have h3 := add_one_le_exp (1 : ℝ)
    linarith
  have hqd3 : (q : ℝ) * q * q ≤ (P.LG : ℝ) := by
    have : q * q * q ≤ P.LG :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
        (le_trans (le_of_eq (by ring)) (Params.Q0_cube_le hP hL))
    exact_mod_cast this
  have hover : 2 * (ET : ℝ) + q ≤ ε * K * ν' := by
    have hLd : (0 : ℝ) ≤ (P.LG : ℝ) := Nat.cast_nonneg _
    have h1 : ε * L13 P.N (-0.17) * (P.LG : ℝ) ≤ ε * K * ν' := by
      have a1 := mul_le_mul hdK hν'low hL170pos.le hK0
      have a2 := mul_le_mul_of_nonneg_left a1 hε0.le
      linarith
    have h2 : (q : ℝ) ≤ ε * L13 P.N (-0.17) * (P.LG : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hqd3 (mul_nonneg hε0.le hL170pos.le)
      have h4 := mul_le_mul_of_nonneg_right hf2 hq0.le
      linarith
    have h3 : (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) ≤
        (ε * L13 P.N (-0.17) / 2) * (P.LG : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (201 / 100) * L13 P.N (-0.19) ≤
        ε * L13 P.N (-0.17) / 2 by linarith) hLd
      exact this
    linarith
  -- assembling
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  have hIq : 0 < (P.subBlock s).card := by
    obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs0
    exact Finset.card_pos.2 ⟨g', hgs⟩
  have hAr : (0 : ℝ) ≤ (P.block s.1).card := Nat.cast_nonneg _
  have hrho' : ∑ h ∈ Iz, ρz h ≤ (1 + 8 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hIzsum]; exact hrho q s hs0 w' hw'
  have hov2 : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤ ε * (P.subBlock s).card * (ν' / q) := by
    refine hoverlap.trans ?_
    have e1 : ((2 * ET : ℕ) : ℝ) = 2 * (ET : ℝ) := by push_cast; ring
    rw [e1, hI]
    have e2 : 2 * (ET : ℝ) / q + 1 = (2 * (ET : ℝ) + q) / q := by field_simp
    rw [e2]
    have e3 : ε * ((P.block s.1).card * K) * (ν' / q) =
        (P.block s.1).card * (ε * K * ν' / q) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hover hq0.le) hAr
  have hR : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h ≤
      (1 + 9 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hsplit]; nlinarith [hrho', hov2]
  have hSfin : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤
      C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) := by
    refine hstep1.trans (hmain.trans ?_)
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg hC0 hν0)
  refine hSfin.trans ?_
  have hIr : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hX : 0 ≤ ν * ((P.subBlock s).card * (ν' / q)) :=
    mul_nonneg hν0 (mul_nonneg hIr (div_nonneg hν'0 hq0.le))
  have hcoef : (1 + 4 * ε) * (1 + 9 * ε) ≤ 1 + exp (-26 * P.llN ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hε1 hε0.le
    linarith only [h1, hε26, hε0, exp_pos (-26 * P.llN ^ 2)]
  have e5 : C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) =
      ((1 + 4 * ε) * (1 + 9 * ε)) * (ν * ((P.subBlock s).card * (ν' / q))) := by
    rw [hC']; ring
  have e6 : (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card * (ν * ν' / q) =
      (1 + exp (-26 * P.llN ^ 2)) * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  rw [e5, e6]
  exact mul_le_mul_of_nonneg_right hcoef hX

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Short interior fibre, one line** (the per-point input of `small_pair`): for `(a,b) ≠ (a',b') ∈ B*`
on one lattice with `D = |ab' − a'b|/q₀ < D_min`, and a valid `g ∈ I`, the `w̃`-sum of `z_{a,b}` along
`T = 2⌊T_min/2⌋+1` points `g − t σ (a', b')` is `≤ 2·20√u·3·(9 ln y)² T ν_{a,b}`: Lemma 3.5(4)(b)
with `u' = 2` and modulus `D`, `H = 2D⌊T_min/2⌋`, `6Dz₀/H = 3z₀/⌊T_min/2⌋ ≤ (y/2)³`, and the
continuity of `ν`. -/
theorem pair_AP_small (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      w' ≠ w → pairD q w w' < P.Dmin q → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        (2 * (20 * Real.sqrt ((P.tbar q s w).1 : ℕ) * 3 * (9 * Real.log ((P.tbar q s w).2 : ℕ)) ^ 2)) *
          ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuB q s w := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4b hC.brunTitchmarsh hC.pnt
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw w' hw' hcr hne hDm σ hσ g hg hv => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hap := h1 P hP (le_trans (le_max_left _ _) hN)
  have hcont := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  obtain ⟨hT, hBX, hXN, hzlow, hzup, hnd⟩ := zbar_facts hP hL hs hwB
  -- constants
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hBl1, hBl2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hE1', hE2', -⟩ := Params.E_log hP hL hBq hq2
  have hqtop : P.Q0 < 2 * q := by
    obtain ⟨-, hadm, -, -⟩ := hs
    simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
    omega
  obtain ⟨-, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  -- the cross determinant
  obtain ⟨δ, hδ⟩ := hcr
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hpD : pairD q w w' = |(δ : ℝ)| := by
    unfold pairD
    rw [hδ]; push_cast
    rw [abs_mul, abs_of_pos hq0]
    field_simp
  have hDne : δ ≠ 0 := by
    intro h0
    apply hne
    have hc0 : w.1 * w'.2 - w.2 * w'.1 = 0 := by rw [hδ, h0]; ring
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 hw).2.1
    have hg2 : Int.gcd w'.1 w'.2 = 1 := (Finset.mem_filter.1 hw').2.1
    have hcop1 : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 hg1
    have hcop2 : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 hg2
    have n1 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    have n2 : 0 ≤ w'.1 := by
      have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
      exact_mod_cast this
    have p2' : 0 < w'.1 := by
      have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
      exact_mod_cast this
    have hd1 : w.1 ∣ w'.1 := by
      have : w.1 ∣ w'.1 * w.2 := ⟨w'.2, by linarith⟩
      exact hcop1.dvd_of_dvd_mul_right this
    have hd2 : w'.1 ∣ w.1 := by
      have : w'.1 ∣ w.1 * w'.2 := ⟨w.2, by linarith⟩
      exact hcop2.dvd_of_dvd_mul_right this
    have hae : w.1 = w'.1 := Int.dvd_antisymm n1 n2 hd1 hd2
    have hbe : w.2 = w'.2 := by
      have : w'.1 * w.2 = w'.1 * w'.2 := by
        have h := hc0
        rw [hae] at h
        linarith
      exact mul_left_cancel₀ p2'.ne' this
    exact Prod.ext hae.symm hbe.symm
  set D : ℕ := δ.natAbs with hDdef
  have hDr : (D : ℝ) = |(δ : ℝ)| := by
    rw [hDdef, Nat.cast_natAbs, Int.cast_abs]
  have hDpos : 0 < D := Int.natAbs_pos.2 hDne
  have hDposr : (0 : ℝ) < D := by exact_mod_cast hDpos
  -- `D ≤ E²/(4q)`
  have hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
    have e1 : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = q * δ := by rw [hδ]; push_cast; ring
    push_cast at e1
    have p1 : (w.1 : ℝ) * w'.2 ≤ (P.Efun q : ℝ) * (P.Efun q / 4) :=
      mul_le_mul ha2 hb2' (by linarith) (by linarith)
    have p2 : (w.2 : ℝ) * w'.1 ≤ (P.Efun q / 4 : ℝ) * (P.Efun q) :=
      mul_le_mul hb2 ha2' (by linarith) (by linarith)
    have p3 : 0 ≤ (w.1 : ℝ) * w'.2 := mul_nonneg (by linarith) (by linarith)
    have p4 : 0 ≤ (w.2 : ℝ) * w'.1 := mul_nonneg (by linarith) (by linarith)
    have : |(q : ℝ) * δ| ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
      rw [← e1, abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hq0] at this
    rw [hDr]; linarith
  -- sizes of the block and of `q`
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  set d := (P.G + 1) / P.nG with hd
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 1 ≤ P.G := by
      have h1 : 2 ≤ q * q * q :=
        le_trans hqp.two_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hqp.pos hqp.pos))
      have h2 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      omega
    exact_mod_cast this
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have hdup : (d : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : (d : ℝ) * exp (30 * P.llN ^ 2) ≤ P.G + 1 :=
      le_trans (mul_le_mul_of_nonneg_left hnGa (Nat.cast_nonneg _)) hdr
    have e : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by rw [← exp_add]; norm_num
    have h2 : (d : ℝ) ≤ (P.G + 1) * exp (-30 * P.llN ^ 2) := by
      have e2 : exp (-30 * P.llN ^ 2) * ((d : ℝ) * exp (30 * P.llN ^ 2)) = d := by
        rw [mul_left_comm, e, mul_one]
      have := mul_le_mul_of_nonneg_left h1 (exp_pos (-30 * P.llN ^ 2)).le
      rw [e2] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (show (P.G : ℝ) + 1 ≤ 2 * P.G by linarith)
      (exp_pos (-30 * P.llN ^ 2)).le]
  -- numerics with large exponents
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have hexp1 : ∀ x : ℝ, 1000 ≤ x → 1000 ≤ exp x := fun x hx => by
    linarith [add_one_le_exp x]
  have he30 : exp (-30 * P.llN ^ 2) ≤ e29 / 512 := by
    have h : exp (-30 * P.llN ^ 2) * 512 ≤ e29 := by
      have h2 : (512 : ℝ) ≤ exp (P.llN ^ 2) := by
        have := add_one_le_exp (P.llN ^ 2); linarith
      have e : exp (-30 * P.llN ^ 2) * exp (P.llN ^ 2) = e29 := by
        rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-30 * P.llN ^ 2)).le
      linarith
    linarith
  have hL190 : L13 P.N (-0.19) ≤ e29 / 64 := by
    unfold L13
    have h : exp (-0.19 * Lambda13 (P.N : ℝ)) * 64 ≤ e29 := by
      have h2 : (64 : ℝ) ≤ exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) := by
        have := add_one_le_exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ))
        nlinarith [sq_nonneg P.llN]
      have e : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) =
          e29 := by rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
      linarith
    linarith
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have hL2 : 12 * (P.nG : ℝ) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) := by
    unfold L13
    have h1 : exp 11 * exp (30 * P.llN ^ 2 + 1) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤
        exp (-35 * P.llN ^ 2) * exp (-0.19 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith [sq_nonneg P.llN])
    have h2 : (12 : ℝ) ≤ exp 11 := by have := add_one_le_exp (11 : ℝ); linarith
    have h3 := mul_le_mul h2 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    linarith
  -- `X = E G / q`
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hzlow' : X / 4 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    have : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
    linarith
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * d := by
    have h1 : (P.G : ℝ) + 1 < P.nG * (d + 1) := by
      have : P.G + 1 < P.nG * (d + 1) := Nat.lt_mul_div_succ _ P.nG_pos
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ d := by
      have : 1 ≤ d := by
        have h1' : 1 ≤ q * q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
    nlinarith
  set Xd : ℝ := (P.Efun q : ℝ) * d / q with hXd
  have hXXd : X ≤ 2 * P.nG * Xd := by
    have : X = (P.Efun q : ℝ) * P.G / q := rfl
    rw [this, hXd]
    have h := mul_le_mul_of_nonneg_left hGnd hEpos.le
    rw [div_le_iff₀ hq0]
    have e : 2 * (P.nG : ℝ) * ((P.Efun q : ℝ) * d / q) * q = 2 * P.nG * ((P.Efun q : ℝ) * d) := by
      field_simp
    rw [e]; linarith only [h]
  have hzup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * X := by
    have : 2 * (P.Efun q : ℝ) * P.G / q = 2 * X := by rw [hX]; ring
    linarith
  -- `E ≤ e29 G / 1000`
  have hEG : 1000 * (P.Efun q : ℝ) ≤ e29 * P.G := by
    have h1 : exp 2001 ≤ exp (-29 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by linarith only [hlam2, ht105, sq_nonneg P.llN])
    have h2 : (2001 : ℝ) ≤ exp 2001 := by
      have := add_one_le_exp (2001 : ℝ); linarith
    rw [exp_add, ← he29] at h1
    have h3 : 2001 ≤ e29 * ((q : ℝ) * q) :=
      h2.trans (h1.trans (mul_le_mul_of_nonneg_left hq2e he29p.le))
    have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
      have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
      exact_mod_cast this
    have h4 : (q : ℝ) ≤ q * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      exact le_mul_of_one_le_left hq0.le this
    have h5 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h6 := mul_le_mul_of_nonneg_left hGq he29p.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
    have h8 := mul_le_mul_of_nonneg_left hG1 he29p.le
    linarith only [h5, h6, h7, h8]
  -- the point `g` and the value `z`
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  obtain ⟨z, hz⟩ := hv
  have hzr : (q : ℝ) * z = (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at this; linarith
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have hqzb : (q : ℝ) * zb = (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by
    rw [ezb]; field_simp
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d := by
    exact ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d := by
    exact ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hzz : |(z : ℝ) - zb| ≤ 2 * X * exp (-30 * P.llN ^ 2) := by
    have hq' : (q : ℝ) * ((z : ℝ) - zb) =
        (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) := by
      linarith
    have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
      mul_le_mul ha2 (by linarith [hg2r.2]) (by linarith [hg2r.1]) (by linarith)
    have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
      mul_le_mul (by linarith) (by linarith [hg1r.2]) (by linarith [hg1r.1]) (by linarith)
    have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
      mul_nonneg (by linarith) (by linarith [hg2r.1])
    have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
      mul_nonneg (by linarith) (by linarith [hg1r.1])
    have h5 : |(q : ℝ) * ((z : ℝ) - zb)| ≤ P.Efun q * d := by
      rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    rw [abs_mul, abs_of_pos hq0] at h5
    have h6 : (P.Efun q : ℝ) * d ≤ (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hdup hEpos.le
    have h7 : (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) =
        (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) := by
      rw [hX]; field_simp
    have : (q : ℝ) * |(z : ℝ) - zb| ≤ (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) := by
      rw [h7]; linarith
    exact le_of_mul_le_mul_left this hq0
  -- the progression
  set R := P.Tmin q / 2 with hR
  set δ' : ℤ := σ * δ with hδ'
  have hδ'abs : δ'.natAbs = D := by
    rw [hδ', Int.natAbs_mul]
    rcases hσ with h | h <;> simp [h, hDdef]
  have hTr1 : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q + 1 := by
    unfold Params.Tmin Params.LG
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hTr0 : L13 P.N (-0.19) * d / P.Efun q ≤ (P.Tmin q : ℝ) := by
    unfold Params.Tmin Params.LG
    exact Nat.le_ceil _
  have hd2G : (d : ℝ) ≤ 2 * P.G := by
    have : (d : ℝ) ≤ P.G + 1 := by
      have h1 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      exact_mod_cast h1
    linarith
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hRge : (P.Tmin q : ℝ) - 1 ≤ 2 * R := by
    have : P.Tmin q ≤ 2 * (P.Tmin q / 2) + 1 := by omega
    have h' : (P.Tmin q : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hEq' : (P.Efun q : ℝ) * P.G = X * q := by rw [hX]; field_simp
  -- `R D ≤ e29 X / 256`
  have hRD : (R : ℝ) * D ≤ e29 * X / 128 := by
    have h1 : (R : ℝ) * D * q ≤ (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) := by
      have := mul_le_mul hRle hDup (by positivity) (by positivity)
      calc (R : ℝ) * D * q = R * (D * q) := by ring
        _ ≤ _ := this
    have h2 : (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) ≤
        (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) := by
      have := mul_le_mul_of_nonneg_right hTr1 (show (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / 8 by positivity)
      linarith only [this]
    have h3 : (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) =
        L13 P.N (-0.19) * d * P.Efun q / 8 + (P.Efun q : ℝ) ^ 2 / 8 := by
      field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 8 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 8 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 8 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 8000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      nlinarith
    have h6 : (R : ℝ) * D * q ≤ e29 * X / 128 * q := by
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      nlinarith
    exact le_of_mul_le_mul_right h6 hq0
  -- the centre `z_c`
  set zcZ : ℤ := z - R * δ' with hzcZ
  have hzcR : ((zcZ : ℤ) : ℝ) = (z : ℝ) - R * (δ' : ℝ) := by rw [hzcZ]; push_cast; ring
  have hδ'D : |(δ' : ℝ)| = D := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hδ'abs]
  have hzcz : |((zcZ : ℤ) : ℝ) - z| ≤ R * D := by
    rw [hzcR]
    have : (z : ℝ) - R * δ' - z = -(R * δ') := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hR0, hδ'D]
  have hzcb : |((zcZ : ℤ) : ℝ) - zb| ≤ e29 * X / 64 := by
    have h1 := abs_sub_le (((zcZ : ℤ) : ℝ)) (z : ℝ) zb
    have h2 : 2 * X * exp (-30 * P.llN ^ 2) ≤ e29 * X / 256 := by
      linarith only [mul_le_mul_of_nonneg_left he30 hXpos.le]
    linarith only [h1, hzcz, hzz, hRD, h2, mul_pos he29p hXpos]
  have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
  obtain ⟨hzc1, hzc2⟩ := abs_le.1 hzcb
  have hzcpos : X / 8 ≤ ((zcZ : ℤ) : ℝ) := by
    linarith only [hzc1, hzlow', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzcup : ((zcZ : ℤ) : ℝ) ≤ 3 * X := by
    linarith only [hzc2, hzup', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzc0 : 0 ≤ zcZ := by
    have : (0 : ℝ) ≤ ((zcZ : ℤ) : ℝ) := by linarith only [hzcpos, hXpos]
    exact_mod_cast this
  set z0 : ℕ := zcZ.toNat with hz0
  have hz0Z : (z0 : ℤ) = zcZ := Int.toNat_of_nonneg hzc0
  have hz0R : (z0 : ℝ) = ((zcZ : ℤ) : ℝ) := by rw [← hz0Z]; simp
  have hz0pos : (0 : ℝ) < z0 := by rw [hz0R]; linarith only [hzcpos, hXpos]
  have hdist : |zb - z0| ≤ e29 * z0 := by
    rw [hz0R, abs_sub_comm]
    have : e29 * X / 64 ≤ e29 * ((zcZ : ℤ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hzcpos he29p.le, mul_pos he29p hXpos]
    linarith only [hzcb, this]
  -- the tuned pair
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  rw [← htb] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  set y := (P.tbar q s w).2 with hy
  set u := (P.tbar q s w).1 with hu
  have hU := hL.U
  have hAdm : P.Admissible y u := ⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩
  have hy1 : (1 : ℝ) ≤ y := by
    have : 1 ≤ y := le_trans (Nat.one_le_two_pow) hybd
    exact_mod_cast this
  have hu10 : (10 : ℝ) ≤ u := by exact_mod_cast hubd
  -- logarithmic condition at the centre
  have hlogc : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 := by
    have hzbX : X / 8 ≤ zb := by linarith only [hzlow', hXpos]
    have hz0X : X / 8 ≤ (z0 : ℝ) := by rw [hz0R]; exact hzcpos
    have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < X / 8) hzbX hz0X
    have h2 : |zb - (z0 : ℝ)| ≤ e29 * X / 64 := by rw [hz0R, abs_sub_comm]; exact hzcb
    have h3 : |zb - (z0 : ℝ)| / (X / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : e29 * X / 64 ≤ 1 / 2 * (X / 8) := by
        linarith only [mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
      linarith only [h2, this]
    have h4 : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤
        |4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb| + |Real.log zb - Real.log z0| := by
      have := abs_add_le (4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb)
        (Real.log zb - Real.log z0)
      have e : 4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb + (Real.log zb - Real.log z0) =
          4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0 := by ring
      rwa [e] at this
    linarith only [h4, hlog, h1, h3]
  -- `D` is small
  have hDN : D ≤ P.N := by
    have h1 : (D : ℝ) ≤ q := by
      have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
      have h8 := pow_le_pow_left₀ hEpos.le h7 2
      refine le_of_mul_le_mul_right ?_ hq0
      linarith only [hDup, h8, sq_nonneg (q : ℝ)]
    have h2 : D ≤ q := by exact_mod_cast h1
    exact h2.trans (hq2.trans Params.Q0_le_N)
  have hωD : (omega D : ℝ) ≤ 2 * Real.log P.N := omega_le_two_log hDpos hDN
  have hDexp : (D : ℝ) ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have hE2 : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      have h1 := pow_le_pow_left₀ hEpos.le hEle 2
      have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
          q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [sq, ← exp_add]
        have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2)
            = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
        rw [this, exp_add, exp_log hq0]
      linarith only [h1, h2]
    have h3 : (D : ℝ) * q ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      linarith only [hDup, hE2, mul_pos hq0 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4))]
    have h4 : (D : ℝ) * q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) * q := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 hq0
  have hqBe : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
    (exp_le_exp.2 hBl1).trans (le_of_eq (exp_log hB0))
  have hDy : (D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) := by
    refine hDexp.trans ?_
    calc exp (4 * Lambda13 (P.N : ℝ) + 4)
        ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * (0.99 * (3 / 10))) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 * (3 / 10) : ℝ) := by
          rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 * (3 / 10) : ℝ) :=
          Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul hB0.le] <;> norm_num
      _ ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
  have hgcd : (Nat.gcd z0 D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hDpos (Nat.gcd_dvd_right z0 D)) hDy
  have hyy0 : (0 : ℝ) < y := by linarith
  have hQAP : D ≤ QAP y u := by
    unfold QAP x1
    apply Nat.le_floor
    refine hDy.trans ?_
    have e : ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) =
        (y : ℝ) ^ ((u : ℝ) / 2 - 1 / 16) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hyy0.le,
        ← Real.rpow_add hyy0]
      congr 1; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hFb : ∀ f ∈ Fbad P.N y u, ¬ f ∣ D := by
    intro f hf hfd
    have hf1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hf).1).1
    have hfD : f ≤ D := Nat.le_of_dvd hDpos hfd
    have hDfl : D ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := by
      apply Nat.le_floor
      refine hDy.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    omega
  -- the window
  have hLq : 8 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
    have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
    exact_mod_cast this
  have hq1r : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hqqq : (8 : ℝ) ≤ (q : ℝ) * q * q := by
    have h2 : (4 : ℝ) ≤ q * q := by nlinarith only [hq1r]
    have := mul_le_mul h2 hq1r (by norm_num) (by positivity)
    linarith only [this]
  have hG2 : (q : ℝ) * q * q / 2 ≤ P.G := by linarith
  have hLG : 4 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * d := by
    have hqdr : (q : ℝ) * q * q ≤ d := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL19pos.le
    have h3 : 8 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL19pos.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    linarith only [h1, h4, h7, hq0]
  have hT4 : (4 : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q := by
    rw [le_div_iff₀ hEpos]; linarith only [hLG]
  have hTmin4 : (4 : ℝ) ≤ P.Tmin q := hT4.trans hTr0
  have hDT : (D : ℝ) * P.Tmin q ≤ e29 * X / 64 := by
    have h1 : (D : ℝ) * P.Tmin q * q ≤
        ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) := by
      have := mul_le_mul hDup hTr1 (Nat.cast_nonneg _) (by positivity)
      calc (D : ℝ) * P.Tmin q * q = (D * q) * P.Tmin q := by ring
        _ ≤ _ := this
    have h3 : ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) =
        L13 P.N (-0.19) * d * P.Efun q / 4 + (P.Efun q : ℝ) ^ 2 / 4 := by field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 4 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 4 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 4 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 4000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      linarith only [this]
    have h6 : (D : ℝ) * P.Tmin q * q ≤ e29 * X / 64 * q := by
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      have h7 : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEGX]
      linarith only [h1, h3, h4, h5, h7, mul_nonneg he29p.le (mul_nonneg hEpos.le hG0.le)]
    exact le_of_mul_le_mul_right h6 hq0
  have hTminN : 4 ≤ P.Tmin q := by exact_mod_cast hTmin4
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hHz : 2 * (D : ℝ) * R ≤ (z0 : ℝ) / 2 := by
    have h1 : 2 * (D : ℝ) * R ≤ D * P.Tmin q := by
      have := mul_le_mul_of_nonneg_left hRle hDposr.le
      linarith only [this]
    have h2 : (z0 : ℝ) ≥ X / 8 := by rw [hz0R]; exact hzcpos
    linarith only [h1, hDT, h2, mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hRT : (P.Tmin q : ℝ) / 4 ≤ R := by linarith only [hRge, hTmin4]
  -- `E²/q ≤ e^{4Λ+4}`
  have hE2q : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have h1 := pow_le_pow_left₀ hEpos.le hEle 2
    have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
        q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      rw [sq, ← exp_add]
      have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2)
          = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
      rw [this, exp_add, exp_log hq0]
    linarith
  have hy17 : exp (17 * Lambda13 (P.N : ℝ)) ≤ (y : ℝ) := by
    calc exp (17 * Lambda13 (P.N : ℝ)) ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * 0.99) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 : ℝ) := by rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ ≤ (y : ℝ) := hy3
  have hbigA : 72 * ((P.nG : ℝ) * exp (4 * Lambda13 (P.N : ℝ) + 4)) ≤
      (y : ℝ) * L13 P.N (-0.19) := by
    have h1 : (72 : ℝ) ≤ exp 100 := by have := add_one_le_exp (100 : ℝ); linarith
    have h2 : exp 100 * exp (30 * P.llN ^ 2 + 1) * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
        exp (17 * Lambda13 (P.N : ℝ)) * L13 P.N (-0.19) := by
      unfold L13
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by linarith only [sq_nonneg P.llN, hL.lam, (show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog), (show (105 : ℝ) ≤ P.llN from hL.loglog)])
    have h3 := mul_le_mul h1 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4)).le
    have h5 := mul_le_mul_of_nonneg_right hy17 hL19pos.le
    linarith only [h2, h4, h5]
  have h3z : 3 * (z0 : ℝ) ≤ y * R := by
    have hEE : (P.Efun q : ℝ) * R ≥ L13 P.N (-0.19) * d / 4 := by
      have h1 : L13 P.N (-0.19) * d ≤ P.Tmin q * P.Efun q := by
        have := mul_le_mul_of_nonneg_right hTr0 hEpos.le
        have e : L13 P.N (-0.19) * d / P.Efun q * P.Efun q = L13 P.N (-0.19) * d := by field_simp
        linarith only [this, e, hTr0]
      have := mul_le_mul_of_nonneg_left hRT hEpos.le
      linarith only [h1, this]
    have h2 : 3 * (z0 : ℝ) * P.Efun q ≤ y * R * P.Efun q := by
      have hz3 : (z0 : ℝ) ≤ 3 * X := by rw [hz0R]; exact hzcup
      have h4 : 3 * (z0 : ℝ) * P.Efun q ≤ 9 * X * P.Efun q := by
        have := mul_le_mul_of_nonneg_right hz3 hEpos.le
        linarith only [this]
      have h5 : 9 * X * P.Efun q ≤ 18 * P.nG * d * (P.Efun q ^ 2 / q) := by
        have hXE : X * P.Efun q = (P.Efun q : ℝ) ^ 2 * P.G / q := by rw [hX]; ring
        have : (P.Efun q : ℝ) ^ 2 * P.G / q ≤ 2 * P.nG * d * ((P.Efun q : ℝ) ^ 2 / q) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq0]
          have := mul_le_mul_of_nonneg_left hGnd (sq_nonneg (P.Efun q : ℝ))
          linarith only [this]
        linarith only [hXE, this]
      have h6 : (P.Efun q : ℝ) ^ 2 / q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [div_le_iff₀ hq0]; linarith only [hE2q]
      have h7 : 18 * (P.nG : ℝ) * d * ((P.Efun q : ℝ) ^ 2 / q) ≤
          18 * P.nG * d * exp (4 * Lambda13 (P.N : ℝ) + 4) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h8 : 18 * (P.nG : ℝ) * d * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
          y * (L13 P.N (-0.19) * d / 4) := by
        have := mul_le_mul_of_nonneg_right hbigA (Nat.cast_nonneg (α := ℝ) d)
        linarith only [this]
      have h9 : (y : ℝ) * (L13 P.N (-0.19) * d / 4) ≤ y * (R * P.Efun q) := by
        have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith only [hEE]) hy0
      linarith only [h4, h5, h7, h8, h9]
    exact le_of_mul_le_mul_right h2 hEpos
  have hy3' : (y : ℝ) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have hy100 : (2 : ℝ) ^ 100 ≤ y := by exact_mod_cast hybd
    have h8 : (8 : ℝ) ≤ y := le_trans (by norm_num) hy100
    have : (8 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith only [h8]
    have e : ((y : ℝ) / 2) ^ (2 + 1) = (y : ℝ) * ((y : ℝ) ^ 2 / 8) := by ring
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left this hy0
    rw [e]; linarith only [this]
  have h6c : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have e : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) = 3 * z0 / R := by
      field_simp; ring
    rw [e, div_le_iff₀ hRpos]
    have := mul_le_mul_of_nonneg_right hy3' hRpos.le
    linarith only [h3z, this]
  -- Lemma 3.5(4)(b)
  have hAP4 : AP4Hyp P y u z0 D := ⟨hAdm, hωD, hgcd, le_trans hlogc (by norm_num)⟩
  have hbk := hap y u z0 R D 2 hAP4 (by norm_num) (by omega) hR1
  have key : avgW y u z0 D R ≤ 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 * nu (z0 : ℝ) y u := hbk h6c hHz
  have hK4 : 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 = 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by
    push_cast; ring
  rw [hK4] at key
  have hcn := hcont y u hAdm (z0 : ℝ) hz0pos (le_trans hlogc (by norm_num)) zb hdist
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have hν0 : 0 ≤ nu (z0 : ℝ) y u := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu zb y u := nu_nonneg43 _ _ _
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) y u ≤ 2 * nu zb y u := by linarith only [hc1, hc2, f2, hν0, hνb]
  have hK40 : 0 ≤ 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by positivity
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW y u z0 D R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1' : (0 : ℝ) < 2 * R + 1 := by positivity
  have hterm : ∀ t : ℕ, (w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q =
      z - t * δ' := by
    intro t
    have e : w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1)) =
        q * (z - t * δ') := by
      rw [hδ']; linear_combination hz - (t : ℤ) * σ * hδ
    rw [e]; exact Int.mul_ediv_cancel_left _ hqne
  have hsum : ∑ t ∈ Finset.range (2 * R + 1),
      (wt y u ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) := by
    simp only [hterm]
    have := sum_range_AP (fun x : ℤ => (wt y u x : ℝ)) z δ' R
    rw [this, hδ'abs, hz0Z, hzcZ]
  have hnu : P.nuB q s w = nu zb y u := rfl
  have hcast : ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  show ∑ t ∈ Finset.range (2 * R + 1), _ ≤ _
  rw [hsum, hcast, hnu, hS]
  calc (2 * (R : ℝ) + 1) * avgW y u z0 D R
      ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * nu (z0 : ℝ) y u) :=
        mul_le_mul_of_nonneg_left key hR1'.le
    _ ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * (2 * nu zb y u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν0le hK40) hR1'.le
    _ = _ := by ring


open Classical in
set_option maxHeartbeats 4000000 in
/-- **L4.3 depth-3 leaf (interior fibres, `D < D_min`)** (PDF p. 33): for distinct
`(a₁, b₁), (a₂, b₂) ∈ B*` on one lattice with `D < D_min`, Lemma 3.5(4)(b) with `u' = 2` along
the lines `(g₀ + a₂ t, g₁ + b₂ t)` gives `E_I[1_{I∖I_bdry} Y_{a₁}Y_{a₂}] ≤ (ln N)⁴ ν_{a₁}ν_{a₂}/q₀`
(shift averaging, `pair_AP_small` and `rho_total`, as for `far_pair`). -/
theorem small_pair (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      pairD q w w' < P.Dmin q →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuB q s w * P.nuB q s w' / q) := by
  classical
  have H := ((pair_AP_small hC).and (rho_total hC)).and ((mu_step_nu hC).and Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨hAP, hrho⟩, hnu, hL⟩ := hH
  intro q s hs w hw w' hw' hne hcr hDm
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  -- integer facts on `w'`
  have hEz : ((P.Efun q : ℕ) : ℝ) = (P.Efun q : ℝ) := rfl
  have hw1p : 0 ≤ w'.1 := by
    have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2p : 0 ≤ w'.2 := by
    have : (0 : ℝ) ≤ (w'.2 : ℝ) := by linarith
    exact_mod_cast this
  have hw1E : w'.1 ≤ (P.Efun q : ℤ) := by exact_mod_cast ha2'
  have hw2E : w'.2 ≤ (P.Efun q : ℤ) := by
    have : (w'.2 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  have hw1q : w'.1 < (q : ℤ) := by
    have : (w'.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hw1pos : 0 < w'.1 := by
    have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hqa' : ¬ (q : ℤ) ∣ w'.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hw1q)
  -- validity for `w'` implies validity for `w`
  have hvalid : ∀ g0 g1 : ℤ, (q : ℤ) ∣ w'.1 * g1 - w'.2 * g0 → (q : ℤ) ∣ w.1 * g1 - w.2 * g0 := by
    intro g0 g1 hv
    have e : w'.1 * (w.1 * g1 - w.2 * g0) =
        w.1 * (w'.1 * g1 - w'.2 * g0) + g0 * (w.1 * w'.2 - w.2 * w'.1) := by ring
    have hd : (q : ℤ) ∣ w'.1 * (w.1 * g1 - w.2 * g0) := by
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hcr _)
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd hd with h | h
    · exact absurd h hqa'
    · exact h
  -- the shift data
  set ET : ℕ := P.Efun q * P.Tmin q with hET
  have hETd : 2 * ET + 1 ≤ P.LG := ET_lt_LG hP hL hs0
  set R : ℕ := P.Tmin q / 2 with hR
  set T : ℕ := 2 * R + 1 with hTdef
  have hTpos : 0 < T := by omega
  have hTmin : ∀ t : ℕ, t < T → t ≤ P.Tmin q := by intro t ht; omega
  have hshift : ∀ t : ℕ, t < T → ((t : ℤ) * w'.1 ≤ ET ∧ (t : ℤ) * w'.2 ≤ ET) := by
    intro t ht
    have h1 : (t : ℤ) ≤ P.Tmin q := by exact_mod_cast hTmin t ht
    have hET' : (ET : ℤ) = (P.Efun q : ℤ) * (P.Tmin q : ℤ) := by rw [hET]; push_cast; ring
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have hE0' : (0 : ℤ) ≤ (P.Efun q : ℤ) := Nat.cast_nonneg _
    constructor
    · rw [hET']; nlinarith
    · rw [hET']; nlinarith
  -- block endpoints
  set st1 := P.blockStart s.1 with hst1
  set st1' := P.blockStart (s.1 + 1) with hst1'
  set st2 := P.blockStart s.2 with hst2
  set st2' := P.blockStart (s.2 + 1) with hst2'
  have hgap1 : st1 + P.LG ≤ st1' := Params.blockStart_succ_ge (P := P) s.1
  have hgap2 : st2 + P.LG ≤ st2' := Params.blockStart_succ_ge (P := P) s.2
  set mid : ℕ := (st2 + st2') / 2 with hmid
  -- the cast
  set ι : ℕ × ℕ → ℤ × ℤ := fun g => ((g.1 : ℤ), (g.2 : ℤ)) with hι
  have hιinj : Function.Injective ι := by
    intro a b h
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  set Iz := (P.subBlock s).image ι with hIz
  have hIz_mem : ∀ h : ℤ × ℤ, (st1 : ℤ) ≤ h.1 → h.1 < st1' → (st2 : ℤ) ≤ h.2 → h.2 < st2' →
      h ∈ Iz := by
    intro h h1 h2 h3 h4
    have n1 : 0 ≤ h.1 := le_trans (Int.natCast_nonneg _) h1
    have n2 : 0 ≤ h.2 := le_trans (Int.natCast_nonneg _) h3
    refine Finset.mem_image.2 ⟨(h.1.toNat, h.2.toNat), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨Params.block_mem_of_between hs1 (by omega) (by omega),
         Params.block_mem_of_between hs2 (by omega) (by omega)⟩
    · simp only [hι]
      exact Prod.ext (Int.toNat_of_nonneg n1) (Int.toNat_of_nonneg n2)
  have hIz_bd : ∀ h ∈ Iz, (st1 : ℤ) ≤ h.1 ∧ h.1 < st1' ∧ (st2 : ℤ) ≤ h.2 ∧ h.2 < st2' := by
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a2 := Params.block_lt_of_mem hg1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    simp only [hι]
    refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩
  -- the functions along the line
  obtain ⟨fz, hfz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      (wt (P.tbar q s w).2 (P.tbar q s w).1 ((w.1 * h.2 - w.2 * h.1) / q) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρz, hρz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      if (q : ℤ) ∣ w'.1 * h.2 - w'.2 * h.1 then
        (wt (P.tbar q s w').2 (P.tbar q s w').1 ((w'.1 * h.2 - w'.2 * h.1) / q) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfz0 : ∀ h, 0 ≤ fz h := fun h => by
    rw [hfz]; exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hρ0 : ∀ h, 0 ≤ ρz h := by
    intro h; rw [hρz]
    split_ifs
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
    · exact le_rfl
  have hYf : ∀ g : ℕ × ℕ, P.Yab q s w g ≤ fz (ι g) := by
    intro g
    rw [hfz]
    unfold Params.Yab
    split_ifs with h
    · exact le_of_eq rfl
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hRhoρ : ∀ g : ℕ × ℕ, P.Rho q s w' g = ρz (ι g) := by
    intro g; rw [hρz]; unfold Params.Rho; rfl
  have hYρ : ∀ g : ℕ × ℕ, P.Yab q s w' g ≤ ρz (ι g) := fun g =>
    (P.Yab_le_Rho q s w' g).trans (le_of_eq (hRhoρ g))
  -- step 1
  set S0 := P.subBlock s \ P.Ibdry q s with hS0
  set S := S0.image ι with hSdef
  have hstep1 : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤ ∑ h ∈ S, ρz h * fz h := by
    calc ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g
        ≤ ∑ g ∈ S0, ρz (ι g) * fz (ι g) := by
          refine Finset.sum_le_sum fun g _ => ?_
          calc P.Yab q s w g * P.Yab q s w' g = P.Yab q s w' g * P.Yab q s w g := mul_comm _ _
            _ ≤ ρz (ι g) * fz (ι g) :=
              mul_le_mul (hYρ g) (hYf g) (Params.Yab_mem hP hL hs0 hw g).1 (hρ0 _)
      _ = ∑ h ∈ S, ρz h * fz h := (Finset.sum_image (f := fun h => ρz h * fz h) (fun x _ y _ h => hιinj h)).symm
  -- the data for `pair_shift`
  set v : ℤ × ℤ := (w'.1, w'.2) with hv
  have hρm : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h - t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h - t • v).2 - w'.2 * (h - t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hρp : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h + t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h + t • v).2 - w'.2 * (h + t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hmidET : mid + ET + 1 ≤ st2' := by omega
  have hmidlow : st2 + ET ≤ mid := by omega
  set Slow := S.filter (fun h => h.2 < (mid : ℤ)) with hSlow
  set Shigh := S.filter (fun h => (mid : ℤ) ≤ h.2) with hShigh
  set Elow := Iz.filter (fun h => h.2 < (mid : ℤ) + ET) with hElow
  set Ehigh := Iz.filter (fun h => (mid : ℤ) - ET ≤ h.2) with hEhigh
  have hSsub : S ⊆ Slow ∪ Shigh := by
    intro h hh
    by_cases hc : h.2 < (mid : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, not_lt.1 hc⟩)
  -- data of a point of `S0`
  have hS0data : ∀ g0 ∈ S0, g0 ∈ P.subBlock s ∧ st1 + ET ≤ g0.1 ∧ g0.1 + ET < st1' ∧
      st1 ≤ g0.1 ∧ st2 ≤ g0.2 ∧ g0.2 < st2' := by
    intro g0 hg0
    obtain ⟨hsb, hnb⟩ := Finset.mem_sdiff.1 hg0
    have hnb' : ¬ (g0.1 < st1 + ET ∨ st1' ≤ g0.1 + ET) := fun h =>
      hnb (Finset.mem_filter.2 ⟨hsb, h⟩)
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hsb
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    push_neg at hnb'
    exact ⟨hsb, hnb'.1, hnb'.2, a1, a3, a4⟩
  have hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (g0.2 : ℤ) < mid := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 + t • v).1 = (g0.1 : ℤ) + t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 + t • v).2 = (g0.2 : ℤ) + t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  have hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (mid : ℤ) ≤ g0.2 := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 - t • v).1 = (g0.1 : ℤ) - t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 - t • v).2 = (g0.2 : ℤ) - t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  -- the line sums (from `pair_AP`)
  have hfm : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' - t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' - t • v).2 - w.2 * (ι g' - t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  have hfp : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' + t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' + t • v).2 - w.2 * (ι g' + t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  set C : ℝ := 2 * (20 * Real.sqrt ((P.tbar q s w).1 : ℕ) * 3 * (9 * Real.log ((P.tbar q s w).2 : ℕ)) ^ 2) with hC'
  set ν : ℝ := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hε0 : 0 < exp (-27 * P.llN ^ 2) := exp_pos _
  have hC0 : 0 ≤ C := by rw [hC']; positivity
  have hpt : ∀ h ∈ Elow ∪ Ehigh, ∃ g' ∈ P.subBlock s, h = ι g' := by
    intro h hh
    have : h ∈ Iz := by
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 this
    exact ⟨g', hg', rfl⟩
  have hAPlow : ∀ h ∈ Elow, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h - t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_left _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, if_neg hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP q s hs0 w hw w' hw' hcr hne hDm 1 (Or.inl rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' - t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfm g' t
      _ ≤ _ := h1
  have hAPhigh : ∀ h ∈ Ehigh, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h + t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_right _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, if_neg hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP q s hs0 w hw w' hw' hcr hne hDm (-1) (Or.inr rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' + t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfp g' t
      _ ≤ _ := h1
  have hmain := pair_shift S Slow Shigh Elow Ehigh v T hTpos ρz fz hρm hρp hρ0 hfz0 hSsub hlow
    hhigh C ν hC0 hν0 hAPlow hAPhigh
  -- the two halves
  have hunion : Elow ∪ Ehigh = Iz := by
    ext h
    constructor
    · intro hh
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    · intro hh
      by_cases hc : h.2 < (mid : ℤ) + ET
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, ?_⟩)
        have : (0 : ℤ) ≤ ET := Nat.cast_nonneg _
        omega
  have hsplit : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h =
      ∑ h ∈ Iz, ρz h + ∑ h ∈ Elow ∩ Ehigh, ρz h := by
    have := Finset.sum_union_inter (s₁ := Elow) (s₂ := Ehigh) (f := ρz)
    rw [hunion] at this
    linarith
  have hIzsum : ∑ h ∈ Iz, ρz h = ∑ g ∈ P.subBlock s, P.Rho q s w' g := by
    rw [hIz, Finset.sum_image (fun x _ y _ h => hιinj h)]
    exact Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
  set Wg := (P.subBlock s).filter
    (fun g : ℕ × ℕ => (mid : ℤ) - ET ≤ g.2 ∧ (g.2 : ℤ) < mid + ET) with hWg
  have hinter : Elow ∩ Ehigh = Wg.image ι := by
    ext h
    constructor
    · intro hh
      obtain ⟨hi1, hc2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).1
      obtain ⟨-, hc1⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).2
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hi1
      exact Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hc1, hc2⟩, rfl⟩
    · intro hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨hg1, c1, c2⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c1⟩⟩
  set Bw := (P.block s.2).filter (fun g1 : ℕ => (mid : ℤ) - ET ≤ g1 ∧ (g1 : ℤ) < mid + ET) with hBw
  have hWgprod : Wg = P.block s.1 ×ˢ Bw := by
    ext g
    constructor
    · intro hg
      obtain ⟨hsb, c1, c2⟩ := Finset.mem_filter.1 hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hsb
      exact Finset.mem_product.2 ⟨a, Finset.mem_filter.2 ⟨b, c1, c2⟩⟩
    · intro hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hg
      obtain ⟨b', c1, c2⟩ := Finset.mem_filter.1 b
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, b'⟩, c1, c2⟩
  have hoverlap : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤
      ((P.block s.1).card : ℝ) * (((2 * ET : ℕ) : ℝ) / q + 1) := by
    rw [hinter, Finset.sum_image (fun x _ y _ h => hιinj h)]
    have e : ∑ g ∈ Wg, ρz (ι g) = ∑ g ∈ Wg, P.Rho q s w' g :=
      Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
    rw [e, hWgprod, Finset.sum_product]
    calc ∑ g0 ∈ P.block s.1, ∑ g1 ∈ Bw, P.Rho q s w' (g0, g1)
        ≤ ∑ _g0 ∈ P.block s.1, (((2 * ET : ℕ) : ℝ) / q + 1) := by
          refine Finset.sum_le_sum fun g0 _ => ?_
          refine col_class_gen hP hL hs0 hw' g0 (fun g1 => P.Rho q s w' (g0, g1))
            (fun g1 => Params.Rho_le_one hP hL hs0 hw' _) (fun g1 => P.Rho_nonneg q s w' _)
            (fun g1 hn => ?_) Bw (2 * ET) ?_
          · show P.Rho q s w' (g0, g1) = 0
            unfold Params.Rho
            exact if_neg hn
          · intro x hx y hy hxy
            obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
            obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.1 hy
            omega
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- numerics
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  set ν' : ℝ := P.nuB q s w' with hν'
  have hν'0 : 0 ≤ ν' := P.nuB_nonneg q s w'
  have hν'low : L13 P.N (-0.17) ≤ ν' := hnu q s hs0 w' hw'
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hdK : (P.LG : ℝ) ≤ K := by rw [hK]; exact_mod_cast P.block_card_ge hs2
  have hETR : 2 * (ET : ℝ) ≤ (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := by
    have h := ET_le_d hP hL hs0
    rw [← hET] at h
    linarith
  have hlam := hL.lam
  have hL190pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hL170pos : 0 < L13 P.N (-0.17) := by unfold L13; positivity
  have hf1 : 5 * L13 P.N (-0.19) ≤ ε * L13 P.N (-0.17) := by
    unfold L13
    rw [hε, ← exp_add]
    have h1 : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp 5 ≤
        exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog)])
    have h2 : (6 : ℝ) ≤ exp 5 := by have := add_one_le_exp (5 : ℝ); linarith
    have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
    linarith [exp_pos (-0.19 * Lambda13 (P.N : ℝ))]
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0'
      _ ≤ q := by exact_mod_cast hBq.le
  have hq2e : exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
    have := mul_le_mul hqB hqB (exp_pos _).le hq0.le
    rw [← exp_add] at this
    have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
        36 * Lambda13 (P.N : ℝ) - 40 := by ring
    rwa [e] at this
  have hf2 : 2 ≤ ε * L13 P.N (-0.17) * ((q : ℝ) * q) := by
    have h1 : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤
        ε * L13 P.N (-0.17) * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e (mul_nonneg hε0.le hL170pos.le)
    have h2 : exp 1 ≤ ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
      have hx : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) =
          exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40)) := by
        unfold L13; rw [hε, exp_add, exp_add]
      rw [hx]; exact exp_le_exp.2 (by nlinarith [(show (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) from hL.lamloglog)])
    have h3 := add_one_le_exp (1 : ℝ)
    linarith
  have hqd3 : (q : ℝ) * q * q ≤ (P.LG : ℝ) := by
    have : q * q * q ≤ P.LG :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
        (le_trans (le_of_eq (by ring)) (Params.Q0_cube_le hP hL))
    exact_mod_cast this
  have hover : 2 * (ET : ℝ) + q ≤ ε * K * ν' := by
    have hLd : (0 : ℝ) ≤ (P.LG : ℝ) := Nat.cast_nonneg _
    have h1 : ε * L13 P.N (-0.17) * (P.LG : ℝ) ≤ ε * K * ν' := by
      have a1 := mul_le_mul hdK hν'low hL170pos.le hK0
      have a2 := mul_le_mul_of_nonneg_left a1 hε0.le
      linarith
    have h2 : (q : ℝ) ≤ ε * L13 P.N (-0.17) * (P.LG : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hqd3 (mul_nonneg hε0.le hL170pos.le)
      have h4 := mul_le_mul_of_nonneg_right hf2 hq0.le
      linarith
    have h3 : (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) ≤
        (ε * L13 P.N (-0.17) / 2) * (P.LG : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (201 / 100) * L13 P.N (-0.19) ≤
        ε * L13 P.N (-0.17) / 2 by linarith) hLd
      exact this
    linarith
  -- assembling
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  have hIq : 0 < (P.subBlock s).card := by
    obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs0
    exact Finset.card_pos.2 ⟨g', hgs⟩
  have hAr : (0 : ℝ) ≤ (P.block s.1).card := Nat.cast_nonneg _
  have hrho' : ∑ h ∈ Iz, ρz h ≤ (1 + 8 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hIzsum]; exact hrho q s hs0 w' hw'
  have hov2 : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤ ε * (P.subBlock s).card * (ν' / q) := by
    refine hoverlap.trans ?_
    have e1 : ((2 * ET : ℕ) : ℝ) = 2 * (ET : ℝ) := by push_cast; ring
    rw [e1, hI]
    have e2 : 2 * (ET : ℝ) / q + 1 = (2 * (ET : ℝ) + q) / q := by field_simp
    rw [e2]
    have e3 : ε * ((P.block s.1).card * K) * (ν' / q) =
        (P.block s.1).card * (ε * K * ν' / q) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hover hq0.le) hAr
  have hR : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h ≤
      (1 + 9 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hsplit]; nlinarith [hrho', hov2]
  have hSfin : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤
      C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) := by
    refine hstep1.trans (hmain.trans ?_)
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg hC0 hν0)
  refine hSfin.trans ?_
  have hIr : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hX : 0 ≤ ν * ((P.subBlock s).card * (ν' / q)) :=
    mul_nonneg hν0 (mul_nonneg hIr (div_nonneg hν'0 hq0.le))
  -- the constant `C (1 + 9ε) ≤ (ln N)^4`
  obtain ⟨hTG, -, -, -, -, -⟩ := zbar_facts hP hL hs0 hwB
  obtain ⟨-, -, -, -, -, hy4, hu4, -, -⟩ := hTG
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  rw [← htb] at hy4 hu4
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  have hUps : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN := hL.logN
  have hUc : Ups (P.N : ℝ) ^ 3 ≤ Real.log (P.N : ℝ) :=
    Ups_cube_le (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hU0 : (0 : ℝ) ≤ Ups (P.N : ℝ) := by linarith
  have hU1 : (1 : ℝ) ≤ Ups (P.N : ℝ) ^ 2 := by have := hL.U; nlinarith only [this]
  have hUU : Ups (P.N : ℝ) ≤ Ups (P.N : ℝ) ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_left hU1 hU0]
  have hu_log : (((P.tbar q s w).1 : ℕ) : ℝ) ≤ Real.log (P.N : ℝ) := by
    linarith
  have hy0 : (0 : ℝ) < (((P.tbar q s w).2 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (((P.tbar q s w).2 : ℕ) : ℝ) := by
      have : 1 ≤ (P.tbar q s w).2 := le_trans Nat.one_le_two_pow hybd
      exact_mod_cast this
    linarith
  have hy_log : Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ≤ Real.log (P.N : ℝ) := by
    refine Real.log_le_log hy0 ?_
    have : (P.tbar q s w).2 ≤ P.N := hy4.trans Params.Q0_le_N
    exact_mod_cast this
  have hu0' : (0 : ℝ) ≤ (((P.tbar q s w).1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hylog0 : 0 ≤ Real.log (((P.tbar q s w).2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans Nat.one_le_two_pow hybd)
  set Lg := Real.log (P.N : ℝ) with hLg
  set r := Real.sqrt Lg with hrdef
  have hr : (100 : ℝ) ≤ r := by
    have h1 : Real.sqrt (100 ^ 2) ≤ Real.sqrt Lg := Real.sqrt_le_sqrt (by norm_num; linarith only [hlogN])
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsq : r * r = Lg := Real.mul_self_sqrt (by linarith)
  have hsu : Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) ≤ r := Real.sqrt_le_sqrt hu_log
  have hlog2 : Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ^ 2 ≤ Lg ^ 2 :=
    pow_le_pow_left₀ hylog0 hy_log 2
  have hCle : C ≤ 9720 * r * Lg ^ 2 := by
    rw [hC']
    have h1 : 2 * (20 * Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) * 3 *
        (9 * Real.log (((P.tbar q s w).2 : ℕ) : ℝ)) ^ 2) =
        9720 * (Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) *
          Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ^ 2) := by
      ring
    rw [h1]
    have h2 := mul_le_mul hsu hlog2 (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h2]
  have hcoef : C * (1 + 9 * ε) ≤ Lg ^ 4 := by
    have hr0 : 0 ≤ r := by linarith
    have a : (100 : ℝ) * 100 ≤ r * r := mul_le_mul hr hr (by norm_num) hr0
    have b : (100 : ℝ) * 100 * 100 ≤ r * r * r := mul_le_mul a hr (by norm_num) (by positivity)
    have hr3 : (10 : ℝ) ^ 6 ≤ r * r * r := by norm_num at b ⊢; linarith
    have hpos : 0 ≤ 9720 * r * Lg ^ 2 := by positivity
    have h1 : C * (1 + 9 * ε) ≤ 9720 * r * Lg ^ 2 * (1 + 9 * ε) :=
      mul_le_mul_of_nonneg_right hCle (by linarith)
    have h2 : 9720 * r * Lg ^ 2 * (1 + 9 * ε) ≤ 9721 * r * Lg ^ 2 := by
      have := mul_le_mul_of_nonneg_left hε1 hpos
      nlinarith
    have h3 : 9721 * r * Lg ^ 2 ≤ Lg ^ 4 := by
      have hL0 : 0 ≤ Lg ^ 2 := sq_nonneg _
      have e : Lg ^ 4 = Lg ^ 2 * (r * (r * r * r)) := by
        have : Lg = r * r := hsq.symm
        rw [this]; ring
      rw [e]
      nlinarith [mul_nonneg hL0 hr0, mul_le_mul_of_nonneg_left hr3 (mul_nonneg hL0 hr0)]
    linarith
  have e5 : C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) =
      (C * (1 + 9 * ε)) * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  have e6 : Lg ^ 4 * (P.subBlock s).card * (ν * ν' / q) =
      Lg ^ 4 * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  rw [e5, e6]
  exact mul_le_mul_of_nonneg_right hcoef hX

open Classical in
/-- **L4.3 depth-3 leaf (sharp first moment)** (PDF p. 33): `E_I[Y_{a,b}] =
(1 + O(e^{−27(ln ln N)²})) ν_{a,b}/q₀`, so `∑_{B*} ν_{a,b}/q₀ ≤ (1 + O(e^{−27(ln ln N)²})) μ_rat`
(the sharpening of `mu_step_exp`, which has the constant `1/2`). -/
-- UNCHECKED statement.
theorem far_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, P.nuB q s w / q ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s := by
  classical
  have H := (mu_exp_fibre_sharp hC).and Params.evLargeN
  refine H.mono fun P hP ⟨hfib, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hApos : 0 < (P.block s.1).card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).1⟩
  have hBpos : 0 < (P.block s.2).card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).2⟩
  have hIpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hAr : (0 : ℝ) < (P.block s.1).card := by exact_mod_cast hApos
  have hBr : (0 : ℝ) < (P.block s.2).card := by exact_mod_cast hBpos
  have hIr : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hIpos
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * (P.block s.2).card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have ht : (11025 : ℝ) ≤ P.llN ^ 2 := by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
  -- the sharp ratio `ε ≤ e^{−26 t²}/200`
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [show (11025 : ℝ) ≤ P.llN ^ 2 from by have h105 : (105 : ℝ) ≤ P.llN := hL.loglog; nlinarith only [h105]])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  have hfibre : ∀ w ∈ P.Bstar q s, (1 - 6 * ε) * ((P.subBlock s).card * (P.nuB q s w / q)) ≤
      ∑ g ∈ P.subBlock s, P.Yab q s w g := by
    intro w hw
    obtain ⟨A', hA'sub, hA'card, hf⟩ := hfib q s hs w hw
    have hnn : ∀ g0 ∈ P.block s.1, 0 ≤ ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := fun g0 _ =>
      Finset.sum_nonneg fun g1 _ => (Params.Yab_mem hP hL hs hw (g0, g1)).1
    have hsumP : ∑ g ∈ P.subBlock s, P.Yab q s w g =
        ∑ g0 ∈ P.block s.1, ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
      unfold Params.subBlock; rw [Finset.sum_product]
    set ν := P.nuB q s w with hν
    have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
    set c : ℝ := (1 - 5 * ε) * ((P.block s.2).card : ℝ) * (ν / q) with hc
    have hc0 : 0 ≤ c := by
      have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
      have h5 : 0 ≤ 1 - 5 * ε := by linarith
      exact mul_nonneg (mul_nonneg h5 hBr.le) this
    have hge : (A'.card : ℝ) * c ≤ ∑ g0 ∈ P.block s.1, ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
      calc (A'.card : ℝ) * c = ∑ _g0 ∈ A', c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g0 ∈ A', ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := Finset.sum_le_sum (hf)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA'sub fun g0 hg0 _ => hnn g0 hg0
    have h2 := mul_le_mul_of_nonneg_right hA'card hc0
    rw [hsumP]
    rw [hI]
    have hν' : 0 ≤ (P.block s.1).card * (P.block s.2).card * (ν / q) := by
      have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
      positivity
    have hε2 : 0 ≤ ε * ε * ((P.block s.1).card * (P.block s.2).card * (ν / q)) :=
      mul_nonneg (mul_nonneg hε0.le hε0.le) hν'
    have e : (1 - ε) * ((P.block s.1).card : ℝ) * c =
        (1 - 6 * ε + 5 * ε * ε) * ((P.block s.1).card * (P.block s.2).card * (ν / q)) := by
      rw [hc]; ring
    nlinarith
  have hsum := Finset.sum_le_sum hfibre
  rw [← Finset.mul_sum] at hsum
  have hrot : ∑ w ∈ P.Bstar q s, ((P.subBlock s).card * (P.nuB q s w / q)) =
      (P.subBlock s).card * ∑ w ∈ P.Bstar q s, P.nuB q s w / q := by rw [Finset.mul_sum]
  have hY := sum_Yab_eq P q s hIpos
  rw [hrot, hY] at hsum
  set S := ∑ w ∈ P.Bstar q s, P.nuB q s w / q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have hmain : (1 - 6 * ε) * S ≤ P.μrat q s := by
    have h : ((P.subBlock s).card : ℝ) * ((1 - 6 * ε) * S) ≤ (P.subBlock s).card * P.μrat q s := by
      linarith
    exact le_of_mul_le_mul_left h hIr
  have he0 : 0 < exp (-26 * P.llN ^ 2) := exp_pos _
  have he1 : exp (-26 * P.llN ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hεe := mul_le_mul_of_nonneg_left he1 hε0.le
  have hk : 1 ≤ (1 + exp (-26 * P.llN ^ 2)) * (1 - 6 * ε) := by nlinarith
  calc S ≤ S * ((1 + exp (-26 * P.llN ^ 2)) * (1 - 6 * ε)) := le_mul_of_one_le_right hS0 hk
    _ = (1 + exp (-26 * P.llN ^ 2)) * ((1 - 6 * ε) * S) := by ring
    _ ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s :=
        mul_le_mul_of_nonneg_left hmain (by linarith)

/-! ### Depth-3 assemblies -/

open Classical in
/-- `∑_{B*} ν ≤ 2 q₀ μ_rat` (from `mu_step_exp`). -/
theorem nuB_sum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, P.nuB q s w ≤ 2 * q * P.μrat q s := by
  have H := (mu_step_exp hC).and Params.evLargeN
  refine H.mono fun P hP ⟨hexp, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, -, -, -, -⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw : ∀ w ∈ P.Bstar q s, P.nuB q s w / (2 * q) * (P.subBlock s).card ≤
      ∑ g ∈ P.subBlock s, P.Yab q s w g :=
    fun w hw => (le_div_iff₀ hI).1 (hexp q s hs w hw)
  have hsum := Finset.sum_le_sum hw
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_Yab_eq P q s hcardpos] at hsum
  have h3 : (∑ w ∈ P.Bstar q s, P.nuB q s w) / (2 * q) * (P.subBlock s).card ≤
      P.μrat q s * (P.subBlock s).card := by linarith
  have h4 := (le_of_mul_le_mul_right h3 hI)
  have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).1 h4
  linarith

open Classical in
/-- `ν_{a,b} · E²/100 ≤ (ln N)^5 · 2 q₀ μ_rat` for `(a, b) ∈ B*`: `ν` is at most `(ln N)^5` times
every `ν_{a'}` (`nu_comp`), `|B*| ≥ E²/100` and `∑_{B*} ν ≤ 2 q₀ μ_rat`. -/
theorem nuB_le_avg (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤ (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) := by
  have H := (((nu_comp hC).and (mu_step_card hC)).and (nuB_sum_le hC)).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hcomp, hcard⟩, hsum⟩, hL⟩ => ?_
  intro q s hs w hw
  have hlogN : 0 ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have h1 : ((P.Bstar q s).card : ℝ) * P.nuB q s w ≤
      (log (P.N : ℝ)) ^ 5 * ∑ w'' ∈ P.Bstar q s, P.nuB q s w'' := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w'' hw'' => hcomp q s hs w'' hw'' w hw
  have h2 := mul_le_mul_of_nonneg_left (hsum q s hs) (pow_nonneg hlogN 5)
  have h3 : P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤ ((P.Bstar q s).card : ℝ) * P.nuB q s w := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcard q s hs) (P.nuB_nonneg q s w)
  linarith

open Classical in
/-- `E² ≥ q e^{4Λ − 12}`. -/
theorem E2_ge_q {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    (q : ℝ) * exp (4 * Lambda13 (P.N : ℝ) - 12) ≤ (P.Efun q : ℝ) ^ 2 := by
  obtain ⟨hE, -, h1000⟩ := Params.E_log hP hL hBq hqQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hE0 : (0 : ℝ) < P.Efun q := by linarith
  have hEe : exp (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) ≤ P.Efun q :=
    (Real.le_log_iff_exp_le hE0).1 hE
  have h := pow_le_pow_left₀ (exp_pos _).le hEe 2
  have e : exp (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) ^ 2 =
      q * exp (4 * Lambda13 (P.N : ℝ) - 12) := by
    rw [← exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) =
        log q + (4 * Lambda13 (P.N : ℝ) - 12) := by
      push_cast; ring
    rw [this, exp_add, exp_log hq0]
  rwa [e] at h

/-- `2000 (ln N)^14 ≤ e^{2(ln ln N)²}`. -/
theorem polylog14_le {N : ℕ} (hL : LargeN N) :
    2000 * (log (N : ℝ)) ^ 14 ≤ exp (2 * log (log (N : ℝ)) ^ 2) := by
  have hl := hL.loglog
  have hlogN : 0 < log (N : ℝ) := by linarith [hL.logN]
  have hexp : exp (log (log (N : ℝ))) = log (N : ℝ) := exp_log hlogN
  have h14 : (log (N : ℝ)) ^ 14 = exp (14 * log (log (N : ℝ))) := by
    rw [show (14 : ℝ) * log (log (N : ℝ)) = ((14 : ℕ) : ℝ) * log (log (N : ℝ)) by norm_num,
      exp_nat_mul, hexp]
  have h2000 : (2000 : ℝ) ≤ exp (log (log (N : ℝ))) := by
    have h2 : (50 : ℝ) ≤ exp (log (log (N : ℝ)) / 2) := by
      have := add_one_le_exp (log (log (N : ℝ)) / 2); linarith
    calc (2000 : ℝ) ≤ 50 * 50 := by norm_num
      _ ≤ exp (log (log (N : ℝ)) / 2) * exp (log (log (N : ℝ)) / 2) :=
          mul_le_mul h2 h2 (by norm_num) (exp_pos _).le
      _ = exp (log (log (N : ℝ))) := by rw [← exp_add]; congr 1; ring
  calc 2000 * (log (N : ℝ)) ^ 14 ≤ exp (log (log (N : ℝ))) * exp (14 * log (log (N : ℝ))) := by
        rw [h14]
        exact mul_le_mul h2000 le_rfl (exp_pos _).le (exp_pos _).le
    _ = exp (15 * log (log (N : ℝ))) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (2 * log (log (N : ℝ)) ^ 2) := exp_le_exp.2 (by nlinarith)

/-- `(1 + e^{−26 x²})³ ≤ 1 + e^{−25 x²}` for `x ≥ 105`. -/
theorem one_add_cube_le {x : ℝ} (hx : 105 ≤ x) :
    (1 + exp (-26 * x ^ 2)) ^ 3 ≤ 1 + exp (-25 * x ^ 2) := by
  have he1 : exp (-26 * x ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have he0 := exp_pos (-26 * x ^ 2)
  have h7 : (7 : ℝ) ≤ exp (x ^ 2) := by
    have := add_one_le_exp (x ^ 2); nlinarith
  have e : exp (-25 * x ^ 2) = exp (-26 * x ^ 2) * exp (x ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have h1 : (1 + exp (-26 * x ^ 2)) ^ 3 ≤ 1 + 7 * exp (-26 * x ^ 2) := by
    nlinarith [mul_nonneg he0.le (sub_nonneg.2 he1),
      mul_nonneg (mul_nonneg he0.le he0.le) (sub_nonneg.2 he1)]
  have h2 := mul_le_mul_of_nonneg_left h7 he0.le
  rw [e]; linarith

open Classical in
/-- **L4.3 sub-step (boundary fibers)**: boundary strips, from the leaf `bdry_fibre`: each
`(a₁, a₂)`-term is at most `E_I[1_{I_bdry}Y_{a₂}]` (as `Y_{a₁} ≤ 1`), summed over the
`≤ E²/(31q₀)` partners `a₁` of `a₂` (L3.6(2)); `E²/q₀ ≤ 200 μ_rat/L_N(1/3,−0.17)`. -/
theorem var_cross_bdry (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      L13 P.N (-0.01) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have Hnum : EvParams fun P => LargeN P.N ∧
      (1200 / 31 : ℝ) * L13 P.N (-0.19) ≤ L13 P.N (-0.01) * L13 P.N (-0.17) :=
    EvParams.of_eventually (by
      filter_upwards [eventually_LargeN,
        eventually_const_mul_L13_le (1200 / 31) (a := -0.19) (b := -0.18) (by norm_num)]
        with N hL hK P hPN _
      subst hPN
      refine ⟨hL, ?_⟩
      have e : L13 P.N (-0.01) * L13 P.N (-0.17) = L13 P.N (-0.18) := by
        rw [L13_mul]; norm_num
      rw [e]; exact hK)
  have H := (((bdry_fibre hC).and (mu_step_exp hC)).and (mu_lower_E hC)).and Hnum
  refine H.mono fun P hP ⟨⟨⟨hbf, hexp⟩, hμ⟩, hL, hnum⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have ha : 0 < L13 P.N (-0.17) := by unfold L13; exact exp_pos _
  have hLb : 0 < L13 P.N (-0.19) := by unfold L13; exact exp_pos _
  have hS : ∀ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      6 * L13 P.N (-0.19) * ∑ g ∈ P.subBlock s, P.Yab q s w g := by
    intro w hw
    have h2' : P.nuB q s w / (2 * q) * (P.subBlock s).card ≤
        ∑ g ∈ P.subBlock s, P.Yab q s w g := (le_div_iff₀ hI).1 (hexp q s hs w hw)
    calc ∑ g ∈ P.Ibdry q s, P.Yab q s w g
        ≤ 3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w / q) := hbf q s hs w hw
      _ = 6 * L13 P.N (-0.19) * (P.nuB q s w / (2 * q) * (P.subBlock s).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' (mul_nonneg (by norm_num) hLb.le)
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => ∑ g ∈ P.Ibdry q s, P.Yab q s w g) (fun _ => (1 : ℝ))
    ((P.Efun q : ℝ) ^ 2 / (31 * q))
    (fun w hw => Finset.sum_nonneg fun g _ => (Params.Yab_mem hP hL hs hw g).1)
    (fun w hw w' hw' _ => by
      rw [mul_one]
      exact Finset.sum_le_sum fun g _ => by
        have h1 := Params.Yab_mem hP hL hs hw g
        have h2 := Params.Yab_mem hP hL hs hw' g
        exact mul_le_of_le_one_right h1.1 h2.2)
    (fun w hw => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (partner_card_le hP hL hs hw)
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  have hSum : ∑ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      6 * L13 P.N (-0.19) * ((P.subBlock s).card * P.μrat q s) := by
    calc _ ≤ ∑ w ∈ P.Bstar q s, 6 * L13 P.N (-0.19) * ∑ g ∈ P.subBlock s, P.Yab q s w g :=
          Finset.sum_le_sum hS
      _ = 6 * L13 P.N (-0.19) * ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g :=
          (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [sum_Yab_eq P q s hcardpos]
  have hX0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
  have hμ' : (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / 200) ≤ P.μrat q s := by
    calc (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / 200)
        = (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by ring
      _ ≤ _ := hμ q s hs
  have hμ0 : 0 ≤ P.μrat q s :=
    le_trans (mul_nonneg hX0 (div_nonneg ha.le (by norm_num))) hμ'
  have hXa : (P.Efun q : ℝ) ^ 2 / q * L13 P.N (-0.17) ≤ 200 * P.μrat q s := by linarith
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  have key : ((P.Efun q : ℝ) ^ 2 / (31 * q) *
        (6 * L13 P.N (-0.19) * ((P.subBlock s).card * P.μrat q s))) * L13 P.N (-0.17) ≤
      (L13 P.N (-0.01) * (P.subBlock s).card * P.μrat q s ^ 2) * L13 P.N (-0.17) := by
    calc _ = (6 / 31) * L13 P.N (-0.19) * (P.subBlock s).card * P.μrat q s *
          ((P.Efun q : ℝ) ^ 2 / q * L13 P.N (-0.17)) := by ring
      _ ≤ (6 / 31) * L13 P.N (-0.19) * (P.subBlock s).card * P.μrat q s *
          (200 * P.μrat q s) :=
          mul_le_mul_of_nonneg_left hXa
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLb.le) hI.le) hμ0)
      _ = (1200 / 31 * L13 P.N (-0.19)) * ((P.subBlock s).card * P.μrat q s ^ 2) := by ring
      _ ≤ (L13 P.N (-0.01) * L13 P.N (-0.17)) * ((P.subBlock s).card * P.μrat q s ^ 2) :=
          mul_le_mul_of_nonneg_right hnum (mul_nonneg hI.le (sq_nonneg _))
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_left hSum hK0) ?_
  exact le_of_mul_le_mul_right key ha

open Classical in
/-- **L4.3 sub-step (interior fibers, `D < D_min`)**: from the leaves `small_pair` and `nu_comp`:
the pair term is `≤ (ln N)^9 |I| ν_w²/q`; `≤ 1 + 32D_min/9` partners with `D < D_min`
(`small_partner_card`); `ν ≤ 200 (ln N)^5 q μ/E²` (`nuB_le_avg`) and `∑ν ≤ 2qμ`; and
`q/E² ≤ e^{−(4Λ−12)} ≤ e^{−35(ln ln N)²}`. -/
theorem var_cross_small (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      exp (-33 * P.llN ^ 2) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((((small_pair hC).and (nu_comp hC)).and (nuB_le_avg hC)).and (nuB_sum_le hC)).and
    Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨⟨hpair, hcomp⟩, havg⟩, hsum⟩, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hE2pos : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  have hlogN : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hμ0 : 0 ≤ P.μrat q s := by
    unfold Params.μrat Params.Wrat
    refine div_nonneg (Finset.sum_nonneg fun g hg => Finset.sum_nonneg fun w hw => ?_) hI.le
    exact (Params.Yab_mem hP hL hs hw g).1
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hEne : (P.Efun q : ℝ) ≠ 0 := hEpos.ne'
  have hE2ne : (P.Efun q : ℝ) ^ 2 ≠ 0 := hE2pos.ne'
  have hDm0 : 0 ≤ P.Dmin q := by unfold Params.Dmin; positivity
  have hDmE : P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2) = exp (-35 * P.llN ^ 2) := by
    have h1 : (P.Efun q : ℝ) ^ 2 / q * ((q : ℝ) / (P.Efun q) ^ 2) = 1 := by field_simp
    calc P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2)
        = exp (-35 * P.llN ^ 2) * ((P.Efun q : ℝ) ^ 2 / q * ((q : ℝ) / (P.Efun q) ^ 2)) := by
          unfold Params.Dmin; ring
      _ = _ := by rw [h1, mul_one]
  have hqE : (q : ℝ) / (P.Efun q) ^ 2 ≤ exp (-35 * P.llN ^ 2) := by
    have h1 := E2_ge_q hP hL hqp hBq hq2
    have hΛ := hL.lamloglog
    have hΛ4 := hL.lam
    have hll : (35 : ℝ) * P.llN ^ 2 ≤ 4 * Lambda13 (P.N : ℝ) - 12 := by
      unfold Params.llN
      nlinarith [sq_nonneg (log (log (P.N : ℝ))), hL.loglog]
    rw [div_le_iff₀ hE2pos]
    have h2 : exp (35 * P.llN ^ 2) ≤ exp (4 * Lambda13 (P.N : ℝ) - 12) := exp_le_exp.2 hll
    have h3 : exp (-35 * P.llN ^ 2) * exp (35 * P.llN ^ 2) = 1 := by
      rw [← exp_add, show (-35 * P.llN ^ 2 + 35 * P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 hq0.le
    calc (q : ℝ) = exp (-35 * P.llN ^ 2) * (q * exp (35 * P.llN ^ 2)) := by
          linear_combination (-(q : ℝ)) * h3
      _ ≤ exp (-35 * P.llN ^ 2) * (q * exp (4 * Lambda13 (P.N : ℝ) - 12)) :=
          mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ ≤ exp (-35 * P.llN ^ 2) * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  -- the sum over pairs
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q)
    (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q)) (fun _ => (1 : ℝ)) (1 + 32 * P.Dmin q / 9)
    (fun w hw => mul_nonneg (mul_nonneg (pow_nonneg hlogN.le 9) hI.le)
      (div_nonneg (sq_nonneg _) hq0.le))
    (fun w hw w' hw' hc => by
      rw [mul_one]
      have h1 := hpair q s hs w hw w' hw' hc.1 hc.2.1 hc.2.2
      have h2 := hcomp q s hs w hw w' hw'
      have hν := P.nuB_nonneg q s w
      calc _ ≤ (log (P.N : ℝ)) ^ 4 * ((P.subBlock s).card : ℝ) * (P.nuB q s w * P.nuB q s w' / q) := h1
        _ ≤ (log (P.N : ℝ)) ^ 4 * ((P.subBlock s).card : ℝ) * (P.nuB q s w * ((log (P.N : ℝ)) ^ 5 * P.nuB q s w) / q) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hν) hq0.le)
              (mul_nonneg (pow_nonneg hlogN.le 4) hI.le)
        _ = (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q) := by ring)
    (fun w hw => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_))
        (small_partner_card hP hL hs hw hDm0)
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q),
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  -- `ν ≤ M`, `∑ν² ≤ M ∑ν ≤ M · 2qμ`
  have hν_le : ∀ w ∈ P.Bstar q s, P.nuB q s w ≤ (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) :=
    fun w hw => (le_div_iff₀ (by linarith)).2 (havg q s hs w hw)
  have hsq : ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2 ≤
      (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * (2 * q * P.μrat q s) := by
    calc ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2
        ≤ ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * P.nuB q s w :=
          Finset.sum_le_sum fun w hw => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hν_le w hw) (P.nuB_nonneg q s w)
      _ = (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * ∑ w ∈ P.Bstar q s, P.nuB q s w :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum q s hs)
          (div_nonneg (mul_nonneg (pow_nonneg hlogN.le 5)
            (mul_nonneg (mul_nonneg (by norm_num) hq0.le) hμ0)) (by linarith))
  have hH : ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q) =
      (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) / q * ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hHle : ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q) ≤
      400 * (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 * ((q : ℝ) / (P.Efun q) ^ 2) := by
    rw [hH]
    calc _ ≤ (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) / q * ((log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * (2 * q * P.μrat q s)) :=
          mul_le_mul_of_nonneg_left hsq
            (div_nonneg (mul_nonneg (pow_nonneg hlogN.le 9) hI.le) hq0.le)
      _ = _ := by field_simp; ring
  -- the factor `(1 + 32 D_min/9) q/E²`
  have hKq : (1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2) ≤ 5 * exp (-35 * P.llN ^ 2) := by
    have : (1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2) =
        (q : ℝ) / (P.Efun q) ^ 2 + 32 / 9 * (P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2)) := by ring
    rw [this, hDmE]
    nlinarith [exp_pos (-35 * P.llN ^ 2)]
  have hnumA := polylog14_le hL
  have hll2 : P.llN = log (log (P.N : ℝ)) := rfl
  have hfin : 2000 * (log (P.N : ℝ)) ^ 14 * exp (-35 * P.llN ^ 2) ≤ exp (-33 * P.llN ^ 2) := by
    have h1 : 2000 * (log (P.N : ℝ)) ^ 14 ≤ exp (2 * P.llN ^ 2) := by rw [hll2]; exact hnumA
    have e : exp (-33 * P.llN ^ 2) = exp (2 * P.llN ^ 2) * exp (-35 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hIμ : 0 ≤ (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hlogN.le 14) hI.le) (sq_nonneg _)
  calc (1 + 32 * P.Dmin q / 9) * ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q)
      ≤ (1 + 32 * P.Dmin q / 9) * (400 * (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 * ((q : ℝ) / (P.Efun q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hHle (by linarith)
    _ = 400 * ((log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) *
          ((1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2)) := by ring
    _ ≤ 400 * ((log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) * (5 * exp (-35 * P.llN ^ 2)) :=
        mul_le_mul_of_nonneg_left hKq (mul_nonneg (by norm_num) hIμ)
    _ = (2000 * (log (P.N : ℝ)) ^ 14 * exp (-35 * P.llN ^ 2)) * (((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) := by ring
    _ ≤ exp (-33 * P.llN ^ 2) * (((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) :=
        mul_le_mul_of_nonneg_right hfin (mul_nonneg hI.le (sq_nonneg _))
    _ = _ := by ring

open Classical in
/-- **L4.3 sub-step (interior fibers, `D ≥ D_min`)**: from the leaves `far_pair`, `far_lattice`,
`far_total`: pair term `≤ (1+e)|I|ν_wν_{w'}/q`, summed over `w'` on the lattice of `w`
(`∑ν ≤ (1+e)μ`), then over `w` (`∑ν_w/q ≤ (1+e)μ`); `(1+e)³ ≤ 1 + e^{−25(ln ln N)²}`. -/
theorem var_cross_far (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      (1 + exp (-25 * P.llN ^ 2)) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((((far_pair hC).and (far_lattice hC)).and (far_total hC))).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hpair, hlat⟩, htot⟩, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hμ0 : 0 ≤ P.μrat q s := by
    unfold Params.μrat Params.Wrat
    refine div_nonneg (Finset.sum_nonneg fun g hg => Finset.sum_nonneg fun w hw => ?_) hI.le
    exact (Params.Yab_mem hP hL hs hw g).1
  have he0 : 0 ≤ exp (-26 * P.llN ^ 2) := (exp_pos _).le
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w')
    (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w / q))
    (fun w' => P.nuB q s w') ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s)
    (fun w hw => mul_nonneg (mul_nonneg (by linarith) hI.le)
      (div_nonneg (P.nuB_nonneg q s w) hq0.le))
    (fun w hw w' hw' hc => by
      have h1 := hpair q s hs w hw w' hw' hc.1 hc.2.1 hc.2.2
      exact h1.trans (le_of_eq (by ring)))
    (fun w hw => by
      refine le_trans ?_ (hlat q s hs w hw)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w' _ _ => P.nuB_nonneg q s w')
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2.1⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w'),
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  have hsum : ∑ w ∈ P.Bstar q s, (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
      (P.nuB q s w / q) ≤ (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
        ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (htot q s hs)
      (mul_nonneg (by linarith) hI.le)
  have hcube := one_add_cube_le (x := P.llN) (by unfold Params.llN; exact hL.loglog)
  calc (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s *
        ∑ w ∈ P.Bstar q s, (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          (P.nuB q s w / q)
      ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s *
        ((1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith) hμ0)
    _ = (1 + exp (-26 * P.llN ^ 2)) ^ 3 * ((P.subBlock s).card * P.μrat q s ^ 2) := by ring
    _ ≤ (1 + exp (-25 * P.llN ^ 2)) * ((P.subBlock s).card * P.μrat q s ^ 2) :=
        mul_le_mul_of_nonneg_right hcube (mul_nonneg hI.le (sq_nonneg _))
    _ = _ := by ring


theorem var_cross_numeric : EvParams fun P =>
    L13 P.N (-0.01) + exp (-33 * P.llN ^ 2) + exp (-25 * P.llN ^ 2) ≤ 99 / 10 ^ 7 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le 1 0 (ε := 0.01) (η := 1 / 10 ^ 7) (by norm_num)
      (by norm_num),
    eventually_exp_loglog_le (a := 33) (η := 1 / 10 ^ 7) (by norm_num) (by norm_num),
    eventually_exp_loglog_le (a := 25) (η := 1 / 10 ^ 7) (by norm_num) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN
  simp only [pow_zero, one_mul] at h1
  unfold Params.llN
  linarith

open Classical in
/-- **L4.3 sub-step (second moment, off-diagonal terms)** (PDF pp. 33–34): the pairs
`(a, b) ≠ (a', b')` of `B*_{q₀}` that lie on the same lattice (`q₀ ∣ ab' − a'b`; other pairs have
disjoint supports) satisfy `∑_{(a,b)≠(a',b')} E_I[Y_{a,b}Y_{a',b'}] ≤ (1 + 99·10^{−7}) μ_rat²`:
boundary fibers, interior fibers with `D ≥ D_min` (L3.5(4)(a)) and `D < D_min` (L3.5(4)(b)), and
the uniform comparison of `∑_{a ∈ Λ_{q₀,r} ∩ B*} ν_a` with `μ_rat`. -/
theorem var_cross (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      (1 + 99 / 10 ^ 7) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((var_cross_bdry hC).and (var_cross_small hC)).and
    ((var_cross_far hC).and var_cross_numeric)
  refine H.mono fun P _ ⟨⟨hb, hs⟩, hf, hnum⟩ => ?_
  intro q s hsl
  have h1 := hb q s hsl
  have h2 := hs q s hsl
  have h3 := hf q s hsl
  -- the pointwise decomposition of the sum over `I`
  have hpt : ∀ w w' : ℤ × ℤ,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) =
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) +
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) +
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) := by
    intro w w'
    have hsd := Finset.sum_sdiff (P.Ibdry_subset q s)
      (f := fun g => P.Yab q s w g * P.Yab q s w' g)
    by_cases hA : w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1
    · by_cases hD : pairD q w w' < P.Dmin q
      · rw [if_pos hA, if_pos hA, if_pos ⟨hA.1, hA.2, hD⟩,
          if_neg (fun h => absurd h.2.2 (not_le.2 hD))]
        linarith
      · rw [if_pos hA, if_pos hA, if_neg (fun h => hD h.2.2),
          if_pos ⟨hA.1, hA.2, not_lt.1 hD⟩]
        linarith
    · rw [if_neg hA, if_neg hA, if_neg (fun h => hA ⟨h.1, h.2.1⟩),
        if_neg (fun h => hA ⟨h.1, h.2.1⟩)]
      ring
  have hsum : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) =
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
          ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) +
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
          ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) +
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
          ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) := by
    simp only [hpt, Finset.sum_add_distrib]
  rw [hsum]
  have hX : 0 ≤ ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right hnum hX
  nlinarith

/-- **L4.3 step (second moment)** (PDF pp. 33–34): diagonal, boundary fibers, interior
fibers with `D ≥ D_min` (L3.5(4)(a)) and `D < D_min` (L3.5(4)(b)), and the uniform comparison of
`∑_{a ∈ Λ_{q₀,r} ∩ B*} ν_a` with `μ_rat` give `Var_I(W_rat) ≤ 10^{−5}μ_rat²`, i.e.
`E_I[W_rat²] ≤ (1 + 10^{−5})μ_rat²`. -/
theorem lemma_4_3_step_var (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2 ≤
      (1 + 1 / 100000) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  obtain ⟨N₀, h0⟩ := EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ (10 : ℝ) ^ 8 ≤ L13 P.N 3.82) (by
    filter_upwards [eventually_LargeN, eventually_const_le_L13 ((10 : ℝ) ^ 8) (δ := 3.82)
      (by norm_num)] with N hL hK P hPN _
    subst hPN; exact ⟨hL, hK⟩)
  have H := (var_cross hC).and (lemma_4_3_step_mu hC)
  obtain ⟨N₁, h1⟩ := H
  refine ⟨max N₀ N₁, fun P hP hN q s hs => ?_⟩
  obtain ⟨hL, hK⟩ := h0 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨hcross, hmu⟩ := h1 P hP (le_trans (le_max_right _ _) hN)
  have hcr := hcross q s hs
  have hμ := hmu q s hs
  have hμ8 : (10 : ℝ) ^ 8 ≤ P.μrat q s := hK.trans hμ
  have hYm := fun w (hw : w ∈ P.Bstar q s) g => Params.Yab_mem hP hL hs hw g
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hcard0 : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  -- `∑_g W = |I| μ`
  have hSW : ∑ g ∈ P.subBlock s, P.Wrat q s g = (P.subBlock s).card * P.μrat q s := by
    have hcne : ((P.subBlock s).card : ℝ) ≠ 0 := hcard0.ne'
    unfold Params.μrat; field_simp
  -- expand the square
  have hexp : ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2 =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g := by
    calc ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2
        = ∑ g ∈ P.subBlock s, ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
            P.Yab q s w g * P.Yab q s w' g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [sq]; unfold Params.Wrat; rw [Finset.sum_mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
  -- split into diagonal and cross terms
  have hsplit : ∀ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g =
      ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g +
      ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) := by
    intro w hw
    have hpt : ∀ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g =
        (if w' = w then ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g else 0) +
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
          ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) := by
      intro w' _
      by_cases h1 : w' = w
      · subst h1; simp
      · by_cases h2 : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1
        · have hc : w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 := ⟨h1, h2⟩
          rw [if_neg h1, if_pos hc, zero_add]
        · rw [if_neg h1, if_neg (fun h => h2 h.2), zero_add]
          exact Finset.sum_eq_zero fun g _ => Params.Yab_mul_eq_zero hqp s g h2
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [if_pos hw]
  have hdiag : ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g ≤
      (P.subBlock s).card * P.μrat q s := by
    rw [← hSW]
    unfold Params.Wrat
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun w hw => ?_
    obtain ⟨h0, h1⟩ := hYm w hw g
    nlinarith
  rw [hexp, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hc1 : ((P.subBlock s).card : ℝ) * P.μrat q s ≤
      1 / 10 ^ 7 * ((P.subBlock s).card * P.μrat q s ^ 2) := by
    have h0 : (0 : ℝ) ≤ (P.subBlock s).card * P.μrat q s :=
      mul_nonneg hcard0.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hμ8 h0]
  linarith

/-- **L4.3 step (squarefree pruning)** (PDF p. 34): the expected number of
`(a, b) ∈ B*_{q₀}` with `p² ∣ z_{a,b}` for some `p ∈ P(ȳ_{a,b})` is `≪ B^{−0.9}E²_{q₀}/q₀ ≪
10^{−8}μ_rat`. -/
theorem lemma_4_3_step_prune (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
      ∑ g ∈ P.subBlock s, (P.Prune q s g : ℝ) ≤ 1 / 10 ^ 8 * P.μrat q s * (P.subBlock s).card := by
  have H := ((prune_step_pair hC).and (prune_step_sum hC)).and
    ((mu_lower_E hC).and prune_numeric_ev)
  refine H.mono fun P _ ⟨⟨hpair, hsum⟩, hlow, hnum⟩ => ?_
  intro q s hs
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  calc ∑ g ∈ P.subBlock s, (P.Prune q s g : ℝ)
      ≤ ∑ g ∈ P.subBlock s, ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          P.pruneInd q s w p g := Finset.sum_le_sum fun g _ => P.prune_le_sum q s g
    _ = ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          ∑ g ∈ P.subBlock s, P.pruneInd q s w p g :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm)
    _ ≤ ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2, ((P.subBlock s).card *
          (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun p hp => hpair q s hs w hw p hp
    _ = (P.subBlock s).card * ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          (21 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ ≤ (P.subBlock s).card * ((P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum q s hs) hI0
    _ ≤ (P.subBlock s).card * (1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 *
          (L13 P.N (-0.17) / (2 * q)))) :=
        mul_le_mul_of_nonneg_left (hnum q hs.2.1) hI0
    _ ≤ (P.subBlock s).card * (1 / 10 ^ 8 * P.μrat q s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hlow q s hs) (by norm_num)) hI0
    _ = 1 / 10 ^ 8 * P.μrat q s * (P.subBlock s).card := by ring

/-- **L4.3 step (from `W_rat` to `R_{q₀}`)** (PDF p. 34), deterministic: off `E_skew`,
every `(a, b) ∈ B*_{q₀}` with `Y_{a,b} ≠ 0` that is not pruned lies in `R_{q₀}(g₀, g₁)`, except
at most `ω(N) ≤ log₂ N` pairs with `gcd(ag₁ − bg₀, N) > 1` (by (3.2), as `ℓ > B > E²_{q₀}/q₀`);
and `Y_{a,b} ≤ 1` (Lemma 3.5(1)). -/
theorem lemma_4_3_step_det : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ g ∈ P.subBlock s, g ∈ P.Gbox → ¬ P.Eskew q g →
      P.Wrat q s g - P.Prune q s g - log P.N / log 2 ≤ (P.Rq0 g.1 g.2 q).card := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hLS g hgs hgB hsk
  subst hPN
  obtain ⟨hNB, hadm, -, -⟩ := hLS
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, hqexc, hq3N⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  have hgB' := hgB
  simp only [Params.Gbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hgB'
  obtain ⟨⟨⟨hg0, hg0'⟩, hg1, hg1'⟩, hcop, hcopN⟩ := hgB'
  have hqg : ¬ q ∣ g.1 * g.2 := fun h => hsk (Or.inl h)
  have hqg1 : ¬ q ∣ g.2 := fun h => hqg (dvd_mul_of_dvd_right h _)
  have hqN : ¬ q ∣ P.N := fun h => hq3N (dvd_mul_of_dvd_right h _)
  -- the tuned pair of `z_{a,b}` is good
  have htb : ∀ w ∈ P.Bstar q s, P.tbar q s w = P.tuned (zrat q g w) P.J ∧
      2 ^ 100 ≤ (P.tbar q s w).2 ∧ 10 ≤ (P.tbar q s w).1 := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have e := (hw'.2.2.2.2 g hgs).symm
    have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
    have hb := hT.bounds hP hL
    rw [e]
    exact ⟨rfl, hb⟩
  have hY : ∀ w ∈ P.Bstar q s, 0 ≤ P.Yab q s w g ∧ P.Yab q s w g ≤ 1 := by
    intro w hw
    obtain ⟨-, hy, hu⟩ := htb w hw
    unfold Params.Yab
    split_ifs
    · exact ⟨(Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _),
        ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  set T := (P.Bstar q s).filter fun w => P.Yab q s w g ≠ 0 with hT
  -- `W_rat ≤ |T|`
  have hWT : P.Wrat q s g ≤ T.card := by
    unfold Params.Wrat
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ w ∈ T, P.Yab q s w g ≤ ∑ _w ∈ T, (1 : ℝ) :=
          Finset.sum_le_sum fun w hw => (hY w (Finset.mem_filter.1 hw).1).2
      _ = T.card := by simp
  -- the three parts of `T`
  set PrS := (P.Bstar q s).filter fun w => P.Yab q s w g ≠ 0 ∧
    ∃ p ∈ dyadicPrimes (P.tbar q s w).2, (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w
  set BadN := T.filter fun w => Int.gcd (w.1 * g.2 - w.2 * g.1) P.N ≠ 1
  -- facts for points of `T`
  have hTfacts : ∀ w ∈ T, w ∈ P.latBoxPrim q (Params.rrat g.1 g.2 q) ∧
      (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧ 0 < wt (P.tbar q s w).2 (P.tbar q s w).1 (Params.zab g.1 g.2 q w) := by
    intro w hw
    obtain ⟨hwB, hY0⟩ := Finset.mem_filter.1 hw
    have hwB' := Finset.mem_filter.1 hwB
    unfold Params.Yab at hY0
    split_ifs at hY0 with hc
    · have hpos : 0 < wt (P.tbar q s w).2 (P.tbar q s w).1 (Params.zab g.1 g.2 q w) := by
        rcases (wt_nonneg (P.tbar q s w).2 (P.tbar q s w).1 (Params.zab g.1 g.2 q w)).lt_or_eq with h | h
        · exact h
        · exfalso; apply hY0; rw [← h]; simp
      refine ⟨?_, hc.2, hpos⟩
      simp only [Params.latBoxPrim, Params.latBox, Finset.mem_filter]
      exact ⟨⟨hwB'.1, inLam_rrat hqp hqg1 hc.2⟩, hwB'.2.1⟩
    · exact absurd rfl hY0
  have hsub : T ⊆ P.Rq0 g.1 g.2 q ∪ PrS ∪ BadN := by
    intro w hw
    by_cases hb : w ∈ BadN
    · exact Finset.mem_union_right _ hb
    by_cases hp : w ∈ PrS
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    obtain ⟨hlat, hdvd, hpos⟩ := hTfacts w hw
    have hgcd : Int.gcd (w.1 * g.2 - w.2 * g.1) P.N = 1 := by
      by_contra h; exact hb (Finset.mem_filter.2 ⟨hw, h⟩)
    -- the tuned pair of `z` is `tbar`
    have hzq : ((Params.zab g.1 g.2 q w : ℤ) : ℚ) = zrat q g w := by
      unfold Params.zab zrat
      rw [Int.cast_div hdvd (by exact_mod_cast hqp.ne_zero)]; push_cast; rfl
    have htz : P.tuned ((Params.zab g.1 g.2 q w : ℤ) : ℚ) P.J = P.tbar q s w := by
      rw [hzq]; exact ((htb w (Finset.mem_filter.1 hw).1).1).symm
    simp only [Params.Rq0, Finset.mem_filter]
    refine ⟨hlat, hgcd, ?_, ?_⟩
    · rw [htz]; exact hpos
    · intro p hpd
      rw [htz] at hpd
      by_contra hf
      push Not at hf
      have hz0 : 0 < Params.zab g.1 g.2 q w := by
        by_contra h; unfold wt at hpos; rw [if_neg h] at hpos; exact lt_irrefl _ hpos
      have hpp : p.Prime := (Finset.mem_filter.1 hpd).2
      have hd : p ^ 2 ∣ (Params.zab g.1 g.2 q w).toNat :=
        (hpp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
      have hd' : (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ ((Params.zab g.1 g.2 q w).toNat : ℤ) := Int.natCast_dvd_natCast.2 hd
        rwa [Int.toNat_of_nonneg hz0.le, Nat.cast_pow] at this
      exact hp (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2,
        p, hpd, hd'⟩)
  -- `|BadN| ≤ ω(N)` by (3.2)
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  have hN0 : P.N ≠ 0 := by have := hP.four_le_N; omega
  have he4 : exp (4 * (P.Λ13h : ℝ)) ≤ P.B := by
    have hBw := (Params.expWin_bounds hP.B_win).1
    have : exp (4 * (P.Λ13h : ℝ)) * 2 + 2 ≤ exp (18 * (P.Λ13h : ℝ)) := by
      have h14 : exp (18 * (P.Λ13h : ℝ)) = exp (4 * (P.Λ13h : ℝ)) * exp (14 * (P.Λ13h : ℝ)) := by
        rw [← exp_add]; ring_nf
      have : 4 ≤ exp (14 * (P.Λ13h : ℝ)) := by linarith [add_one_le_exp (14 * (P.Λ13h : ℝ))]
      have : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
      nlinarith
    linarith
  have hpick : ∀ w ∈ BadN, ∃ p ∈ P.N.primeFactors, (p : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := by
    intro w hw
    have hg := (Finset.mem_filter.1 hw).2
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpz : (p : ℤ) ∣ ((Int.gcd (w.1 * g.2 - w.2 * g.1) P.N : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 hpg
    have h1 : (p : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := hpz.trans (Int.gcd_dvd_left _ _)
    have h2 : p ∣ P.N := Int.natCast_dvd_natCast.1 (hpz.trans (Int.gcd_dvd_right _ _))
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, h2, hN0⟩, h1⟩
  choose! pk hpk using hpick
  have hinj : Set.InjOn pk (BadN : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    have hw0 := (hTfacts w (Finset.mem_filter.1 hw).1).1
    have hw0' := (hTfacts w' (Finset.mem_filter.1 hw').1).1
    obtain ⟨hpm, hpd⟩ := hpk w hw
    obtain ⟨-, hpd'⟩ := hpk w' hw'
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpN := Nat.dvd_of_mem_primeFactors hpm
    have hpB : P.B < pk w := hNB _ hpp hpN
    have hmq : Nat.Coprime (pk w) q :=
      (Nat.coprime_primes hpp hqp).2 (fun h => hqN (h ▸ hpN))
    have hmg : Nat.Coprime (pk w) g.2 := by
      refine (Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => ?_
      have h1 : pk w ∣ Nat.gcd (g.1 * g.2) (3 * P.N) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right h g.1) (dvd_mul_of_dvd_right hpN 3)
      rw [hcopN] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    rw [heq] at hpd
    rw [← heq] at hpd'
    have hbig := Params.five_Efun_sq_lt hP hL1 hqp hBq hq2
      (m := pk w) (le_trans he4 (by exact_mod_cast hpB.le))
    exact Params.latBoxPrim_eq_of_dvd hw0 hw0' hmq hmg (by rwa [heq]) hpd' hbig
  have hcardB : BadN.card ≤ P.N.primeFactors.card :=
    Finset.card_le_card_of_injOn pk (fun w hw => (hpk w hw).1) hinj
  have hω := card_primeFactors_mul_log_two_le P.N
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hB' : (BadN.card : ℝ) ≤ log P.N / log 2 := by
    rw [le_div_iff₀ hl2]
    have : (BadN.card : ℝ) ≤ P.N.primeFactors.card := by exact_mod_cast hcardB
    nlinarith
  -- assembly
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcard' : (T.card : ℝ) ≤ (P.Rq0 g.1 g.2 q).card + P.Prune q s g + BadN.card := by
    unfold Params.Prune; exact_mod_cast hcard
  linarith


/-! ### Slope-bin clustering (depth 2) -/

namespace Params

variable (P : Params)

open Classical in
/-- `N_α^{bad}`: the points of `R_{q₀}(g₀,g₁)` in the slope bin `K_α` with `a` divisible by some
`f ∈ S_bad` (i.e. `(a,b) ∈ B_bad-a`). -/
noncomputable def binBad (g₀ g₁ q α : ℕ) : ℕ :=
  ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card

open Classical in
/-- `N_α^{good}`: the same off `B_bad-a`. -/
noncomputable def binGood (g₀ g₁ q α : ℕ) : ℕ :=
  ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card

theorem binCount_le (g₀ g₁ q α : ℕ) :
    P.binCount g₀ g₁ q α ≤ P.binGood g₀ g₁ q α + P.binBad g₀ g₁ q α := by
  classical
  unfold binCount binGood binBad
  refine le_trans (Finset.card_le_card (t :=
    ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∪
    ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1)) ?_)
    (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  by_cases h : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h⟩)

end Params

/-- `∑_{|α−β| ≤ 1} a_α a_β ≤ 3 ∑_α a_α²`. -/
theorem adj_aux (M : ℕ) (a : ℕ → ℝ) :
    ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a α * a β else 0) ≤ 3 * ∑ α ∈ Finset.range M, a α ^ 2 := by
  classical
  have hnbR : ∀ α : ℕ, (((Finset.range M).filter fun β => α ≤ β + 1 ∧ β ≤ α + 1).card : ℝ)
      ≤ 3 := by
    intro α
    have hs : ((Finset.range M).filter fun β => α ≤ β + 1 ∧ β ≤ α + 1) ⊆
        Finset.Icc (α - 1) (α + 1) := by
      intro β hβ
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hβ
      rw [Finset.mem_Icc]; omega
    have h2 := Finset.card_le_card hs
    rw [Nat.card_Icc] at h2
    have h3 : α + 1 + 1 - (α - 1) ≤ 3 := by omega
    exact_mod_cast h2.trans h3
  have hnbC : ∀ β : ℕ, (((Finset.range M).filter fun α => α ≤ β + 1 ∧ β ≤ α + 1).card : ℝ)
      ≤ 3 := by
    intro β
    have hs : ((Finset.range M).filter fun α => α ≤ β + 1 ∧ β ≤ α + 1) ⊆
        Finset.Icc (β - 1) (β + 1) := by
      intro α hα
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hα
      rw [Finset.mem_Icc]; omega
    have h2 := Finset.card_le_card hs
    rw [Nat.card_Icc] at h2
    have h3 : β + 1 + 1 - (β - 1) ≤ 3 := by omega
    exact_mod_cast h2.trans h3
  have hrow : ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0) ≤
      3 / 2 * ∑ α ∈ Finset.range M, a α ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hnbR α) (show 0 ≤ a α ^ 2 / 2 by positivity)
    linarith
  have hcol : ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0) ≤
      3 / 2 * ∑ α ∈ Finset.range M, a α ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hnbC β) (show 0 ≤ a β ^ 2 / 2 by positivity)
    linarith
  calc ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
        (if α ≤ β + 1 ∧ β ≤ α + 1 then a α * a β else 0)
      ≤ ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
        ((if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0) +
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0)) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        by_cases h : α ≤ β + 1 ∧ β ≤ α + 1
        · rw [if_pos h, if_pos h, if_pos h]
          nlinarith [sq_nonneg (a α - a β)]
        · rw [if_neg h, if_neg h, if_neg h]; simp
    _ = (∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0)) +
        (∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 3 * ∑ α ∈ Finset.range M, a α ^ 2 := by linarith

namespace Params

variable (P : Params)

theorem adjSum_le (g₀ g₁ q : ℕ) :
    P.adjSum g₀ g₁ q ≤ 3 * ∑ α ∈ Finset.range P.Mbins, ((P.binCount g₀ g₁ q α : ℕ) : ℝ) ^ 2 :=
  adj_aux P.Mbins (fun α => ((P.binCount g₀ g₁ q α : ℕ) : ℝ))

end Params

/-- Converse of `inLam_rrat`: `(a, b) ∈ Λ_{q, r^{rat}}` gives `q ∣ a g₁ − b g₀`. -/
theorem lam_rrat_dvd {q g₀ g₁ : ℕ} (hq : q.Prime) (hg : ¬ q ∣ g₁) {w : ℤ × ℤ}
    (h : Params.InLam q (Params.rrat g₀ g₁ q) w) : (q : ℤ) ∣ w.1 * g₁ - w.2 * g₀ := by
  have := Fact.mk hq
  have h' : (q : ℤ) ∣ w.1 - (Params.rrat g₀ g₁ q : ℤ) * w.2 := h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h' ⊢
  push_cast at h' ⊢
  have hg1 : (g₁ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hg
  unfold Params.rrat at h'
  rw [ZMod.natCast_zmod_val] at h'
  have hinv := mul_inv_cancel₀ hg1
  linear_combination (g₁ : ZMod q) * h' + ((g₀ : ZMod q) * w.2) * hinv

/-- Counting the pairs `(g₀, g₁) ∈ A × B` with `q ∣ a g₁ − b g₀`, for `B` of diameter `≤ D`,
`q ≤ D ≤ |B|` and `q ∤ a`: at most `2|A||B|/q`. -/
theorem count_fibre {A B : Finset ℕ} {D q : ℕ} (hq : 0 < q) (hqD : q ≤ D)
    (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D) (hDB : D ≤ B.card) {a b : ℤ}
    (hc : IsCoprime (q : ℤ) a) :
    (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1).card : ℝ) ≤
      2 * ((A ×ˢ B).card : ℝ) / q := by
  classical
  have h1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1).card =
      ∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have h2 : ∀ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card ≤ D / q + 1 :=
    fun x _ => fiber_card_le hq hB hc x
  have h3 : ∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card ≤
      A.card * (D / q + 1) := by
    calc _ ≤ ∑ x ∈ A, (D / q + 1) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h5 := nat_div_add_one_le hq hqD
  have hDB' : (D : ℝ) ≤ B.card := by exact_mod_cast hDB
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [h1]
  calc ((∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card : ℕ) : ℝ)
      ≤ (A.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast h3
    _ ≤ (A.card : ℝ) * (2 * (D : ℝ) / q) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    _ ≤ (A.card : ℝ) * (2 * (B.card : ℝ) / q) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact div_le_div_of_nonneg_right (by linarith) hq0.le
    _ = 2 * ((A ×ˢ B).card : ℝ) / q := by rw [Finset.card_product]; push_cast; ring

namespace Params

variable (P : Params)

open Classical in
/-- Pointwise bound for the bad slope-bin part: for `q ∤ g₀g₁` and `r^{rat}` non-skewed,
`∑_α N_{α,bad}² ≤ (E²/(31q)) · #{(a,b) ∈ B_q ∩ B_{bad-a} : q ∣ a g₁ − b g₀}`
(`N_{α,bad} ≤ |Λ ∩ B_q| ≤ E²/(31q)` and the bins are disjoint). -/
theorem binBad_sq_le (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {g : ℕ × ℕ} (hqp : q.Prime)
    (hq2 : q ≤ P.Q0) (hBq : P.B < q) (hnd : ¬ q ∣ g.1 * g.2)
    (hns : P.NonSkewed q (rrat g.1 g.2 q)) :
    ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := by
  classical
  have hg2 : ¬ q ∣ g.2 := fun h => hnd (dvd_mul_of_dvd_right h _)
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℤ × ℤ),
      T = (P.Rq0 g.1 g.2 q).filter fun w => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 := ⟨_, rfl⟩
  have hTR : ∀ w ∈ T, w ∈ P.latBoxPrim q (rrat g.1 g.2 q) ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 := by
    intro w hw
    rw [hT, Finset.mem_filter] at hw
    exact ⟨(Finset.mem_filter.1 hw.1).1, hw.2⟩
  have hTlat : T ⊆ P.latBox q (rrat g.1 g.2 q) := by
    intro w hw
    exact (Finset.mem_filter.1 (hTR w hw).1).1
  have hTsub : T ⊆ (P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
      (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := by
    intro w hw
    obtain ⟨h1, h2⟩ := hTR w hw
    obtain ⟨hB, hLam, -⟩ := Params.mem_latBoxPrim h1
    exact Finset.mem_filter.2 ⟨hB, h2, lam_rrat_dvd hqp hg2 hLam⟩
  have hK : (T.card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) :=
    (Nat.cast_le.2 (Finset.card_le_card hTlat)).trans
      (latBox_two_sided hP hL hqp hBq hq2 hns).2
  have hx : ∀ α, P.binBad g.1 g.2 q α = (T.filter fun w => P.slopeBin w = α).card := by
    intro α
    unfold Params.binBad
    congr 1
    ext w
    simp only [Finset.mem_filter, hT]
    tauto
  have hxT : ∀ α, P.binBad g.1 g.2 q α ≤ T.card := fun α => by
    rw [hx α]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum : ∑ α ∈ Finset.range P.Mbins, P.binBad g.1 g.2 q α ≤ T.card := by
    simp_rw [hx]
    calc ∑ α ∈ Finset.range P.Mbins, (T.filter fun w => P.slopeBin w = α).card
        = ∑ α ∈ Finset.range P.Mbins, ∑ w ∈ T, if P.slopeBin w = α then 1 else 0 :=
          Finset.sum_congr rfl fun α _ => Finset.card_filter _ _
      _ = ∑ w ∈ T, ∑ α ∈ Finset.range P.Mbins, if P.slopeBin w = α then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ T, 1 := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_ite_eq]; split_ifs <;> simp
      _ = T.card := by simp
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  calc ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2
      ≤ ∑ α ∈ Finset.range P.Mbins, (P.Efun q : ℝ) ^ 2 / (31 * q) *
          ((P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.2 (hxT α)).trans hK) (Nat.cast_nonneg _)
    _ = (P.Efun q : ℝ) ^ 2 / (31 * q) *
          ((∑ α ∈ Finset.range P.Mbins, P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsum) hK0
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card hTsub)) hK0

end Params

open Classical in
/-- **L4.3 sub-step (bad slope-bin part)** (PDF p. 34): on `{q₀ ∤ g₀g₁, r^{rat} ∈
F^{ns}}`, `E_I[∑_α N_{α,bad}²] ≤ (E_I #{(a,b) ∈ B_bad-a ∩ Λ_{q₀,r}})² ≤ L_N(1/3,−9.0)(E²/q₀)²
≤ L_N(1/3,−8.5) μ_rat²`. Proof: pointwise `∑_α N_{α,bad}² ≤ (E²/(31q₀)) · #{(a,b) ∈ B_bad-a :
q₀ ∣ ag₁ − bg₀}` (`binBad_sq_le`), swap the sums, count the `g ∈ I` on each line
(`count_fibre`), `|B_bad-a| ≤ L_N(1/3,−9.1)E²` (`mu_card_bada_L13`), and `μ_rat ≥ E²L_N(1/3,−0.17)
/(200q₀)` (`mu_lower_E`). -/
theorem bins_bad (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      L13 P.N (-8.5) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  obtain ⟨N₁, h1⟩ := mu_card_bada_L13 hC
  obtain ⟨N₂, h2⟩ := mu_lower_E hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      (80000 / 31 : ℝ) * L13 P.N (-9.1) ≤ L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2) (by
    filter_upwards [eventually_LargeN,
      eventually_const_mul_L13_le (80000 / 31) (a := -9.1) (b := -8.84) (by norm_num)]
      with N hL hK P hPN _
    subst hPN
    refine ⟨hL, ?_⟩
    have e : L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2 = L13 P.N (-8.84) := by
      rw [sq, L13_mul, L13_mul]; norm_num
    rw [e]; exact hK)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  obtain ⟨hL, hnum⟩ := h3 P hP hN3
  have hBd := h1 P hP hN1 q s hs
  have hμ := h2 P hP hN2 q s hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hEq := Params.Efun_lt hP hL hBq hq2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have ha : 0 < L13 P.N (-0.17) := by unfold L13; exact exp_pos _
  have hLb : 0 ≤ L13 P.N (-9.1) := by unfold L13; exact (exp_pos _).le
  have hLm : 0 ≤ L13 P.N (-8.5) := by unfold L13; exact (exp_pos _).le
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  -- the number of `g ∈ I` on each line `q ∣ a g₁ − b g₀`
  have hcount : ∀ w ∈ P.Bq q,
      (((P.subBlock s).filter fun g : ℕ × ℕ => (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℝ) ≤
        2 * ((P.subBlock s).card : ℝ) / q := by
    intro w hw
    obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw
    have hw1pos : 0 < w.1 := by
      have : (0 : ℝ) < w.1 := by linarith
      exact_mod_cast this
    have hwq : w.1 < (q : ℤ) := by
      have : (w.1 : ℝ) < q := by linarith
      exact_mod_cast this
    have hqa : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq)
    have hcop : IsCoprime (q : ℤ) w.1 :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hqp).irreducible).2 hqa
    have := count_fibre (A := P.block s.1) (B := P.block s.2) (D := (P.G + 1) / P.nG)
      hqp.pos hqD (fun x hx y hy hxy => Params.block_diam hx hy hxy)
      (Params.block_card_ge hs2) (b := w.2) hcop
    simpa only [Params.subBlock] using this
  -- pointwise bound
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [if_pos hc]
      have hE := hc.2
      unfold Params.Eskew at hE
      rw [not_or, not_not] at hE
      exact Params.binBad_sq_le P hP hL hqp hq2 hBq hE.1 hE.2
    · rw [if_neg hc]; positivity
  -- swapping the sums
  have hswap : ∑ g ∈ P.subBlock s,
      ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) ≤
      (((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) *
        (2 * ((P.subBlock s).card : ℝ) / q) := by
    have e1 : ∀ g ∈ P.subBlock s,
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) =
        ∑ w ∈ P.Bq q, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0) := by
      intro g _
      rw [Finset.natCast_card_filter]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    calc ∑ w ∈ P.Bq q, ∑ g ∈ P.subBlock s, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0)
        ≤ ∑ w ∈ P.Bq q, (if ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 then
            2 * ((P.subBlock s).card : ℝ) / q else 0) := by
          refine Finset.sum_le_sum fun w hw => ?_
          by_cases hA : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
          · rw [if_pos hA]
            have e : ∑ g ∈ P.subBlock s, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
                (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0) =
                (((P.subBlock s).filter fun g : ℕ × ℕ =>
                  (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℝ) := by
              rw [Finset.natCast_card_filter]
              exact Finset.sum_congr rfl fun g _ => by simp [hA]
            rw [e]; exact hcount w hw
          · rw [if_neg hA]
            refine le_of_eq (Finset.sum_eq_zero fun g _ => ?_)
            simp [hA]
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- numerics
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  have hm0 : 0 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) :=
    mul_nonneg (by positivity) (div_nonneg ha.le (by positivity))
  have hμ2 : ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) ^ 2 ≤ P.μrat q s ^ 2 :=
    pow_le_pow_left₀ hm0 hμ 2
  have hT0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 := by positivity
  have hTI : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 * ((P.subBlock s).card : ℝ) / 40000 := by
    positivity
  calc ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑ g ∈ P.subBlock s, (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := Finset.sum_le_sum hpt
    _ = (P.Efun q : ℝ) ^ 2 / (31 * q) * ∑ g ∈ P.subBlock s,
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) *
          (2 * ((P.subBlock s).card : ℝ) / q)) := mul_le_mul_of_nonneg_left hswap hK0
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) *
        (L13 P.N (-9.1) * (P.Efun q : ℝ) ^ 2 * (2 * ((P.subBlock s).card : ℝ) / q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBd (by positivity)) hK0
    _ = 80000 / 31 * L13 P.N (-9.1) * (((P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 *
          ((P.subBlock s).card : ℝ)) / 40000) := by ring
    _ ≤ L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2 * (((P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 *
          ((P.subBlock s).card : ℝ)) / 40000) := mul_le_mul_of_nonneg_right hnum hTI
    _ = L13 P.N (-8.5) * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) ^ 2 *
          ((P.subBlock s).card : ℝ) := by ring
    _ ≤ L13 P.N (-8.5) * P.μrat q s ^ 2 * (P.subBlock s).card := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2 hLm) hI0

/-- `1 ≤ M_bins ≤ e^{Λ_{1/3}(N)}`. -/
theorem Mbins_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (1 : ℝ) ≤ P.Mbins ∧ (P.Mbins : ℝ) ≤ exp (Lambda13 (P.N : ℝ)) := by
  obtain ⟨hM1, hM2⟩ := Params.expWin_bounds hP.Mbins_win
  have hΛ := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hxl : (1000 : ℝ) ≤ 19 / 100 * (P.Λ13h : ℝ) := by linarith [hΛ.1]
  have hex := add_one_le_exp (19 / 100 * (P.Λ13h : ℝ))
  refine ⟨by linarith, ?_⟩
  have e : exp (Lambda13 (P.N : ℝ)) = exp (19 / 100 * (P.Λ13h : ℝ)) *
      exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; congr 1; ring
  have h3 : (3 : ℝ) ≤ exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ)) := by
    have := add_one_le_exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ))
    linarith [hΛ.2]
  have hpos := exp_pos (19 / 100 * (P.Λ13h : ℝ))
  rw [e]
  have := mul_le_mul_of_nonneg_left h3 hpos.le
  linarith

open Classical in
/-- **L4.3 depth-3 leaf (diagonal of the good bins)** (PDF p. 34): the diagonal
`a₁ = a₂` of `E_I[∑_α N_{α,good}²]` is `E_I[∑_α N_{α,good}] ≤ (ln N)^8 μ_rat` (each `a ∈ R_{q₀}`
satisfies `1 ≤ 4u_cap ∑_{(y,u) ∈ C_a} w̃_{y,u}(z_a)` over the `≤ 16` candidate tuned pairs, and the
`ν`'s agree within `(ln N)^5`). -/
-- UNCHECKED statement.
theorem bins_good_diag (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) ≤
      (log (P.N : ℝ)) ^ 8 * P.μrat q s * (P.subBlock s).card := by
  sorry

open Classical in
/-- **L4.3 depth-3 leaf (off-diagonal of the good bins)** (PDF pp. 34–35):
`E_I[∑_α N_{α,good}(N_{α,good} − 1)] ≤ (ln N)^{13} M_bins^{−1} μ_rat²`: ordered pairs of distinct
points of `R_{q₀}(g₀,g₁) ∖ B_{bad-a}` in one slope bin (each bin has `≤ 1 + E²/(q₀M_bins)` lattice
points, so `≤ 2E²/(q₀M_bins)` partners per point); boundary fibres contribute
`≤ L_N(1/3,−0.01)M_bins^{-1}μ_rat²` and interior fibres, by Lemma 3.5(4)(b) with `u' = 2` and
comparability Lemma 3.5(3), `≤ (ln N)^{12}M_bins^{-1}μ_rat²`. -/
-- UNCHECKED statement.
theorem bins_good_off (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) ≤
      (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  sorry

open Classical in
/-- **L4.3 sub-step (good slope-bin part)** (PDF pp. 34–35): `∑_α N_{α,good}² =
∑_α N_{α,good}(N_{α,good} − 1) + ∑_α N_{α,good}`: the off-diagonal part (`bins_good_off`) and the
diagonal (`bins_good_diag`, absorbed since `M_bins ≤ μ_rat`) give `≤ (ln N)^{14} M_bins^{-1}μ_rat²`. -/
theorem bins_good (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  have H := (((bins_good_diag hC).and (bins_good_off hC)).and (lemma_4_3_step_mu hC)).and
    Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hd, ho⟩, hμ⟩, hL⟩ => ?_
  intro q s hs
  have h1 := hd q s hs
  have h2 := ho q s hs
  have hμ3 := hμ q s hs
  obtain ⟨hM1, hM2⟩ := Mbins_bounds hP hL
  have hMpos : (0 : ℝ) < P.Mbins := by linarith
  have hMμ : (P.Mbins : ℝ) ≤ P.μrat q s := by
    refine hM2.trans (le_trans ?_ hμ3)
    unfold L13
    exact exp_le_exp.2 (by nlinarith [hL.lam])
  have hμpos : 0 < P.μrat q s := by linarith
  have ht : (2 : ℝ) ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) +
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [if_pos hc, if_pos hc, if_pos hc, ← Finset.sum_add_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun α _ => by ring)
    · rw [if_neg hc, if_neg hc, if_neg hc]; simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h2 h1).trans ?_
  have ht8 : (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 8 := pow_nonneg (by linarith) 8
  have key1 : (log (P.N : ℝ)) ^ 8 * P.μrat q s ≤
      (log (P.N : ℝ)) ^ 8 / (P.Mbins : ℝ) * P.μrat q s ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
    nlinarith [mul_le_mul_of_nonneg_left hMμ (mul_nonneg ht8 hμpos.le)]
  have key2 : (log (P.N : ℝ)) ^ 13 + (log (P.N : ℝ)) ^ 8 ≤ (log (P.N : ℝ)) ^ 14 := by
    have h8 : (log (P.N : ℝ)) ^ 8 ≤ (log (P.N : ℝ)) ^ 13 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h14 : (log (P.N : ℝ)) ^ 14 = log (P.N : ℝ) * (log (P.N : ℝ)) ^ 13 := by ring
    have h13 : 0 < (log (P.N : ℝ)) ^ 13 := pow_pos (by linarith) 13
    nlinarith
  calc (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card +
        (log (P.N : ℝ)) ^ 8 * P.μrat q s * (P.subBlock s).card
      ≤ (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card +
        (log (P.N : ℝ)) ^ 8 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right key1 hI0)
    _ = ((log (P.N : ℝ)) ^ 13 + (log (P.N : ℝ)) ^ 8) / (P.Mbins : ℝ) * P.μrat q s ^ 2 *
        (P.subBlock s).card := by ring
    _ ≤ (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right key2 hMpos.le) (sq_nonneg _)) hI0

theorem bins_numeric : EvParams fun P =>
    6 * (L13 P.N (-8.5) + (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ)) ≤ L13 P.N (-0.185) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_const_mul_L13_le 24 (a := -8.5) (b := -0.185) (by norm_num),
    eventually_polylog_mul_L13_le 192 14 (a := -0.19) (b := -0.185) (by norm_num)]
    with N hL h1 h2 P hPN hP
  subst hPN
  have hlam := hL.lam
  have hlogN := hL.logN
  obtain ⟨hM1, -⟩ := Params.expWin_bounds hP.Mbins_win
  have hΛ := (abs_le.1 hP.Λ13h_near).1
  have e1 : exp (0.19 * Lambda13 (P.N : ℝ)) * exp (-0.19) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have e2 : (0.81 : ℝ) ≤ exp (-0.19) := by linarith [add_one_le_exp (-0.19 : ℝ)]
  have hE : (100 : ℝ) ≤ exp (0.19 * Lambda13 (P.N : ℝ)) := by
    linarith [add_one_le_exp (0.19 * Lambda13 (P.N : ℝ))]
  have hE0 := exp_pos (0.19 * Lambda13 (P.N : ℝ))
  have hMb : (3 / 10) * exp (0.19 * Lambda13 (P.N : ℝ)) ≤ (P.Mbins : ℝ) := by
    have := mul_le_mul_of_nonneg_left e2 hE0.le
    linarith
  have hMpos : (0 : ℝ) < P.Mbins := by linarith
  have hL19 : L13 P.N (-0.19) * exp (0.19 * Lambda13 (P.N : ℝ)) = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; exact exp_pos _
  have hlog0 : (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 14 := pow_nonneg (by linarith) 14
  have hdiv : (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) ≤ 10 / 3 * ((log (P.N : ℝ)) ^ 14 * L13 P.N (-0.19)) := by
    rw [div_le_iff₀ hMpos]
    have h3 := mul_le_mul_of_nonneg_left hMb hL19pos.le
    have h4 := mul_le_mul_of_nonneg_left h3 hlog0
    have h5 : (log (P.N : ℝ)) ^ 14 * (L13 P.N (-0.19) * exp (0.19 * Lambda13 (P.N : ℝ))) =
        (log (P.N : ℝ)) ^ 14 := by rw [hL19, mul_one]
    linarith
  have hpow : (log (P.N : ℝ)) ^ 14 ≤ (log (P.N : ℝ) + 1) ^ 14 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 14
  have h5b := mul_le_mul_of_nonneg_right hpow hL19pos.le
  have hL185 : 0 < L13 P.N (-0.185) := by unfold L13; exact exp_pos _
  linarith

open Classical in
/-- **L4.3 step (slope bins)** (PDF pp. 34–35): `∑_{|α−β|≤1} N_αN_β ≤ 3∑ N_α²`, split
`N_α` over `B_bad-a`; the bad part has `E_I ≤ L_N(1/3,−8.5)μ_rat²`; the good part, expanded
over the `≤ 16` candidate tuned pairs (diagonal, boundary fibers, interior fibers by
L3.5(4)(b)), gives `E_I[3∑N_α²] ≤ (ln N)^{15}M_bins^{−1}μ_rat² ≤ L_N(1/3,−0.185)μ_rat²`. -/
theorem lemma_4_3_step_bins (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
      ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0) ≤
        L13 P.N (-0.185) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  have H := ((bins_bad hC).and (bins_good hC)).and bins_numeric
  refine H.mono fun P _ ⟨⟨hB, hG⟩, hnum⟩ => ?_
  intro q s hs
  have hb := hB q s hs
  have hg := hG q s hs
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0) ≤
      6 * ((if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
          ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) +
        (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
          ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0)) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [if_pos hc, if_pos hc, if_pos hc]
      refine (P.adjSum_le g.1 g.2 q).trans ?_
      have h1 : ∀ α ∈ Finset.range P.Mbins, ((P.binCount g.1 g.2 q α : ℕ) : ℝ) ^ 2 ≤
          2 * (((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 + ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2) := by
        intro α _
        have h' : ((P.binCount g.1 g.2 q α : ℕ) : ℝ) ≤
            ((P.binGood g.1 g.2 q α : ℕ) : ℝ) + ((P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
          exact_mod_cast P.binCount_le g.1 g.2 q α
        have h0 : (0 : ℝ) ≤ ((P.binCount g.1 g.2 q α : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 := mul_self_le_mul_self h0 h'
        nlinarith [h2, sq_nonneg (((P.binGood g.1 g.2 q α : ℕ) : ℝ) -
          ((P.binBad g.1 g.2 q α : ℕ) : ℝ))]
      have := Finset.sum_le_sum h1
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
      linarith
    · rw [if_neg hc, if_neg hc, if_neg hc]; simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hX : 0 ≤ P.μrat q s ^ 2 * ((P.subBlock s).card : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_right hnum hX
  nlinarith [h4, hb, hg]

/-- **L4.3 step (numerics)**. -/
theorem lemma_4_3_step_numeric : EvParams fun P =>
    2 * L13 P.N 3.80 ≤ L13 P.N 3.82 ∧ 8 * (log P.N / log 2) ≤ L13 P.N 3.82 ∧
      40000 * L13 P.N (-0.005) ≤ 1 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_L13_le 2 (a := 3.80) (b := 3.82) (by norm_num),
    polylog_le_L13 (8 / log 2) 1 (δ := 3.82) (by norm_num),
    eventually_polylog_L13_le 40000 0 (ε := 0.005) (η := 1) (by norm_num) (by norm_num),
    eventually_log_ge 0] with N h1 h2 h3 h4 P hPN _
  subst hPN
  refine ⟨h1, ?_, by simpa using h3⟩
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  calc 8 * (log (P.N : ℝ) / log 2) = 8 / log 2 * log (P.N : ℝ) := by ring
    _ ≤ 8 / log 2 * (log (P.N : ℝ) + 1) ^ 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ L13 P.N 3.82 := h2

/-! ### Assembly -/

namespace Params

variable {P : Params}

theorem adjSum_nonneg (g₀ g₁ q : ℕ) : 0 ≤ P.adjSum g₀ g₁ q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem blockIdx_lt {g : ℕ} (hg : g ∈ Finset.Icc P.G (2 * P.G)) : P.blockIdx g < P.nG := by
  rw [Finset.mem_Icc] at hg
  unfold blockIdx
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  calc (g - P.G) * P.nG < (P.G + 1) * P.nG := Nat.mul_lt_mul_of_pos_right (by omega) nG_pos
    _ = P.nG * (P.G + 1) := mul_comm _ _

theorem G0_filter_block (s : ℕ × ℕ) :
    P.G0.filter (fun g => (P.blockIdx g.1, P.blockIdx g.2) = s) = P.subBlock s := by
  ext ⟨a, b⟩
  simp only [G0, subBlock, block, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
  tauto

open Classical in
/-- Counting over `G₀` is counting over the sub-blocks. -/
theorem card_G0_filter (p : ℕ × ℕ → Prop) :
    ((P.G0.filter p).card : ℝ) =
      ∑ s ∈ Finset.range P.nG ×ˢ Finset.range P.nG, (((P.subBlock s).filter p).card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => (P.blockIdx g.1, P.blockIdx g.2))
    (t := Finset.range P.nG ×ˢ Finset.range P.nG)]
  · push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← G0_filter_block, Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext g; simp only [and_comm]
  · intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hg).1
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (blockIdx_lt h1),
      Finset.mem_range.2 (blockIdx_lt h2)⟩

end Params

-- The local assembly (union bound, Chebyshev, three Markov steps) is one long proof.
set_option maxHeartbeats 400000 in
open Classical in
/-- **L4.3 local statement** (PDF p. 32): for admissible `q₀` and a sub-block `I`,
`Pr_I[(g₀, g₁) ∈ G_box and (q₀ ∣ g₀g₁ or q₀ ∉ Q₀(g₀, g₁))] ≤ 1/300`. -/
theorem lemma_4_3_local (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    300 * (((P.subBlock s).filter (P.Fail q)).card : ℝ) ≤ (P.subBlock s).card := by
  have H := ((lemma_4_3_step_skew.and (lemma_4_3_step_mu hC)).and
    ((lemma_4_3_step_var hC).and (lemma_4_3_step_prune hC))).and
    ((lemma_4_3_step_det.and (lemma_4_3_step_bins hC)).and lemma_4_3_step_numeric)
  refine H.mono fun P _ ⟨⟨⟨hskew, hmu⟩, hvar, hprune⟩, ⟨hdet, hbins⟩, n1, n2, n3⟩ => ?_
  intro q s hset
  set I := P.subBlock s with hI
  set μ := P.μrat q s with hμ
  set W := P.Wrat q s with hW
  set Lb := L13 P.N (-0.18) with hLb
  have hμL := hmu q s hset
  have hμpos : 0 < μ := lt_of_lt_of_le (exp_pos _) hμL
  have hLbpos : 0 < Lb := exp_pos _
  -- `I` is nonempty, and `∑ W = |I| μ`
  have hIpos : (0 : ℝ) < I.card := by
    rcases Nat.eq_zero_or_pos I.card with h | h
    · exfalso
      have : μ = 0 := by rw [hμ, Params.μrat, ← hI, h]; simp
      linarith
    · exact_mod_cast h
  have hsumW : ∑ g ∈ I, W g = I.card * μ := by
    rw [hμ, Params.μrat, ← hI, ← hW]; field_simp
  -- the four bad events
  set p1 : ℕ × ℕ → Prop := P.Eskew q
  set p2 : ℕ × ℕ → Prop := fun g => W g < 3 / 4 * μ
  set p3 : ℕ × ℕ → Prop := fun g => μ / 8 < P.Prune q s g
  set p4 : ℕ × ℕ → Prop := fun g =>
    (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ Lb * (μ / 2) ^ 2 < P.adjSum g.1 g.2 q
  have hsub : I.filter (P.Fail q) ⊆
      ((I.filter p1 ∪ I.filter p2) ∪ I.filter p3) ∪ I.filter p4 := by
    intro g hg
    obtain ⟨hgI, hF⟩ := Finset.mem_filter.1 hg
    by_cases h1 : p1 g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hgI, h1⟩)))
    by_cases h2 : p2 g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h2⟩)))
    by_cases h3 : p3 g
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h3⟩))
    by_cases h4 : p4 g
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h4⟩)
    exfalso
    obtain ⟨hgG, hF⟩ := hF
    have hsk : ¬ P.Eskew q g := h1
    have h2 : 3 / 4 * μ ≤ W g := not_lt.1 h2
    have h3 : (P.Prune q s g : ℝ) ≤ μ / 8 := not_lt.1 h3
    have h4 : P.adjSum g.1 g.2 q ≤ Lb * (μ / 2) ^ 2 := not_lt.1 fun h => h4 ⟨⟨hgG, hsk⟩, h⟩
    have hq1 : ¬ q ∣ g.1 * g.2 := fun h => hsk (Or.inl h)
    have hq2 : P.NonSkewed q (Params.rrat g.1 g.2 q) := by
      by_contra h; exact hsk (Or.inr h)
    have hR := hdet q s hset g hgI hgG hsk
    have hR' : μ / 2 ≤ ((P.Rq0 g.1 g.2 q).card : ℝ) := by
      have : log P.N / log 2 ≤ μ / 8 := by linarith
      linarith
    -- `q` is rationally good
    have hqA := hset.2.1
    unfold Params.admPrimes Params.halfPrimes at hqA
    obtain ⟨hqH, hqexc, hq3N⟩ := Finset.mem_filter.1 hqA
    obtain ⟨hqrange, hqprime⟩ := Finset.mem_filter.1 hqH
    have hroot : q ∈ P.rootPrimes g.1 g.2 := by
      unfold Params.rootPrimes
      refine Finset.mem_filter.2 ⟨hqrange, hqprime, fun hd => ?_⟩
      rw [mul_assoc] at hd
      rcases (Nat.Prime.dvd_mul hqprime).1 hd with h | h
      · exact hq3N h
      · exact hq1 h
    have hgood : q ∈ P.goodRootPrimes g.1 g.2 := by
      unfold Params.goodRootPrimes
      refine Finset.mem_filter.2 ⟨hroot, hq2, hqexc, ?_, ?_⟩
      · linarith
      · have : Lb * (μ / 2) ^ 2 ≤ Lb * ((P.Rq0 g.1 g.2 q).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hR' 2) hLbpos.le
        exact h4.trans this
    rcases hF with hF | hF
    · exact hq1 hF
    · exact hF hgood
  -- counting bounds
  have hc1 := hskew q s hset
  have hc2 : μ ^ 2 / 16 * ((I.filter p2).card : ℝ) ≤ 1 / 100000 * I.card * μ ^ 2 := by
    have hm := markov_count I p2 (fun g => (W g - μ) ^ 2) (fun _ _ => sq_nonneg _) (μ ^ 2 / 16)
      (fun g _ hg => by
        simp only [p2] at hg
        have : μ / 4 ≤ μ - W g := by linarith
        nlinarith)
    have hexp : ∑ g ∈ I, (W g - μ) ^ 2 = ∑ g ∈ I, W g ^ 2 - I.card * μ ^ 2 := by
      have : ∀ g ∈ I, (W g - μ) ^ 2 = W g ^ 2 + (-2 * μ) * W g + μ ^ 2 := fun g _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsumW, Finset.sum_const, nsmul_eq_mul]
      ring
    have hv := hvar q s hset
    rw [hexp] at hm
    linarith
  have hc3 : μ / 8 * ((I.filter p3).card : ℝ) ≤ 1 / 10 ^ 8 * μ * I.card :=
    (markov_count I p3 (fun g => (P.Prune q s g : ℝ)) (fun _ _ => by positivity) (μ / 8)
      (fun g _ hg => hg.le)).trans (hprune q s hset)
  have hc4 : Lb * (μ / 2) ^ 2 * ((I.filter p4).card : ℝ) ≤
      L13 P.N (-0.185) * μ ^ 2 * I.card :=
    (markov_count I p4 (fun g => if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0)
      (fun g _ => by split_ifs <;> simp [Params.adjSum_nonneg])
      (Lb * (μ / 2) ^ 2) (fun g _ hg => by rw [if_pos hg.1]; exact hg.2.le)).trans
      (hbins q s hset)
  -- normalize
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hb2 : ((I.filter p2).card : ℝ) ≤ 16 / 100000 * I.card := by
    have : μ ^ 2 * (((I.filter p2).card : ℝ) - 16 / 100000 * I.card) ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_iff.1 this]
  have hb3 : ((I.filter p3).card : ℝ) ≤ 8 / 10 ^ 8 * I.card := by
    have : μ * (((I.filter p3).card : ℝ) - 8 / 10 ^ 8 * I.card) ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_iff.1 this]
  have hb4 : ((I.filter p4).card : ℝ) ≤ 1 / 10000 * I.card := by
    have hsplit : L13 P.N (-0.185) = Lb * L13 P.N (-0.005) := by
      rw [hLb, L13_mul]; norm_num
    rw [hsplit] at hc4
    have hpos : 0 < Lb * μ ^ 2 := by positivity
    have : Lb * μ ^ 2 * (((I.filter p4).card : ℝ) - 4 * L13 P.N (-0.005) * I.card) ≤ 0 := by
      nlinarith
    have h' : ((I.filter p4).card : ℝ) ≤ 4 * L13 P.N (-0.005) * I.card := by
      nlinarith [mul_nonpos_iff.1 this]
    nlinarith
  have hcard := (Finset.card_le_card hsub).trans
    (((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)))
  have hcardR : (((I.filter (P.Fail q))).card : ℝ) ≤ (I.filter p1).card + (I.filter p2).card +
      (I.filter p3).card + (I.filter p4).card := by exact_mod_cast hcard
  linarith

-- The global assembly (sum over sub-blocks and primes, Markov) is one long proof.
set_option maxHeartbeats 400000 in
open Classical in
/-- **L4.3** With probability `≥ 9/10` over `(g₀, g₁) ∼ Unif(G_box)`,
`|Q₀(g₀, g₁)| ≥ (4/5)|P₀(g₀, g₁)|`; and `|G_box| > |[G,2G]²|/4` (rejection acceptance). -/
theorem lemma_4_3 (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card ∧
    (9 / 10 : ℝ) * P.Gbox.card ≤
      (P.Gbox.filter fun g =>
        (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card).card := by
  have H := (lemma_4_3_step_box.and (lemma_4_3_step_primes hC)).and (lemma_4_3_local hC)
  refine H.mono fun P _ ⟨⟨hbox, hprimes⟩, hloc⟩ => ?_
  intro hN
  have hbox := hbox hN
  refine ⟨hbox, ?_⟩
  set T := P.admPrimes
  set S := P.halfPrimes
  set F : ℕ × ℕ → ℝ := fun g => ((T.filter fun q => P.Fail q g).card : ℝ) with hF
  -- `|G₀| = (G+1)²`
  have hG0 : (P.G0.card : ℝ) = (P.G + 1) ^ 2 := by
    unfold Params.G0
    rw [Finset.card_product, Nat.card_Icc]; push_cast
    rw [show (2 * P.G + 1 - P.G : ℕ) = P.G + 1 by omega]; push_cast; ring
  have hG0s : (P.G0.card : ℝ) =
      ∑ s ∈ Finset.range P.nG ×ˢ Finset.range P.nG, ((P.subBlock s).card : ℝ) := by
    have := Params.card_G0_filter (P := P) (fun _ => True)
    simpa only [Finset.filter_true] using this
  -- `∑_{G₀} F ≤ |T| |G₀| / 300`
  have hsumF : ∑ g ∈ P.G0, F g ≤ T.card * P.G0.card / 300 := by
    have h1 : ∑ g ∈ P.G0, F g = ∑ q ∈ T, ((P.G0.filter (P.Fail q)).card : ℝ) := by
      simp only [hF, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    have h2 : ∀ q ∈ T, ((P.G0.filter (P.Fail q)).card : ℝ) ≤ P.G0.card / 300 := by
      intro q hq
      rw [Params.card_G0_filter, hG0s, Finset.sum_div]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.1 hs
      have := hloc q s ⟨hN, hq, Finset.mem_range.1 hs1, Finset.mem_range.1 hs2⟩
      linarith
    rw [h1]
    calc _ ≤ ∑ q ∈ T, (P.G0.card : ℝ) / 300 := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- the bad set
  set Bd := P.Gbox.filter fun g =>
    ¬ (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card
  have hBd : ∀ g ∈ Bd, 2 * (T.card : ℝ) / 15 < F g ∧ F g ≤ T.card := by
    intro g hg
    obtain ⟨hgG, hlt⟩ := Finset.mem_filter.1 hg
    push_neg at hlt
    refine ⟨?_, by simp only [hF]; exact_mod_cast Finset.card_filter_le _ _⟩
    have hsub : P.rootPrimes g.1 g.2 \ P.goodRootPrimes g.1 g.2 ⊆
        (S \ T) ∪ T.filter fun q => P.Fail q g := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
      have hqS : q ∈ S := by
        unfold Params.rootPrimes at hq1
        obtain ⟨hr, hp, _⟩ := Finset.mem_filter.1 hq1
        exact Finset.mem_filter.2 ⟨hr, hp⟩
      by_cases hqT : q ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqT, hgG, Or.inr hq2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hqS, hqT⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsd := Finset.card_sdiff_add_card_eq_card (s := P.goodRootPrimes g.1 g.2)
      (t := P.rootPrimes g.1 g.2) (Finset.filter_subset _ _)
    have hcR : ((P.rootPrimes g.1 g.2).card : ℝ) ≤ (P.goodRootPrimes g.1 g.2).card +
        (S \ T).card + F g := by
      simp only [hF]; exact_mod_cast (by omega :
        (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card + (S \ T).card +
          (T.filter fun q => P.Fail q g).card)
    have hp := hprimes hN g hgG
    linarith
  -- Markov over `(g₀, g₁)`
  have hBd_le : (Bd.card : ℝ) ≤ P.Gbox.card / 10 := by
    rcases Finset.eq_empty_or_nonempty Bd with h | ⟨g₀, hg₀⟩
    · rw [h]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hTpos : (0 : ℝ) < T.card := by
      obtain ⟨h1, h2⟩ := hBd g₀ hg₀; linarith
    have hm : 2 * (T.card : ℝ) / 15 * Bd.card ≤ ∑ g ∈ P.G0, F g := by
      have hsubG : Bd ⊆ P.G0 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc 2 * (T.card : ℝ) / 15 * Bd.card = ∑ g ∈ Bd, 2 * (T.card : ℝ) / 15 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ g ∈ Bd, F g := Finset.sum_le_sum fun g hg => (hBd g hg).1.le
        _ ≤ ∑ g ∈ P.G0, F g := Finset.sum_le_sum_of_subset_of_nonneg hsubG
            fun g _ _ => by simp only [hF]; positivity
    have : 2 * (T.card : ℝ) / 15 * Bd.card ≤ T.card * (4 * P.Gbox.card) / 300 := by
      refine hm.trans (hsumF.trans ?_)
      rw [hG0]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbox.le hTpos.le) (by norm_num)
    have h' : (T.card : ℝ) * (2 / 15 * Bd.card - P.Gbox.card / 75) ≤ 0 := by linarith
    have := (mul_nonpos_iff.1 h')
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := P.Gbox)
    (fun g => (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card)
  have hsplitR : ((P.Gbox.filter fun g =>
      (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card).card : ℝ) +
      Bd.card = P.Gbox.card := by exact_mod_cast hsplit
  linarith

end IntegerFactorization
