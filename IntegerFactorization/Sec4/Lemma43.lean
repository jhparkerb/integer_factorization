import IntegerFactorization.Sec4.BoxCount
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec3.Lemma364
import IntegerFactorization.Asymp.PrimeCount

/-!
# Lemma 4.3 — level-0 rational base-`(g₀, g₁)` smoothing (`paper.txt:2591–2854`), item L4.3

Depth 1 (D9): `lemma_4_3` is proved from sorried skeleton steps `lemma_4_3_step_*`.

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

/-! ### Skeleton steps of Lemma 4.3 (Pass 1, D9) -/

/-- **L4.3 step (box density)** (`paper.txt:2621–2628`): Möbius inversion gives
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

/-- **L4.3 step (prime counts)** (`paper.txt:2631–2633`): `|Q_exc| ≤ L_N(1/3,1.49) = o(Q₀/ln Q₀)`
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
/-- At most `9 q / S_skew²` residues `r mod q` are skewed (`paper.txt:2645`, with constant 9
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
    have h2 : (2 : ℝ) ^ 100 ≤ P.B := by exact_mod_cast B_ge hP hL
    have h1 : (1 : ℝ) < 2 ^ 100 := one_lt_pow₀ (by norm_num) (by norm_num)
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

end Params

open Classical in
/-- **L4.3 step (skewed residues)** (`paper.txt:2645–2652`): at most `4q₀S_skew^{−2}` residues are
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
    have h' := (abs_le.1 h).1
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
/-- **L4.3 sub-step (`B_{bad-a}`)** (`paper.txt:2655–2678`): the pairs of `B_{q₀}` whose first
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
    have h2 : (2 : ℝ) ^ 100 ≤ P.B := by exact_mod_cast Params.B_ge hP hL
    have h1 : (1 : ℝ) < 2 ^ 100 := one_lt_pow₀ (by norm_num) (by norm_num)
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
/-- **L4.3 sub-step (rounding boundary)** (`paper.txt:2678`): the pairs `(a, b) ∈ B_{q₀}` whose
tuned pair `(u₀, y*)` of `z_{a,b}(g)` is not constant over the sub-block `I` number at most
`O(M_G^{-1}) E² ≤ E²/1000`. (`ln z_{a,b}` varies by `≪ 1/M_G` over `I`, and the thresholds of
`u₀(·, B)` and `ℓ*(·, B)` are separated, so only a strip of `≪ M_G^{-1}E²` pairs meets one.) -/
theorem mu_card_round : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
  sorry

/-- **L4.3 sub-step (`|B*_{q₀}|`)** (`paper.txt:2655–2678`): `B*_{q₀}` is `B_{q₀}`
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
/-- **L4.3 sub-step (good `g₀`)** (`paper.txt:2696–2705`): outside at most `1/10` of the block
`I^{(s₀)}`, `q₀ ∤ g₀` (a proportion `≤ 1/q₀ + 1/D` of the block) and `gcd(g₀, a) ≤ B^{1/4}`
(the paper bounds the proportion of the others by `L_N(1/3,−0.44)`). -/
theorem fibre_good_g0 (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1, 9 * (P.block s.1).card ≤ 10 * A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  sorry

open Classical in
/-- **L4.3 sub-step (window average)** (`paper.txt:2696–2709`): for good `g₀`, the progression
`c + q₀ k` (`0 ≤ k ≤ 2R`) of valid second coordinates inside `I^{(s₁)}`, covering all but `2q₀`
of the block, has `z = z₀ + a t` (`|t| ≤ R`), where `z₀ = z_c + aR`. Lemma 3.5(4)(a) applies
(`ω(a) ≤ 2 ln N`, `gcd(z₀, a) = gcd(g₀, a) ≤ B^{1/4} ≤ y^{3/10}`, `a ≤ E_{q₀} ≤ Q_AP`,
`f ∤ a` for `f ∈ S_bad`, window `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]`, and `|z₀ − z̄| ≪
M_G^{-1} z̄`), giving the average of `w̃_{ȳ,ū}` over the window within `e^{−27(ln ln N)²}` of
`ν(z₀)`, and `ν(z₀)` is within `e^{−28(ln ln N)²}` of `ν(z̄)` by L3.5(3) continuity. -/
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
  sorry

open Classical in
/-- **L4.3 sub-step (first moment, one fibre)** (`paper.txt:2684–2709`): for `(a, b) ∈ B*_{q₀}`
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
  have hΣ : (99 / 100) * (2 * (R : ℝ) + 1) * ν ≤ Sg := hwin.trans hlow
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hK200 : 200 * (q : ℝ) ≤ K := by exact_mod_cast h200
  have hKle : K ≤ q * (2 * (R : ℝ) + 1) + 2 * q := by exact_mod_cast hcardle
  have hqr : (99 / 100) * K ≤ q * (2 * (R : ℝ) + 1) := by linarith
  have e : (9 / 10) * K * (ν / q) = ((9 / 10) * K * ν) / q := by ring
  rw [e, div_le_iff₀ hq0]
  have hKν : 0 ≤ K * ν := mul_nonneg (by linarith) hν0
  have h_a := mul_le_mul_of_nonneg_right hΣ hq0.le
  have h_b := mul_le_mul_of_nonneg_right hqr hν0
  nlinarith

open Classical in
/-- **L4.3 sub-step (first moment, one pair)** (`paper.txt:2684–2709`): for `(a, b) ∈ B*_{q₀}`,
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

/-- **L4.3 sub-step (`ν_{a,b}` lower bound)** (`paper.txt:2661–2664`): `ν_{a,b} ≥ L_N(1/3,−0.17)`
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
/-- **L4.3 sub-step (pruning, one pair and one prime)** (`paper.txt:2782–2784`): for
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
    exact hpp.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h3))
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
/-- **L4.3 sub-step (pruning, sum over pairs and primes)** (`paper.txt:2784–2785`): since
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

/-- **L4.3 step (first moment)** (`paper.txt:2684–2709`): along each progression of `g₁`,
Lemma 3.5(4)(a),(3) give `E_I[Y_{a,b}] = (1 + O(e^{−27(ln ln N)²}))ν_{a,b}/q₀`, with
`ν_{a,b} ≥ L_N(1/3,−0.17)`; summing over `B*_{q₀}` gives `μ_rat ≥ L_N(1/3,3.82)`. -/
theorem lemma_4_3_step_mu (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    L13 P.N 3.82 ≤ P.μrat q s := by
  have H := (mu_lower_E hC).and mu_numeric_ev
  refine H.mono fun P _ ⟨hlow, hnum⟩ => ?_
  intro q s hs
  exact (hnum q hs.2.1).trans (hlow q s hs)

open Classical in
/-- **L4.3 sub-step (second moment, off-diagonal terms)** (`paper.txt:2710–2781`): the pairs
`(a, b) ≠ (a', b')` of `B*_{q₀}` that lie on the same lattice (`q₀ ∣ ab' − a'b`; other pairs have
disjoint supports) satisfy `∑_{(a,b)≠(a',b')} E_I[Y_{a,b}Y_{a',b'}] ≤ (1 + 99·10^{−7}) μ_rat²`:
boundary fibers, interior fibers with `D ≥ D_min` (L3.5(4)(a)) and `D < D_min` (L3.5(4)(b)), and
the uniform comparison of `∑_{a ∈ Λ_{q₀,r} ∩ B*} ν_a` with `μ_rat`. -/
theorem var_cross (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      (1 + 99 / 10 ^ 7) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  sorry

/-- **L4.3 step (second moment)** (`paper.txt:2710–2781`): diagonal, boundary fibers, interior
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

/-- **L4.3 step (squarefree pruning)** (`paper.txt:2782–2786`): the expected number of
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

/-- **L4.3 step (from `W_rat` to `R_{q₀}`)** (`paper.txt:2786–2791`), deterministic: off `E_skew`,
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


open Classical in
/-- **L4.3 step (slope bins)** (`paper.txt:2794–2854`): `∑_{|α−β|≤1} N_αN_β ≤ 3∑ N_α²`, split
`N_α` over `B_bad-a`; the bad part has `E_I ≤ L_N(1/3,−8.5)μ_rat²`; the good part, expanded
over the `≤ 16` candidate tuned pairs (diagonal, boundary fibers, interior fibers by
L3.5(4)(b)), gives `E_I[3∑N_α²] ≤ (ln N)^{15}M_bins^{−1}μ_rat² ≤ L_N(1/3,−0.185)μ_rat²`. -/
theorem lemma_4_3_step_bins (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
      ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0) ≤
        L13 P.N (-0.185) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  sorry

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
/-- **L4.3 local statement** (`paper.txt:2633–2637`): for admissible `q₀` and a sub-block `I`,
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
