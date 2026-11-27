import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import IntegerFactorization.Sec3.Lemma354a
import IntegerFactorization.Sec4.BoxCount
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec3.Lemma364
import IntegerFactorization.Asymp.PrimeCount

/-!
# Lemma 4.3, part 1: the objects of the proof, skeleton steps (box density, prime counts),
skewed residues, and the numerical facts about admissible primes.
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
      have he := e_ge_27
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

/-- `L_N(1/3, 2) ≤ Q₀`. -/
theorem Params.Q0_ge_L13 {P : Params} (hP : P.Spec) (hL : LargeN P.N) : L13 P.N 2 ≤ P.Q0 := by
  have hlogN := hL.logN
  obtain ⟨h160, hq1, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hQ0pos : (0 : ℝ) < P.Q0 := by linarith
  rw [← exp_log hQ0pos]; unfold L13; apply exp_le_exp.2
  have hU := hL.U
  have hl := hL.lam
  rw [e2] at hq1; nlinarith

/-- The half-range primes number at least `Q₀/(3 ln Q₀)` (from the prime number theorem). -/
theorem Params.halfPrimes_card_ge {P : Params} {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → x / (3 * log x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ⌊x / 2⌋₊) (hxQ : x₀ ≤ (P.Q0 : ℝ)) :
    (P.Q0 : ℝ) / (3 * log P.Q0) ≤ P.halfPrimes.card := by
  have := hx₀ (P.Q0 : ℝ) hxQ
  have e : (P.halfPrimes.card : ℝ) =
      (Nat.primeCounting P.Q0 : ℝ) - Nat.primeCounting (P.Q0 / 2) := by
    simp only [Params.halfPrimes]
    rw [card_Ioc_filter_prime (Nat.div_le_self _ _),
      Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self _ _))]
  rw [e]
  have f1 : ⌊(P.Q0 : ℝ)⌋₊ = P.Q0 := Nat.floor_natCast _
  have f2 : ⌊(P.Q0 : ℝ) / 2⌋₊ = P.Q0 / 2 := by
    rw [show ((P.Q0 : ℝ) / 2) = ((P.Q0 : ℝ) / ((2 : ℕ) : ℝ)) by norm_num, Nat.floor_div_eq_div]
  rwa [f1, f2] at this

/-- Every half-range prime is a root prime or divides `3 N g₀ g₁` (at most `4 ln N + 4` of them). -/
theorem Params.halfPrimes_card_le_root {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    {g : ℕ × ℕ} (hg : g ∈ P.Gbox) :
    (P.halfPrimes.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (4 * log P.N + 4) := by
  classical
  have hlogN := hL.logN
  have hN0 : (0 : ℝ) < P.N := hL.N_pos
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  set H := P.halfPrimes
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
  have c2 : (H.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (3 * P.N * g.1 * g.2).primeFactors.card :=
      by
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
  have hQ0L : L13 P.N 2 ≤ P.Q0 := Params.Q0_ge_L13 hP hL
  refine ⟨?_, hQ0L⟩
  have hHcard : (P.Q0 : ℝ) / (3 * log P.Q0) ≤ H.card :=
    Params.halfPrimes_card_ge hx₀ (le_trans (le_max_left _ _) (hx.trans hQ0L))
  have c2 : (H.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (4 * log P.N + 4) :=
    Params.halfPrimes_card_le_root hP hL hg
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
  have hQ0L : L13 P.N 2 ≤ P.Q0 := Params.Q0_ge_L13 hP hL
  have hQ0N : log (P.Q0 : ℝ) ≤ log P.N :=
    log_le_log hQ0pos (by exact_mod_cast Params.Q0_le_N)
  have hlQ0 : 0 < log (P.Q0 : ℝ) := log_pos (by linarith)
  have hHcard : (P.Q0 : ℝ) / (3 * log P.Q0) ≤ H.card :=
    Params.halfPrimes_card_ge hx₀ (le_trans (le_max_left _ _) (hx.trans hQ0L))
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
  have c1 : ((H \ P.admPrimes).card : ℝ) ≤ P.Qexc.card + (3 * P.N).primeFactors.card := by
    exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have c2 : (H.card : ℝ) ≤ (P.rootPrimes g.1 g.2).card + (4 * log P.N + 4) :=
    Params.halfPrimes_card_le_root hP hL hg
  -- sizes of the prime-factor sets
  have hl3 : log (3 : ℝ) ≤ 2 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w1 : ((3 * P.N).primeFactors.card : ℝ) ≤ 2 * log P.N + 4 := by
    have h := card_primeFactors_mul_log_two_le (3 * P.N)
    push_cast at h
    rw [log_mul (by norm_num) hN0.ne'] at h
    have h0 : (0 : ℝ) ≤ ((3 * P.N).primeFactors.card : ℝ) := by positivity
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
      b * (2 * a / q) + a * (2 * b / q) + 9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) * (b * (2 * a / q)) :=
          by
    field_simp
    ring
  have hc : (((P.subBlock s).filter (P.Eskew q)).card : ℝ) ≤ A.card + B.card + C.card := by
    exact_mod_cast hcard
  linarith



theorem two_pow_le_of_log {x : ℝ} (k : ℕ) (hx : 0 < x) (h : (k : ℝ) ≤ log x) : (2 : ℝ) ^ k ≤ x := by
  have h1 := e_ge_2
  calc (2 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    _ = exp k := by rw [← exp_nat_mul]; simp
    _ ≤ exp (log x) := exp_le_exp.2 h
    _ = x := exp_log hx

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
    have h3 := e_ge_2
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
  exact hqQ.trans (le_trans (Nat.le_self_pow (by norm_num) _) (Q0_cube_le hP hL))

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

/-- The numerical context of an admissible prime `q₀`: membership in `halfPrimes`, primality,
`Q₀/2 < q ≤ Q₀`, `B < q`, the logarithmic range of `q` and of `E_q`, `E_q < q`, `0 < E_q`,
`0 < q`. Every second-moment lemma over a local setting starts from this. -/
theorem adm_ctx (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hadm : q ∈ P.admPrimes) :
    q ∈ P.halfPrimes ∧ q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0 ∧ P.Q0 < 2 * q ∧ P.B < q ∧
    log (P.Q0 : ℝ) - 1 ≤ log (q : ℝ) ∧ log (q : ℝ) ≤ log (P.Q0 : ℝ) ∧
    log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6 ≤ log (P.Efun q : ℝ) ∧
    log (P.Efun q : ℝ) ≤ log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2 ∧
    (1000 : ℝ) ≤ P.Efun q ∧ (P.Efun q : ℝ) < q ∧ (0 : ℝ) < P.Efun q ∧ (0 : ℝ) < q := by
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq').1
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hqtop hqI.2
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hqI.2
  have hEq := Efun_lt hP hL hBq hqI.2
  exact ⟨hq', hqp, hqI.1, hqI.2, hqtop, hBq, hlq1, hlq2, hE1, hE2, hE0, hEq,
    by linarith, by exact_mod_cast hqp.pos⟩

/-- `B < q` gives `e^{18Λ−20} ≤ q` and `e^{36Λ−40} ≤ q²`. -/
theorem q_ge_exp (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q) :
    exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) ∧
      exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ (q : ℝ) * q := by
  obtain ⟨hBl1, -, hB0⟩ := B_log hP hL
  have hqB : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (q : ℝ) :=
    calc exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ exp (Real.log (P.B : ℝ)) := exp_le_exp.2 hBl1
      _ = (P.B : ℝ) := exp_log hB0
      _ ≤ q := by exact_mod_cast hBq.le
  refine ⟨hqB, ?_⟩
  have := mul_le_mul hqB hqB (exp_pos _).le (le_trans (exp_pos _).le hqB)
  rw [← exp_add] at this
  have e : 18 * Lambda13 (P.N : ℝ) - 20 + (18 * Lambda13 (P.N : ℝ) - 20) =
      36 * Lambda13 (P.N : ℝ) - 40 := by ring
  rwa [e] at this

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
  rw [Yab_window_eq hqp hg0 hb hm hc hz]
  have himg : (Finset.range (2 * R + 1)).image (fun k => c + q * k) ⊆ P.block s.2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hq0 (by omega)
  rw [← Finset.sum_image (f := fun g1 => P.Yab q s w (g0, g1)) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun g1 _ _ => hnn g1

end Params

/-- The numerical facts about an admissible `q₀` used throughout the second-moment steps. -/
theorem localSetting_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    q.Prime ∧ q ≤ P.Q0 ∧ P.B < q ∧ (P.Efun q : ℝ) < q ∧ (1000 : ℝ) ≤ P.Efun q := by
  obtain ⟨-, hqp, -, hq2, -, hBq, -, -, -, -, hE0, hEq, -, -⟩ :=
    Params.adm_ctx hP hL hs.2.1
  exact ⟨hqp, hq2, hBq, hEq, hE0⟩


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
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hS, -, -⟩ := Params.skew_numerics hP hL hq'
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
  obtain ⟨-, hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, -, hEpos, -⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hB1 : (1 : ℝ) ≤ P.B := by
    have h2 : ((2 ^ 100 : ℕ) : ℝ) ≤ P.B := Nat.cast_le.2 (Params.B_ge hP hL)
    have h1 : (1 : ℝ) < ((2 ^ 100 : ℕ) : ℝ) := Nat.one_lt_cast.2 (Nat.one_lt_two_pow (by norm_num))
    linarith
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

/-- **L4.3 sub-step (`B_{bad-a}`)** (PDF p. 33): the pairs of `B_{q₀}` whose first
coordinate is divisible by some `f ∈ S_bad` number at most `E²/1000`
(`mu_card_bada_L13` with `L_N(1/3,−9.1) ≤ 1/1000`). -/
theorem mu_card_bada (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
  obtain ⟨N₁, h1⟩ := mu_card_bada_L13 hC
  obtain ⟨N₂, h2⟩ := Params.evLargeN
  refine ⟨max N₁ N₂, fun P hP hN q s hs => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  have h := h1 P hP (le_trans (le_max_left _ _) hN) q s hs
  have hΛ : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have he : L13 P.N (-9.1) ≤ 1 / 1000 := by
    unfold L13
    have h3 := add_one_le_exp (9.1 * Lambda13 (P.N : ℝ))
    have h4 : exp (-9.1 * Lambda13 (P.N : ℝ)) * exp (9.1 * Lambda13 (P.N : ℝ)) = 1 := by
      rw [← exp_add]; norm_num
    have h5 : 0 ≤ exp (-9.1 * Lambda13 (P.N : ℝ)) := (exp_pos _).le
    nlinarith only [h3, h4, h5, hΛ]
  have h6 : L13 P.N (-9.1) * (P.Efun q : ℝ) ^ 2 ≤ 1 / 1000 * (P.Efun q : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right he (sq_nonneg _)
  linarith only [h, h6]


/-! ### Helpers for `fibre_window_sharp` and the sharp fibre chain -/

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
  have h3 := e_ge_2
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

/-- Range, numerator/denominator bounds of `z_{a,b}(g)`, for `g ∈ [G, 2G]²`, `(a, b) ∈ B_q`
(the hypotheses of `lnh_spec`). -/
theorem zrat_facts (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes)
    {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ} (hg0 : P.G ≤ g.1) (hg0' : g.1 ≤ 2 * P.G)
    (hg1 : P.G ≤ g.2) (hg1' : g.2 ≤ 2 * P.G) :
    (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((zrat q g w : ℚ) : ℝ) ∧
    ((zrat q g w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q ∧ (2 : ℚ) ≤ zrat q g w ∧
    zrat q g w ≤ (P.N : ℚ) ^ 2 ∧ (zrat q g w).num ≤ (P.N : ℤ) ^ 2 ∧
    (zrat q g w).den ≤ P.N ^ 2 := by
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
  exact ⟨hlow', hup', hzQ, hzQN, hnum.trans hnN, hdenN⟩

/-- Range of `z_{a,b}(g)` and the `ln̂` error, for `g ∈ [G, 2G]²`, `(a, b) ∈ B_q`. -/
theorem lnh_zrat (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes)
    {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ} (hg0 : P.G ≤ g.1) (hg0' : g.1 ≤ 2 * P.G)
    (hg1 : P.G ≤ g.2) (hg1' : g.2 ≤ 2 * P.G) :
    (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((zrat q g w : ℚ) : ℝ) ∧
    ((zrat q g w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q ∧
    |(P.lnh (zrat q g w) : ℝ) - log ((zrat q g w : ℚ) : ℝ)| ≤ (2 : ℝ)⁻¹ ^ P.Plog := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zrat_facts hP hL hq hw hg0 hg0' hg1 hg1'
  exact ⟨h1, h2, (hP.lnh_spec (zrat q g w) h3 h4 h5 h6).2⟩

/-- Numerator/denominator bound of `z_{a,b}(g)` (the hypotheses of `lnh_spec`). -/
theorem zrat_numden (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q ∈ P.halfPrimes)
    {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ} (hg0 : P.G ≤ g.1) (hg0' : g.1 ≤ 2 * P.G)
    (hg1 : P.G ≤ g.2) (hg1' : g.2 ≤ 2 * P.G) :
    ((zrat q g w).num ≤ (P.N : ℤ) ^ 2 ∧ (zrat q g w).den ≤ P.N ^ 2) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := zrat_facts hP hL hq hw hg0 hg0' hg1 hg1'
  exact ⟨h5, h6⟩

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

end IntegerFactorization
