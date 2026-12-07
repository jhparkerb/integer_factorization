module

public import IntegerFactorization.Sec6.TreeRoot

@[expose] public section

/-!
# Lemma 4.6(2): helper lemmas (PDF pp. 39–41)

The hypothesis `PolyCtx.SamplerLaw` on the law of `c̃`, the passage from a law obeying it to
`P_Lap` (`expect_expect_le_E2_of_samplerLaw`), the numerics of the descent-readiness bound
(`descentReady_numeric`) and the Markov step terms. Lemma 4.6(2) is `lemma_4_6_2C_palg`
(Sec6/Lemma46C.lean); Lemma 4.6(1) is `DescCtx.lemma_4_6_1` (Sec6/Lemma461.lean), about the
capped tree over `Comp`.
-/

namespace IntegerFactorization

open Real Polynomial

/-- The conclusion of Lemma 4.2(2) on the sampler law `P_alg` (PDF p. 29: "outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`"): a probability
law on `L̃_N ∩ B̃` within `L_N(2/3, −1/2)` of `P_Lap = P₀(· | L̃_N ∩ B̃)` in total variation. -/
def PolyCtx.SamplerLaw (C : PolyCtx) (μ : Dist C.Vec) : Prop :=
  μ.Valid ∧ (∀ c, μ.Supp c → c ∈ C.LNBt) ∧
    ∀ S ⊆ C.LNBt, |μ.prob (· ∈ S) - C.P0 C.LNBt S| ≤ L23 C.N (-1 / 2)

/-! ### Algebra of the product Laplace expectation `E2` -/

namespace PolyCtx

variable (C : PolyCtx)

/-- A sampler law has a nonempty support in `L̃_N ∩ B̃`, so `Z₀(L̃_N ∩ B̃) > 0`. -/
theorem Z0_LNBt_pos {μ : Dist C.Vec} (hμ : C.SamplerLaw μ) : 0 < C.Z0 C.LNBt := by
  obtain ⟨⟨_, hm⟩, hsupp, _⟩ := hμ
  obtain ⟨l⟩ := μ
  cases l with
  | nil => simp [Dist.mass, Dist.expect] at hm
  | cons x l =>
    have hx : x.2 ∈ C.LNBt := hsupp x.2 ⟨x.1, List.mem_cons_self⟩
    exact Finset.sum_pos' (fun c hc => C.GLap_nonneg c)
      ⟨x.2, hx, C.GLap_pos (C.LNBt_subset hx)⟩

end PolyCtx

/-- Root primes lie above `B` (`q₀ > Q₀/2 > B`). -/
theorem Params.rootPrimes_gt_B : EvParams fun P => ∀ g₀ g₁, ∀ q ∈ P.rootPrimes g₀ g₁, P.B < q := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro g₀ g₁ q hq
  unfold Params.rootPrimes at hq
  obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq1
  exact (Params.top_range hP hL (by omega) hq2).1

/-! ### Total-variation transfer (used by `expect_expect_le_E2_of_samplerLaw`) -/

namespace Dist
variable {α : Type} [DecidableEq α]

/-- Expectation as a sum of point masses over a finset containing the support. -/
theorem expect_eq_sum_prob (d : Dist α) (s : Finset α) (hs : ∀ a, d.Supp a → a ∈ s)
    (φ : α → ℝ) : d.expect φ = ∑ c ∈ s, d.prob (· = c) * φ c := by
  classical
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [expect, prob]
  | cons x l ih =>
    have hx : x.2 ∈ s := hs x.2 ⟨x.1, List.mem_cons_self⟩
    have ih' := ih (fun a ⟨w, hw⟩ => hs a ⟨w, List.mem_cons_of_mem _ hw⟩)
    simp only [expect, prob, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd hx h

theorem prob_eq_sum (d : Dist α) (s : Finset α) (hs : ∀ a, d.Supp a → a ∈ s)
    (S : Finset α) (hS : S ⊆ s) : d.prob (· ∈ S) = ∑ c ∈ S, d.prob (· = c) := by
  classical
  have h := expect_eq_sum_prob d s hs (fun a => if a ∈ S then 1 else 0)
  have e : d.prob (· ∈ S) = d.expect (fun a => if a ∈ S then 1 else 0) := by
    unfold prob; congr 1; funext a; simp only []; congr
  rw [e, h, ← Finset.sum_subset hS (f := fun c => d.prob (· = c) * if c ∈ S then 1 else 0)]
  · exact Finset.sum_congr rfl fun c hc => by simp [hc]
  · intro c _ hc; simp [hc]

end Dist

namespace PolyCtx
variable (C : PolyCtx)

/-- `E_{P_Lap}[f]`. -/
noncomputable def Elap (f : C.Vec → ℝ) : ℝ := (∑ c ∈ C.LNBt, C.GLap c * f c) / C.Z0 C.LNBt

theorem expect_le_Elap {μ : Dist C.Vec} (hμ : C.SamplerLaw μ) (f : C.Vec → ℝ)
    (hf : ∀ c, f c ∈ Set.Icc (0 : ℝ) 1) :
    μ.expect f ≤ C.Elap f + L23 C.N (-1 / 2) := by
  classical
  obtain ⟨hv, hsupp, htv⟩ := hμ
  have hZ : 0 < C.Z0 C.LNBt := C.Z0_LNBt_pos ⟨hv, hsupp, htv⟩
  set m : C.Vec → ℝ := fun c => μ.prob (· = c)
  set n : C.Vec → ℝ := fun c => C.GLap c / C.Z0 C.LNBt
  set Sp := C.LNBt.filter fun c => n c < m c
  have hE : μ.expect f = ∑ c ∈ C.LNBt, m c * f c := Dist.expect_eq_sum_prob μ _ hsupp f
  have hL : C.Elap f = ∑ c ∈ C.LNBt, n c * f c := by
    unfold Elap; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by simp only [n]; ring
  have hmS : μ.prob (· ∈ Sp) = ∑ c ∈ Sp, m c :=
    Dist.prob_eq_sum μ _ hsupp Sp (Finset.filter_subset _ _)
  have hnS : C.P0 C.LNBt Sp = ∑ c ∈ Sp, n c := by
    unfold P0 Z0
    rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_div]
    rfl
  have htv' := htv Sp (Finset.filter_subset _ _)
  rw [hmS, hnS] at htv'
  have hdiff : ∑ c ∈ C.LNBt, (m c - n c) * f c ≤ ∑ c ∈ Sp, (m c - n c) := by
    rw [← Finset.sum_filter_add_sum_filter_not C.LNBt (fun c => n c < m c)]
    have h1 : ∑ c ∈ C.LNBt.filter (fun c => n c < m c), (m c - n c) * f c ≤
        ∑ c ∈ Sp, (m c - n c) :=
      Finset.sum_le_sum fun c hc => by
        have := (Finset.mem_filter.1 hc).2
        nlinarith [(hf c).1, (hf c).2]
    have h2 : ∑ c ∈ C.LNBt.filter (fun c => ¬ n c < m c), (m c - n c) * f c ≤ 0 :=
      Finset.sum_nonpos fun c hc => by
        have := (Finset.mem_filter.1 hc).2
        push Not at this
        nlinarith [(hf c).1]
    linarith
  have : μ.expect f - C.Elap f = ∑ c ∈ C.LNBt, (m c - n c) * f c := by
    rw [hE, hL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hS : ∑ c ∈ Sp, (m c - n c) = ∑ c ∈ Sp, m c - ∑ c ∈ Sp, n c := Finset.sum_sub_distrib _ _
  linarith [(abs_le.1 htv').2]

theorem Elap_mem (f : C.Vec → ℝ) (hf : ∀ c, f c ∈ Set.Icc (0 : ℝ) 1) (hZ : 0 < C.Z0 C.LNBt) :
    C.Elap f ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Elap
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (C.GLap_nonneg c) (hf c).1) hZ.le
  · rw [div_le_one hZ]
    exact Finset.sum_le_sum fun c _ => by
      have := C.GLap_nonneg c; nlinarith [(hf c).2]

theorem Elap_Elap_eq_E2 (Φ : C.Vec → C.Vec → ℝ) :
    C.Elap (fun c₁ => C.Elap (fun c₂ => Φ c₁ c₂)) = C.E2 C.LNBt C.LNBt Φ := by
  unfold Elap E2
  beta_reduce
  rw [← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c' _ => by ring

end PolyCtx


/-! ### Skeleton steps of Lemma 4.6(2) -/

/-- **L4.6(2) step (TV transfer)** (PDF p. 40): "Since
`d_TV(P_alg^{⊗2}, P_Lap^{⊗2}) ≤ 2L_N(2/3,−1/2)`, we work under `P_Lap^{⊗2}`." For a sampler law
(TV `≤ L_N(2/3,−1/2)` per coordinate, Lemma 4.2(2)) the product expectation of a `[0,1]`-valued
function moves by at most `2 L_N(2/3,−1/2)`: the product TV is at most the sum of the per-draw
TVs (layer-cake plus a hybrid argument). -/
theorem expect_expect_le_E2_of_samplerLaw (C : PolyCtx) (μ : Dist C.Vec) (hμ : C.SamplerLaw μ)
    (Φ : C.Vec → C.Vec → ℝ) (hΦ : ∀ x y, Φ x y ∈ Set.Icc 0 1) :
    μ.expect (fun c₁ => μ.expect fun c₂ => Φ c₁ c₂) ≤
      C.E2 C.LNBt C.LNBt Φ + 2 * L23 C.N (-1 / 2) := by
  have hZ := C.Z0_LNBt_pos hμ
  set ε := L23 C.N (-1 / 2)
  set g : C.Vec → ℝ := fun c₁ => C.Elap (fun c₂ => Φ c₁ c₂)
  have hg : ∀ c, g c ∈ Set.Icc (0 : ℝ) 1 := fun c => C.Elap_mem _ (fun c₂ => hΦ c c₂) hZ
  have h1 : μ.expect (fun c₁ => μ.expect fun c₂ => Φ c₁ c₂) ≤ μ.expect (fun c₁ => g c₁ + ε) :=
    Dist.expect_mono hμ.1.1 fun c₁ _ => C.expect_le_Elap hμ _ (fun c₂ => hΦ c₁ c₂)
  have h2 : μ.expect (fun c₁ => g c₁ + ε) = μ.expect g + ε := by
    rw [Dist.expect_add]
    have : μ.expect (fun _ => ε) = ε * μ.mass := by
      have := Dist.expect_const_mul μ ε (fun _ => 1)
      simpa [Dist.mass] using this
    rw [this, hμ.1.2, mul_one]
  have h3 := C.expect_le_Elap hμ g hg
  rw [show C.Elap g = C.E2 C.LNBt C.LNBt Φ from C.Elap_Elap_eq_E2 Φ] at h3
  have hε : ε = L23 C.N (-1 / 2) := rfl
  linarith


/-- `Λ_{1/3}(x) ≤ Λ_{2/3}(x)` once `Υ(x) ≥ 1`. -/
theorem Lambda13_le_Lambda23 {x : ℝ} (hx : 1 < log x) (hU : 1 ≤ Ups x) :
    Lambda13 x ≤ Lambda23 x := by
  rw [Lambda13_eq_div hx, Lambda23_eq_div hx]
  apply div_le_div_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem six_le_exp_two : (6 : ℝ) ≤ exp 2 := by
  have h := Real.exp_one_gt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  nlinarith

/-- The sum of the L4.6(2) numerics. -/
theorem descentReady_tree_sum_numeric {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    16 * ((log P.N) ^ 2 * ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2),
      (3 * logb 2 P.N) ^ r * (2 * exp (-25 * P.llN ^ 2))) ≤ 1 / 80 := by
  have hJ := Params.J_le hP hL
  have hlogN := hL.logN
  have hloglog := hL.loglog
  unfold Params.llN
  set x := log (log (P.N : ℝ)) with hx
  have hlx : log (P.N : ℝ) = exp x := (exp_log (by linarith)).symm
  set M := (P.J - 1) / 2 + 2 with hM
  have hM' : (M : ℝ) ≤ 0.6 * x + 2 := by
    have : 2 * M ≤ P.J + 4 := by omega
    have : (2 * M : ℝ) ≤ P.J + 4 := by exact_mod_cast this
    linarith
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  have hb : 3 * logb 2 (P.N : ℝ) ≤ exp (x + 2) := by
    rw [logb, hlx, exp_add]
    have : 3 * (exp x / log 2) ≤ 6 * exp x := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [exp_pos x]
    nlinarith [six_le_exp_two, exp_pos x]
  have hb1 : 1 ≤ 3 * logb 2 (P.N : ℝ) := by
    have : 1 ≤ log (P.N : ℝ) / log 2 :=
      (one_le_div (log_pos (by norm_num))).2 (by linarith [log_two_lt_d9])
    rw [logb]; linarith
  set c := 2 * exp (-25 * x ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hterm : ∀ r ∈ Finset.range M, (3 * logb 2 (P.N : ℝ)) ^ r * c ≤ exp ((x + 2) * M) * c := by
    intro r hr
    have hr : (r : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.1 hr).le
    apply mul_le_mul_of_nonneg_right _ hc0
    calc (3 * logb 2 (P.N : ℝ)) ^ r ≤ exp (x + 2) ^ r := pow_le_pow_left₀ (by linarith) hb r
      _ = exp (r * (x + 2)) := by rw [← exp_nat_mul]
      _ ≤ exp ((x + 2) * M) := exp_le_exp.2 (by nlinarith)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have hMe : (M : ℝ) ≤ exp x := by linarith [add_one_le_exp x]
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hexp : exp ((x + 2) * M) ≤ exp ((x + 2) * (0.6 * x + 2)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hM' (by linarith))
  have hfin : log (P.N : ℝ) ^ 2 * ((M : ℝ) * (exp ((x + 2) * M) * c)) ≤ 2 * exp (-x ^ 2) := by
    rw [hlx, hc]
    calc exp x ^ 2 * ((M : ℝ) * (exp ((x + 2) * M) * (2 * exp (-25 * x ^ 2))))
        ≤ exp x ^ 2 * (exp x * (exp ((x + 2) * (0.6 * x + 2)) * (2 * exp (-25 * x ^ 2)))) := by
          gcongr
      _ = 2 * exp (3 * x + (x + 2) * (0.6 * x + 2) - 25 * x ^ 2) := by
          rw [show 3 * x + (x + 2) * (0.6 * x + 2) - 25 * x ^ 2 =
            x + x + x + (x + 2) * (0.6 * x + 2) + (-25 * x ^ 2) by ring]
          simp only [exp_add]; ring
      _ ≤ 2 * exp (-x ^ 2) := by
          gcongr; nlinarith
  have hx2 : 2560 ≤ exp (x ^ 2) := by nlinarith [add_one_le_exp (x ^ 2)]
  have hneg : exp (-x ^ 2) ≤ 1 / 2560 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have hS : ∑ r ∈ Finset.range M, (3 * logb 2 (P.N : ℝ)) ^ r * c ≤
      (M : ℝ) * (exp ((x + 2) * M) * c) := hsum
  have hl0 : 0 ≤ log (P.N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hS hl0]

/-- **L4.6(2) step (numerics)** (PDF pp. 40–41): the total failure probability
(TV transfer, `¬B̃²_core`, the `gcd` events over the `ω(N)` primes `p ∣ N`, and Markov at level
`|Q₀|/16` applied to `E[1_{B̃²_core}|Q₀ \ Q_good|] ≤ |Q₀|(6L_N(1/3,−5) + (ln N)² ∑ …)`) is
`≤ 1/10`. Uses `∑_{r ≤ r_max} (3log₂N)^r 2e^{−25(ln ln N)²} ≤ e^{−23(ln ln N)²} ≪ (ln N)^{−6}`
and `ω(N) ≤ log₂ N`. -/
theorem descentReady_numeric : EvParams fun P =>
    2 * L23 P.N (-1 / 2) + 2 * L13 P.N (-5 / 2) + 12 * P.N.primeFactors.card * L13 P.N (-5) +
      16 * (6 * L13 P.N (-5) + (log P.N) ^ 2 *
        ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2),
          (3 * logb 2 P.N) ^ r * (2 * exp (-25 * P.llN ^ 2))) ≤ 1 / 10 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_polylog_L13_le 1 0 (ε := 1 / 2) (η := 1 / 160) (by norm_num) (by norm_num),
    eventually_polylog_L13_le 2 0 (ε := 5 / 2) (η := 1 / 40) (by norm_num) (by norm_num),
    eventually_polylog_L13_le 24 1 (ε := 5) (η := 1 / 40) (by norm_num) (by norm_num),
    eventually_polylog_L13_le 96 0 (ε := 5) (η := 1 / 80) (by norm_num) (by norm_num)]
    with N hL h1 h2 h3 h4 P hPN hP
  subst hPN
  have hS := descentReady_tree_sum_numeric hP hL
  simp only [pow_zero, mul_one, one_mul, pow_one] at h1 h2 h3 h4
  have hl1 : 1 < log (P.N : ℝ) := by linarith [hL.logN]
  have h23 : L23 P.N (-1 / 2) ≤ L13 P.N (-1 / 2) := by
    unfold L23 L13
    rw [exp_le_exp]
    have := Lambda13_le_Lambda23 hl1 (by linarith [hL.U])
    linarith
  have hω := card_primeFactors_mul_log_two_le P.N
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  have hω' : (P.N.primeFactors.card : ℝ) ≤ 2 * (log P.N + 1) := by
    have h0 : (0 : ℝ) ≤ P.N.primeFactors.card := by positivity
    nlinarith
  have hL5 : 0 ≤ L13 P.N (-5) := (exp_pos _).le
  have : 12 * (P.N.primeFactors.card : ℝ) * L13 P.N (-5) ≤ 24 * (log P.N + 1) * L13 P.N (-5) := by
    nlinarith [mul_le_mul_of_nonneg_right hω' hL5]
  linarith


/-! ### Assembly -/

theorem exists_prime_of_gcd_ne_one {x : ℤ} {N : ℕ} (hN : N ≠ 0) (h : Int.gcd x N ≠ 1) :
    ∃ p, p ∈ N.primeFactors ∧ (p : ℤ) ∣ x := by
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  have hg : Int.gcd x N ∣ N := by
    have := Int.gcd_dvd_right x (N : ℤ)
    exact_mod_cast this
  refine ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpg.trans hg, hN⟩, ?_⟩
  exact (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_left x N)

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- Indicator `1_A(c̃)`. -/
noncomputable def ind (A : Finset C.Vec) (c : C.Vec) : ℝ := if c ∈ A then 1 else 0

/-- `{c̃ ∈ B̃ : p ∣ c_d}`. -/
noncomputable def F1 (p : ℕ) : Finset C.Vec := by
  classical exact C.Bt.filter fun c => (p : ℤ) ∣ C.cd c

/-- `{c̃ ∈ B̃ : p ∤ c_d, p ∣ g₁^{d−1} f̃′(c_d m_N)}`. -/
noncomputable def F2 (p : ℕ) : Finset C.Vec := by
  classical exact C.Bt.filter fun c => ¬ (p : ℤ) ∣ C.cd c ∧
    (p : ℤ) ∣ C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN)

theorem ind_nonneg (A : Finset C.Vec) (c : C.Vec) : 0 ≤ C.ind A c := by
  unfold ind; split_ifs <;> norm_num

theorem ind_of_mem {A : Finset C.Vec} {c : C.Vec} (h : c ∈ A) : C.ind A c = 1 := by
  unfold ind; rw [ite_eq_left h]

theorem mem_F1 {p : ℕ} {c : C.Vec} : c ∈ C.F1 p ↔ c ∈ C.Bt ∧ (p : ℤ) ∣ C.cd c := by
  unfold F1; exact Finset.mem_filter

theorem mem_F2 {p : ℕ} {c : C.Vec} : c ∈ C.F2 p ↔ c ∈ C.Bt ∧ ¬ (p : ℤ) ∣ C.cd c ∧
    (p : ℤ) ∣ C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN) := by
  unfold F2; exact Finset.mem_filter

/-- The `gcd` term for a prime `p ∣ N`. -/
noncomputable def pTerm (p : ℕ) (c₁ c₂ : C.Vec) : ℝ :=
  (C.ind (C.F1 p) c₁ + C.ind (C.F1 p) c₂) + (C.ind (C.F2 p) c₁ + C.ind (C.F2 p) c₂)

theorem pTerm_nonneg (p : ℕ) (c₁ c₂ : C.Vec) : 0 ≤ C.pTerm p c₁ c₂ := by
  unfold pTerm
  have := C.ind_nonneg (C.F1 p) c₁; have := C.ind_nonneg (C.F1 p) c₂
  have := C.ind_nonneg (C.F2 p) c₁; have := C.ind_nonneg (C.F2 p) c₂
  linarith

theorem E2_pair_ind {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (A : Finset C.Vec) :
    C.E2 U U (fun c c' => C.ind A c + C.ind A c') = 2 * C.P0 U A := by
  unfold ind; exact C.E2_pair h A

theorem E2_pTerm {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (p : ℕ) :
    C.E2 U U (C.pTerm p) = 2 * C.P0 U (C.F1 p) + 2 * C.P0 U (C.F2 p) := by
  show C.E2 U U (fun c₁ c₂ => C.pTerm p c₁ c₂) = _
  simp only [pTerm]
  rw [C.E2_add, C.E2_pair_ind h, C.E2_pair_ind h]

end PolyCtx

end IntegerFactorization
