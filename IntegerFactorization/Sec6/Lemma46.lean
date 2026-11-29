import IntegerFactorization.Sec6.TreeRoot

/-!
# Lemma 4.6(2) — global descent readiness (PDF pp. 39–41), item L4.6(2)

Stated for the abstract `DescentTree` of `Sec6/Descent.lean` (Definition 4.5). The cost part
Lemma 4.6(1) is a statement about the capped tree over `Comp` (`Sec6/DescentCostC.lean`).
-/

namespace IntegerFactorization

open Real Polynomial

/-- The conclusion of Lemma 4.2(2) on the sampler law `P_alg` (PDF p. 29: "outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`"): a probability
law on `L̃_N ∩ B̃` within `L_N(2/3, −1/2)` of `P_Lap = P₀(· | L̃_N ∩ B̃)` in total variation. -/
def PolyCtx.SamplerLaw (C : PolyCtx) (μ : Dist C.Vec) : Prop :=
  μ.Valid ∧ (∀ c, μ.Supp c → c ∈ C.LNBt) ∧
    ∀ S ⊆ C.LNBt, |μ.prob (· ∈ S) - C.P0 C.LNBt S| ≤ L23 C.N (-1 / 2)

/-- `Q_good(c̃⁽¹⁾, c̃⁽²⁾)`: the `q₀ ∈ Q₀(g₀, g₁)` with `q₀ ∤ c_{1,d} c_{2,d}` and
`Pr[DescentTree(q₀) ≠ FAIL] ≥ 1 − (ln N)^{−2}`. -/
noncomputable def PolyCtx.Qgood (C : PolyCtx) (c₁ c₂ : C.Vec) : Finset ℕ := by
  classical exact (C.P.goodRootPrimes C.g₀ C.g₁).filter fun (q₀ : ℕ) =>
    ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      1 - (log C.N) ^ (-(2 : ℝ)) ≤ ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail

/-- The conclusion of Lemma 4.6(2) for a pair `(c̃⁽¹⁾, c̃⁽²⁾)`. -/
def PolyCtx.DescentReady (C : PolyCtx) (c₁ c₂ : C.Vec) : Prop :=
  Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1 ∧
    3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.Qgood c₁ c₂).card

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

/-! ### Total-variation transfer (used by `step_tv`) -/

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
theorem lemma_4_6_2_step_tv (C : PolyCtx) (μ : Dist C.Vec) (hμ : C.SamplerLaw μ)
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


/-- **L4.6(2) step (leading coefficient)** (PDF p. 40): for a prime `p > B` with
`p ∤ g₀ g₁` (all `p ∣ N` and all `q₀ ∈ Q₀(g₀,g₁)`), shifting `f_{c̃}` by
`3(g₁X − g₀Y)uX^{d−1}`, `u ∼ Unif([−U₀,U₀])`, preserves `L̃_N` and moves `c_d` by `3g₁u`;
Lemma 4.2(2),(4) give `P_Lap(p ∣ c_{ι,d}) ≤ e^{1/16}(2/B + L_N(1/3,−5)) ≤ 3L_N(1/3,−5)`. -/
theorem lemma_4_6_2_step_lead : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ p : ℕ, p.Prime → P.B < p → ¬ p ∣ C.g₀ * C.g₁ →
      C.P0 C.LNBt (C.Bt.filter fun c => (p : ℤ) ∣ C.cd c) ≤ 3 * L13 P.N (-5) := by
  exact shiftSteps_lead

/-- **L4.6(2) step (derivative)** (PDF p. 40): for a prime `p ∣ N`,
`g₁^{d−1} f̃′_ι(c_{ι,d} m_N) ≡ c_{ι,d}^{d−2} ∂f_ι/∂X(g₀,g₁) (mod N)`; the shift
`3(g₁X − g₀Y)uY^{d−1}` fixes `c_{ι,d}` and moves `∂f_ι/∂X(g₀,g₁)` by `3g₁^d u`, so
`P_Lap(p ∤ c_{ι,d}, p ∣ g₁^{d−1} f̃′_ι(c_{ι,d} m_N)) ≤ 3L_N(1/3,−5)`. -/
theorem lemma_4_6_2_step_deriv : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ p : ℕ, p.Prime → p ∣ P.N →
      C.P0 C.LNBt (C.Bt.filter fun c => ¬ (p : ℤ) ∣ C.cd c ∧
          (p : ℤ) ∣ C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN)) ≤
        3 * L13 P.N (-5) := by
  exact shiftSteps_deriv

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
theorem lemma_4_6_2_numeric_sum {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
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
theorem lemma_4_6_2_step_numeric : EvParams fun P =>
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
  have hS := lemma_4_6_2_numeric_sum hP hL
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
  unfold ind; rw [if_pos h]

theorem mem_F1 {p : ℕ} {c : C.Vec} : c ∈ C.F1 p ↔ c ∈ C.Bt ∧ (p : ℤ) ∣ C.cd c := by
  unfold F1; exact Finset.mem_filter

theorem mem_F2 {p : ℕ} {c : C.Vec} : c ∈ C.F2 p ↔ c ∈ C.Bt ∧ ¬ (p : ℤ) ∣ C.cd c ∧
    (p : ℤ) ∣ C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN) := by
  unfold F2; exact Finset.mem_filter

/-- The `gcd` term for a prime `p ∣ N`. -/
noncomputable def pTerm (p : ℕ) (c₁ c₂ : C.Vec) : ℝ :=
  (C.ind (C.F1 p) c₁ + C.ind (C.F1 p) c₂) + (C.ind (C.F2 p) c₁ + C.ind (C.F2 p) c₂)

/-- The term of a root prime `q₀` in the Markov bound. -/
noncomputable def qTerm (q₀ : ℕ) (c₁ c₂ : C.Vec) : ℝ :=
  (C.ind (C.F1 q₀) c₁ + C.ind (C.F1 q₀) c₂) + log C.N ^ 2 * C.treeFail q₀ c₁ c₂

theorem pTerm_nonneg (p : ℕ) (c₁ c₂ : C.Vec) : 0 ≤ C.pTerm p c₁ c₂ := by
  unfold pTerm
  have := C.ind_nonneg (C.F1 p) c₁; have := C.ind_nonneg (C.F1 p) c₂
  have := C.ind_nonneg (C.F2 p) c₁; have := C.ind_nonneg (C.F2 p) c₂
  linarith

theorem qTerm_nonneg (q₀ : ℕ) (c₁ c₂ : C.Vec) : 0 ≤ C.qTerm q₀ c₁ c₂ := by
  unfold qTerm
  have := C.ind_nonneg (C.F1 q₀) c₁; have := C.ind_nonneg (C.F1 q₀) c₂
  have := C.treeFail_nonneg q₀ c₁ c₂
  have : 0 ≤ log C.N ^ 2 * C.treeFail q₀ c₁ c₂ := by positivity
  linarith

/-- The pointwise union bound behind the assembly of Lemma 4.6(2). -/
noncomputable def badBound (c₁ c₂ : C.Vec) : ℝ :=
  ((C.ind (C.Bt \ C.Bcore) c₁ + C.ind (C.Bt \ C.Bcore) c₂) +
    ∑ p ∈ C.N.primeFactors, C.pTerm p c₁ c₂) +
    16 / (C.P.goodRootPrimes C.g₀ C.g₁).card *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTerm q₀ c₁ c₂

theorem badBound_nonneg (c₁ c₂ : C.Vec) : 0 ≤ C.badBound c₁ c₂ := by
  unfold badBound
  have := C.ind_nonneg (C.Bt \ C.Bcore) c₁; have := C.ind_nonneg (C.Bt \ C.Bcore) c₂
  have := Finset.sum_nonneg fun p (_ : p ∈ C.N.primeFactors) => C.pTerm_nonneg p c₁ c₂
  have : 0 ≤ 16 / ((C.P.goodRootPrimes C.g₀ C.g₁).card : ℝ) *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTerm q₀ c₁ c₂ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q₀ _ => C.qTerm_nonneg q₀ c₁ c₂)
  linarith

theorem E2_pair_ind {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (A : Finset C.Vec) :
    C.E2 U U (fun c c' => C.ind A c + C.ind A c') = 2 * C.P0 U A := by
  unfold ind; exact C.E2_pair h A

theorem E2_pTerm {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (p : ℕ) :
    C.E2 U U (C.pTerm p) = 2 * C.P0 U (C.F1 p) + 2 * C.P0 U (C.F2 p) := by
  show C.E2 U U (fun c₁ c₂ => C.pTerm p c₁ c₂) = _
  simp only [pTerm]
  rw [C.E2_add, C.E2_pair_ind h, C.E2_pair_ind h]

theorem E2_qTerm {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (q₀ : ℕ) :
    C.E2 U U (C.qTerm q₀) = 2 * C.P0 U (C.F1 q₀) + log C.N ^ 2 * C.E2 U U (C.treeFail q₀) := by
  show C.E2 U U (fun c₁ c₂ => C.qTerm q₀ c₁ c₂) = _
  simp only [qTerm]
  rw [C.E2_add, C.E2_pair_ind h, C.E2_const_mul]

theorem E2_badBound {U : Finset C.Vec} (h : C.Z0 U ≠ 0) :
    C.E2 U U C.badBound = (2 * C.P0 U (C.Bt \ C.Bcore) +
      ∑ p ∈ C.N.primeFactors, (2 * C.P0 U (C.F1 p) + 2 * C.P0 U (C.F2 p))) +
      16 / (C.P.goodRootPrimes C.g₀ C.g₁).card * ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁,
        (2 * C.P0 U (C.F1 q₀) + log C.N ^ 2 * C.E2 U U (C.treeFail q₀)) := by
  show C.E2 U U (fun c₁ c₂ => C.badBound c₁ c₂) = _
  simp only [badBound]
  rw [C.E2_add, C.E2_add, C.E2_pair_ind h, C.E2_const_mul, C.E2_sum, C.E2_sum]
  simp only [C.E2_pTerm h, C.E2_qTerm h]

open Classical in
theorem bad_le_badBound (hN : C.N ≠ 0) (hlog : 0 < log C.N)
    (hQ : 4 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (C.P.goodRootPrimes C.g₀ C.g₁).card)
    {c₁ c₂ : C.Vec} (h₁ : c₁ ∈ C.LNBt) (h₂ : c₂ ∈ C.LNBt) :
    (if C.DescentReady c₁ c₂ then 0 else 1) ≤ C.badBound c₁ c₂ := by
  have hB₁ := C.LNBt_subset h₁
  have hB₂ := C.LNBt_subset h₂
  by_cases hR : C.DescentReady c₁ c₂
  · rw [if_pos hR]; exact C.badBound_nonneg c₁ c₂
  rw [if_neg hR]
  have hA1 := C.ind_nonneg (C.Bt \ C.Bcore) c₁
  have hA2 := C.ind_nonneg (C.Bt \ C.Bcore) c₂
  have hS1 := Finset.sum_nonneg fun p (_ : p ∈ C.N.primeFactors) => C.pTerm_nonneg p c₁ c₂
  have hS2 : 0 ≤ 16 / ((C.P.goodRootPrimes C.g₀ C.g₁).card : ℝ) *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTerm q₀ c₁ c₂ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q₀ _ => C.qTerm_nonneg q₀ c₁ c₂)
  unfold badBound
  -- core
  by_cases hcore : c₁ ∈ C.Bcore ∧ c₂ ∈ C.Bcore
  swap
  · rcases not_and_or.1 hcore with h | h
    · rw [C.ind_of_mem (Finset.mem_sdiff.2 ⟨hB₁, h⟩)]; linarith
    · rw [C.ind_of_mem (Finset.mem_sdiff.2 ⟨hB₂, h⟩)]; linarith
  -- gcd conditions
  by_cases hg : Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
      Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
      Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1
  swap
  · suffices h : ∃ p ∈ C.N.primeFactors, 1 ≤ C.pTerm p c₁ c₂ by
      obtain ⟨p, hp, h1⟩ := h
      have := Finset.single_le_sum (fun p _ => C.pTerm_nonneg p c₁ c₂) hp
      linarith
    have i11 := fun p => C.ind_nonneg (C.F1 p) c₁
    have i12 := fun p => C.ind_nonneg (C.F1 p) c₂
    have i21 := fun p => C.ind_nonneg (C.F2 p) c₁
    have i22 := fun p => C.ind_nonneg (C.F2 p) c₂
    unfold pTerm
    rcases not_and_or.1 hg with h | h
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      have hpp := (Nat.mem_primeFactors.1 hp).1
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hpp)).dvd_or_dvd hpx with h' | h'
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, h'⟩)]
        linarith [i12 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, h'⟩)]
        linarith [i11 p, i21 p, i22 p]
    rcases not_and_or.1 h with h | h
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      by_cases hc : (p : ℤ) ∣ C.cd c₁
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, hc⟩)]
        linarith [i12 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F2.2 ⟨hB₁, hc, hpx⟩)]
        linarith [i11 p, i12 p, i22 p]
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      by_cases hc : (p : ℤ) ∣ C.cd c₂
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, hc⟩)]
        linarith [i11 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F2.2 ⟨hB₂, hc, hpx⟩)]
        linarith [i11 p, i12 p, i21 p]
  -- the count of `Q_good` is too small: Markov term
  set Q := C.P.goodRootPrimes C.g₀ C.g₁ with hQdef
  have hsub : C.Qgood c₁ c₂ ⊆ Q := Finset.filter_subset _ _
  have hcnt : Q.card < 16 * (Q \ C.Qgood c₁ c₂).card := by
    have hR' : ¬ 3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.Qgood c₁ c₂).card :=
      fun h => hR ⟨hg.1, hg.2.1, hg.2.2, h⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  have hQpos : (0 : ℝ) < Q.card := by
    have := Finset.card_le_card (Finset.sdiff_subset : Q \ C.Qgood c₁ c₂ ⊆ Q)
    have : 0 < Q.card := by omega
    exact_mod_cast this
  have hone : ∀ q₀ ∈ Q \ C.Qgood c₁ c₂, 1 ≤ C.qTerm q₀ c₁ c₂ := by
    intro q₀ hq
    obtain ⟨hq₀, hng⟩ := Finset.mem_sdiff.1 hq
    have hng' : ¬ (¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
        1 - (log C.N) ^ (-(2 : ℝ)) ≤ ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail) :=
      fun h => hng (by unfold Qgood; exact Finset.mem_filter.2 ⟨hq₀, h⟩)
    have hz1 := C.ind_nonneg (C.F1 q₀) c₁
    have hz2 := C.ind_nonneg (C.F1 q₀) c₂
    have htf := C.treeFail_nonneg q₀ c₁ c₂
    have htf2 : 0 ≤ log C.N ^ 2 * C.treeFail q₀ c₁ c₂ := by positivity
    unfold qTerm
    by_cases hdv : (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂
    · have hqp : q₀.Prime := by
        have := (Finset.mem_filter.1 hq₀).1
        unfold Params.rootPrimes at this
        exact (Finset.mem_filter.1 this).2.1
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hqp)).dvd_or_dvd hdv with h' | h'
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, h'⟩)]; linarith
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, h'⟩)]; linarith
    · have hlt : ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail <
          1 - (log C.N) ^ (-(2 : ℝ)) := by
        by_contra h; exact hng' ⟨hdv, not_lt.1 h⟩
      have htf' : C.treeFail q₀ c₁ c₂ =
          1 - ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail := by
        unfold treeFail; rw [if_pos ⟨hcore.1, hcore.2, hdv, hg.1⟩]
      have hrp : (log C.N) ^ (-(2 : ℝ)) = ((log C.N) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hlog.le]; norm_cast
      rw [hrp] at hlt
      have hl2 : 0 < log C.N ^ 2 := by positivity
      have h3 : ((log C.N) ^ 2)⁻¹ < C.treeFail q₀ c₁ c₂ := by rw [htf']; linarith
      have := mul_lt_mul_of_pos_left h3 hl2
      rw [mul_inv_cancel₀ hl2.ne'] at this
      linarith
  have hsum : ((Q \ C.Qgood c₁ c₂).card : ℝ) ≤ ∑ q₀ ∈ Q, C.qTerm q₀ c₁ c₂ := by
    calc ((Q \ C.Qgood c₁ c₂).card : ℝ) = ∑ _q₀ ∈ Q \ C.Qgood c₁ c₂, (1 : ℝ) := by simp
      _ ≤ ∑ q₀ ∈ Q \ C.Qgood c₁ c₂, C.qTerm q₀ c₁ c₂ := Finset.sum_le_sum hone
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun q₀ _ _ => C.qTerm_nonneg q₀ c₁ c₂
  have hcntR : (Q.card : ℝ) < 16 * (Q \ C.Qgood c₁ c₂).card := by exact_mod_cast hcnt
  have : 1 ≤ 16 / (Q.card : ℝ) * ∑ q₀ ∈ Q, C.qTerm q₀ c₁ c₂ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith
  linarith

end PolyCtx

/-- **L4.6(2)** global descent readiness: if `|Q₀(g₀,g₁)| ≥ (4/5)|P₀(g₀,g₁)|` and `μ` is a law on
`L̃_N ∩ B̃` within `L_N(2/3, −1/2)` of `P_Lap` in total variation (Lemma 4.2(2)), then with
`μ ⊗ μ`-probability `≥ 9/10` the leading coefficients and derivative values are coprime to `N` and
`|Q_good| ≥ (3/4)|P₀(g₀,g₁)|`. -/
theorem lemma_4_6_2 (hC : ClassicalInputs) :
    EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
      (C.g₀, C.g₁) ∈ P.Gbox →
      4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
      ∀ μ : Dist C.Vec, C.SamplerLaw μ →
        (9 / 10 : ℝ) ≤ μ.expect fun c₁ => μ.prob fun c₂ => C.DescentReady c₁ c₂ := by
  classical
  have H := (lemma_4_2_2_tails.and lemma_4_6_2_step_lead).and
    ((lemma_4_6_2_step_deriv.and (lemma_4_6_2_step_tree hC)).and
      (lemma_4_6_2_step_numeric.and (Params.rootPrimes_gt_B.and
        (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩))))
  refine H.mono fun P _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ => ?_
  intro C hCP hHyp hg hQ μ hμ
  subst hCP
  set S := ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2),
    (3 * logb 2 C.N) ^ r * (2 * exp (-25 * C.P.llN ^ 2)) with hS
  have hZ := (C.Z0_LNBt_pos hμ).ne'
  have hNne : C.N ≠ 0 := by show C.P.N ≠ 0; omega
  have hlog : 0 < log C.N := Real.log_pos (by exact_mod_cast (by show 1 < C.P.N; omega))
  -- the bound under `P_Lap ⊗ P_Lap`
  have hL5 : 0 ≤ L13 C.N (-5) := (exp_pos _).le
  have hlead : ∀ p, p.Prime → C.P.B < p → ¬ p ∣ C.g₀ * C.g₁ →
      C.P0 C.LNBt (C.F1 p) ≤ 3 * L13 C.N (-5) := fun p hp hBp hpg => by
    have := h2 C rfl hHyp hg p hp hBp hpg
    unfold PolyCtx.F1; convert this
  have hderiv : ∀ p ∈ C.N.primeFactors, C.P0 C.LNBt (C.F2 p) ≤ 3 * L13 C.N (-5) := fun p hp => by
    have := h3 C rfl hHyp hg p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    unfold PolyCtx.F2; convert this
  have hpN : ∀ p ∈ C.N.primeFactors, C.P.B < p ∧ ¬ p ∣ C.g₀ * C.g₁ := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hHyp.1.1 p hpp hpd, fun h => ?_⟩
    have hcop := hHyp.1.2.2.2.2.2.2
    exact hpp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left h hcop).eq_one_of_dvd hpd)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (mul_nonneg
    (by norm_num) (Real.logb_nonneg one_lt_two (by exact_mod_cast (by show 1 ≤ C.P.N; omega)))) _)
    (by positivity)
  have hK : 0 ≤ 6 * L13 C.N (-5) + log C.N ^ 2 * S := by positivity
  have hE : C.E2 C.LNBt C.LNBt (fun c₁ c₂ => if C.DescentReady c₁ c₂ then 0 else 1) ≤
      2 * L13 C.N (-5 / 2) + 12 * C.N.primeFactors.card * L13 C.N (-5) +
        16 * (6 * L13 C.N (-5) + log C.N ^ 2 * S) := by
    refine (C.E2_mono fun c hc c' hc' => C.bad_le_badBound hNne hlog hQ hc hc').trans ?_
    rw [C.E2_badBound hZ]
    have hA := (h1 C rfl hHyp).2.1
    have hsp : ∑ p ∈ C.N.primeFactors, (2 * C.P0 C.LNBt (C.F1 p) + 2 * C.P0 C.LNBt (C.F2 p)) ≤
        12 * C.N.primeFactors.card * L13 C.N (-5) := by
      calc _ ≤ ∑ p ∈ C.N.primeFactors, (12 * L13 C.N (-5)) := Finset.sum_le_sum fun p hp => by
              have := hlead p (Nat.prime_of_mem_primeFactors hp) (hpN p hp).1 (hpN p hp).2
              have := hderiv p hp; linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    set Q := C.P.goodRootPrimes C.g₀ C.g₁ with hQdef
    have hterm : ∀ q₀ ∈ Q, 2 * C.P0 C.LNBt (C.F1 q₀) + log C.N ^ 2 * C.E2 C.LNBt C.LNBt
        (C.treeFail q₀) ≤ 6 * L13 C.N (-5) + log C.N ^ 2 * S := fun q₀ hq₀ => by
      have hr : q₀ ∈ C.P.rootPrimes C.g₀ C.g₁ := (Finset.mem_filter.1 hq₀).1
      have hr' := hr
      unfold Params.rootPrimes at hr'
      obtain ⟨-, hqp, hqd⟩ := Finset.mem_filter.1 hr'
      have h1' := hlead q₀ hqp (h6 _ _ q₀ hr) fun h =>
        hqd (h.trans ⟨3 * C.P.N, by ring⟩)
      have h2' := h4 C rfl hHyp hg q₀ hq₀
      have := mul_le_mul_of_nonneg_left h2' (sq_nonneg (log (C.N : ℝ)))
      linarith
    have hsq : 16 / (Q.card : ℝ) * ∑ q₀ ∈ Q, (2 * C.P0 C.LNBt (C.F1 q₀) +
        log C.N ^ 2 * C.E2 C.LNBt C.LNBt (C.treeFail q₀)) ≤
        16 * (6 * L13 C.N (-5) + log C.N ^ 2 * S) := by
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, div_zero, zero_mul]; positivity
      · have hc : (0 : ℝ) < Q.card := by exact_mod_cast hpos
        calc _ ≤ 16 / (Q.card : ℝ) * (Q.card * (6 * L13 C.N (-5) + log C.N ^ 2 * S)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = _ := by field_simp
    linarith
  have htv := lemma_4_6_2_step_tv C μ hμ (fun c₁ c₂ => if C.DescentReady c₁ c₂ then 0 else 1)
    (fun x y => by constructor <;> split_ifs <;> norm_num)
  have hprob : (μ.expect fun c₁ => μ.prob fun c₂ => C.DescentReady c₁ c₂) =
      1 - μ.expect (fun c₁ => μ.expect fun c₂ => if C.DescentReady c₁ c₂ then 0 else 1) := by
    rw [← Dist.expect_one_sub hμ.1]
    congr 1; funext c₁
    unfold Dist.prob; rw [← Dist.expect_one_sub hμ.1]
    congr 1; funext c₂; split_ifs <;> norm_num
  rw [hprob]
  have h5' := h5
  simp only [PolyCtx.N] at *
  linarith

end IntegerFactorization
