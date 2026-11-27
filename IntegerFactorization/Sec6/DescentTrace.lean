import IntegerFactorization.Sec6.DescentTraceBase
import IntegerFactorization.Sec6.DescentTraceBound
import IntegerFactorization.Sec6.DescentTraceNum

namespace IntegerFactorization

open Real

/-- The structural and numerical facts behind the trace bound, for large `N`
(`DescCtx.TraceGood`): the ladder facts of Lemma 2.8(3), the box coordinates `≤ Q₀`, and the
size estimates `f_ι(a), n_rat, Δ_t ≤ N^{1/10}` (PDF p. 39). -/
theorem descentTraceGood : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      P.B < q₀ ∧ q₀ ≤ P.Q0 ∧ (DescCtx.mk C c₁ c₂).TraceGood ((P.N : ℝ) ^ ((1 : ℝ) / 10)) := by
  refine ((lemma_2_8_3_ladder.and Params.evLargeN).and Params.rootPrimes_gt_B).mono
    fun P hP h => ?_
  obtain ⟨⟨hlad, hL⟩, hB⟩ := h
  obtain ⟨hJ4, -, -, -, -, hlad5⟩ := hlad
  intro C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀
  subst hCP
  have hq0Q : q₀ ≤ C.P.Q0 := by
    unfold Params.rootPrimes at hq₀
    exact (Finset.mem_Ioc.1 (Finset.mem_filter.1 hq₀).1).2
  have hbox : ∀ q, C.P.B < q → q ≤ C.P.Q0 → ∀ w ∈ C.P.Bq q, DescCtx.Small C.P.Q0 w := by
    intro q h1 h2 w hw
    obtain ⟨hw1, hw2⟩ := Params.Bq_nonneg hw
    obtain ⟨-, b2, -, b4⟩ := Params.box_facts hw
    have hEq := Params.Efun_lt hP hL h1 h2
    have hq : (q : ℝ) ≤ C.P.Q0 := by exact_mod_cast h2
    have hE0 : (0 : ℝ) ≤ C.P.Efun q := Nat.cast_nonneg _
    refine ⟨hw1, ?_, hw2, ?_⟩
    · have : (w.1 : ℝ) ≤ C.P.Q0 := by linarith
      exact_mod_cast this
    · have : (w.2 : ℝ) ≤ C.P.Q0 := by linarith
      exact_mod_cast this
  have hmem : ∀ c ∈ C.LNBt, c ∈ C.Bt := fun c hc => C.LNBt_subset hc
  refine ⟨hB C.g₀ C.g₁ q₀ hq₀, hq0Q, ?_⟩
  refine ⟨hJ4, fun j => ?_, hlad5, fun j q hj hq => Params.bucket_eq hP hL hj hq, hbox,
    Params.Q0sq_le_tenth hP hL, ?_, ?_⟩
  · unfold Params.ycap; exact Params.Y_le_Q0 hP hL _
  · intro q h1 h2 w hw s
    cases s
    · exact C.f_le_tenth hP hL hC h1 h2 hw (hmem c₁ hc₁)
    · exact C.f_le_tenth hP hL hC h1 h2 hw (hmem c₂ hc₂)
  · intro q h1 h2 w hw
    obtain ⟨⟨-, -, -, -, hg1, -⟩, -⟩ := hC
    exact Params.nrat_le_tenth hP hL hg1 h1 h2 hw

/-- **Lemma 4.6(1), both halves at once.** On every atom of the traced law, the node count is
at most `nodeBd ⌊log₂ N⌋ ⌊J/2⌋` and every `Factor` argument lies in `[2, N^{1/10}]`. -/
theorem descentTree_trace : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        x.2.nodes ≤ nodeBd (Nat.log 2 P.N) (P.J / 2) ∧
          ∀ m ∈ x.2.fargs, 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  refine descentTraceGood.mono fun P hP h => ?_
  intro C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀
  obtain ⟨hq1, hq2, hG⟩ := h C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀
  subst hCP
  intro x hx
  exact (DescCtx.okAll_descentTreeT _ hG q₀ hq1 hq2 x hx).1

/-- **L4.6(1), tree-size half** (PDF p. 39; deterministic, per execution). For large `N`, on
**every** execution of `DescentTree(q₀)` — every atom of the traced law, whether it ends in
success, `FAIL` or `SPLIT` — the number of nodes visited is at most `(log₂ N)^{⌈J/2⌉+1}`.

Paper proof: root children lie in buckets `≥ 2` and children of `q ∈ I_j` in buckets `≥ j + 2`
(empty for `j ≥ J − 2`), so the depth is `≤ ⌈J/2⌉`; a node has at most `ω(C_ι) + ω(C_ι′) ≤ log₂ N`
children since `C_ι C_ι′ ≤ N`; hence at most `∑_{r ≤ ⌈J/2⌉} (log₂ N)^r ≤ (log₂ N)^{⌈J/2⌉+1}`
nodes.

Stated for every root prime `q₀ ∈ P₀(g₀, g₁)` (`rootPrimes`): the paper's proof uses only
`q₀ ≤ Q₀` (the number), not rational goodness, and Definition 6.1 calls `DescentTree` on every
`q₀ ∈ A_m ∪ B_m ⊆ P₀(g₀, g₁)` (`Phase.trialLaw`). The good-root-prime case is
`descentTree_nodeCount_bound_good`. -/
theorem descentTree_nodeCount_bound : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x => (x.2.nodes : ℝ) ≤ P.descentNodes := by
  refine (descentTree_trace.and Params.evLargeN).mono fun P hP h' => ?_
  obtain ⟨h, hL⟩ := h'
  intro C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀ x hx
  have hn := (h C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀ x hx).1
  have h2 : 2 ≤ Nat.log 2 P.N :=
    Nat.le_log_of_pow_le (by norm_num) (by have := hP.four_le_N; omega)
  have h1 : x.2.2.nodes ≤ nodeBd (Nat.log 2 P.N) ((P.J + 1) / 2) :=
    hn.trans (nodeBd_mono _ (Nat.div_le_div_right (by omega)))
  have h3 := nodeBd_lt_pow h2 ((P.J + 1) / 2)
  have h4 : x.2.2.nodes ≤ Nat.log 2 P.N ^ ((P.J + 1) / 2 + 1) := by omega
  have h5 : (x.2.2.nodes : ℝ) ≤ (Nat.log 2 P.N : ℝ) ^ ((P.J + 1) / 2 + 1) := by exact_mod_cast h4
  exact h5.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_le_logb _ _) _)


/-- **L4.6(1), cofactor half** (PDF p. 39; deterministic, per execution). For large `N`, on
every execution of `DescentTree(q₀)`, every integer `m` passed to `Factor` satisfies
`2 ≤ m ≤ N^{1/10}`.

Paper proof: every evaluated integer obeys `1 ≤ f_ι(a) ≤ 2 M E_{Q₀}^d = N^{1/12+o(1)}`,
`1 ≤ n_rat ≤ 4 E_{Q₀} G / Q₀ ≤ L_N(2/3, 3)` and `1 ≤ Δ_t ≤ E_{Q₀}² ≤ L_N(2/3, 0.35)`, all
`≤ N^{1/10}`; `m ≥ 2` is the convention of `FactorPos`. The bounds use `(g₀, g₁) ∈ [G, 2G]²`
(`C.Hyp`), the coefficient box (`c̃ ∈ L̃_N ∩ B̃`) and `q₀ ≤ Q₀`. -/
theorem descentTree_cofactor_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        ∀ m ∈ x.2.fargs, 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  refine descentTree_trace.mono fun P _ h => ?_
  intro C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀ x hx
  exact (h C hCP hC c₁ hc₁ c₂ hc₂ q₀ hq₀ x hx).2

/-- The tree-size half for good root primes `q₀ ∈ Q₀(g₀, g₁) ⊆ P₀(g₀, g₁)`, with the bound
`exp((ln ln N)²)` (the form consumed by the cost half `lemma_4_6_1`). -/
theorem descentTree_nodeCount_bound_good : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        (x.2.nodes : ℝ) ≤ exp (P.llN ^ 2) := by
  classical
  refine (descentTree_nodeCount_bound.and descentNodes_le_exp).mono fun P _ ⟨h1, h2⟩ => ?_
  intro C hC hH c₁ hc₁ c₂ hc₂ q₀ hq x hx
  exact (h1 C hC hH c₁ hc₁ c₂ hc₂ q₀ (Finset.mem_of_mem_filter _ hq) x hx).trans h2

/-- The cofactor half for good root primes. -/
theorem descentTree_cofactor_le_good : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        ∀ m ∈ x.2.fargs, 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  classical
  refine descentTree_cofactor_le.mono fun P _ h => ?_
  intro C hC hH c₁ hc₁ c₂ hc₂ q₀ hq
  exact h C hC hH c₁ hc₁ c₂ hc₂ q₀ (Finset.mem_of_mem_filter _ hq)

end IntegerFactorization
