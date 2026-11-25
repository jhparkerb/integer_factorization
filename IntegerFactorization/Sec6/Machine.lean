import IntegerFactorization.Sec4.Concentration
import IntegerFactorization.Sec4.Sampler
import IntegerFactorization.Sec5.Algorithms
import IntegerFactorization.Sec3.Algorithms
import IntegerFactorization.Model.Compile

/-!
# Definition 4.5, Lemma 4.6, Definition 6.1 and the proof of Theorem 1.1 at program level
(`paper.txt:3129–3371`, `3670–4014`) — items D4.5, L4.6(1), L4.6(2), D6.1, T6.1–T6.4

The factoring program is one `Prog` whose procedure table contains `Factor`, `SingleSplit`, the
outer phase of `SingleSplit`, and `DescentTree` (with `AlgNode`). Its subroutines are AKS (`aks`,
classical input C8) and the parameter programs `pp` (L2.8(0)). The remaining subroutines come
from the algorithmic lemmas. **The program itself is not yet written** (`sorry`): items D4.5 and
D6.1.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The factoring program and the entry points of its main procedures. -/
structure FactorProgram where
  prog : Prog
  /-- `Factor(N)`: input `[N]`, output `[p₁, e₁, …, p_k, e_k]`. -/
  factor : ℕ
  /-- One outer phase of `SingleSplit(N)` (Steps 1–5): input `[N]`, output `[d*]` (a proper
  divisor) or `[]`. -/
  outerPhase : ℕ
  /-- `DescentTree(q₀)`: input `C.input ++ [q₀] ++ c̃⁽¹⁾ ++ c̃⁽²⁾`; output `[0]` (FAIL),
  `[1, g]` (SPLIT), or `2 :: relations`. -/
  descent : ℕ

/-- **D4.5 + D6.1** The program (to be written). -/
noncomputable def factorProgram (aks : Prog) (pp : ParamProgs) : FactorProgram := sorry

namespace FactorProgram

variable (fp : FactorProgram)

def factorP : Prog := fp.prog.entry fp.factor
def phaseP : Prog := fp.prog.entry fp.outerPhase
def descentP : Prog := fp.prog.entry fp.descent

/-- Input of `DescentTree(q₀)`. -/
def descentInput (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) : List ℤ :=
  C.input ++ [(q₀ : ℤ)] ++ C.encVec c₁ ++ C.encVec c₂

/-- `DescentTree(q₀)` does not fail. -/
def NotFail : Set (List ℤ) := {o | o.headD 0 ≠ 0}

end FactorProgram

/-- `f̃_{c̃}(X) = X^d + ∑_{i<d} cᵢ c_d^{d−1−i} Xⁱ`. -/
noncomputable def PolyCtx.ftil (C : PolyCtx) (c : C.Vec) : ℤ[X] :=
  X ^ C.d + ∑ i : Fin (C.d + 1), if (i : ℕ) < C.d then
    Polynomial.C (C.coeff c i * C.coeff c (Fin.last _) ^ (C.d - 1 - i)) * X ^ (i : ℕ) else 0

/-- `c_{ι,d}`. -/
def PolyCtx.cd (C : PolyCtx) (c : C.Vec) : ℤ := C.coeff c (Fin.last _)

/-- **L4.6(1)** deterministic tree size and cofactor bound, in cost form: the expected cost of
`DescentTree` is at most `exp((ln ln N)²) L_N(1/3, 2.06)` times the cost of a call of `Factor`
on an integer `≤ N^{1/10}` (plus `(ln N)^K`). Its space is `(ln N)^K` plus that of one such call. -/
theorem lemma_4_6_1 (aks : Prog) (pp : ParamProgs) (K : ℝ) (haks : AKSSpec aks) (hpp : pp.Good K) :
    let fp := factorProgram aks pp
    ∃ K' : ℝ, EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ (q₀ : ℕ) (c₁ c₂ : C.Vec), c₁ ∈ C.LNBt → c₂ ∈ C.LNBt →
        let x := FactorProgram.descentInput C q₀ c₁ c₂
        let S : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10)
        fp.descentP.expTime x ≤ ENNReal.ofReal (exp (P.llN ^ 2) * L13 P.N 2.06) *
          (ENNReal.ofReal ((logb 2 P.N) ^ K') + ⨆ (m : ℕ) (_ : S m), fp.factorP.expTime [(m : ℤ)]) ∧
        (fp.descentP.worstSpace x : ℝ≥0∞) ≤
          ENNReal.ofReal ((logb 2 P.N) ^ K') + ⨆ (m : ℕ) (_ : S m),
            (fp.factorP.worstSpace [(m : ℤ)] : ℝ≥0∞) := by
  sorry

open Classical in
/-- **L4.6(2)** global descent readiness: if `|Q₀(g₀,g₁)| ≥ (4/5)|P₀(g₀,g₁)|` and `μ` is any law on
`L̃_N ∩ B̃` within `2 L_N(2/3, −1/2)` of `P_Lap` in total variation, then with `μ ⊗ μ`-probability
`≥ 9/10` the leading coefficients and derivative values are coprime to `N` and
`|Q_good| ≥ (3/4)|P₀(g₀,g₁)|`, where `Q_good` is the set of `q₀ ∈ Q₀(g₀,g₁)` with
`q₀ ∤ c_{1,d} c_{2,d}` and `Pr_ω[DescentTree(q₀) ≠ FAIL] ≥ 1 − (ln N)^{−2}`. -/
theorem lemma_4_6_2 (hC : ClassicalInputs) (aks : Prog) (pp : ParamProgs) (K : ℝ)
    (haks : AKSSpec aks) (hpp : pp.Good K) :
    let fp := factorProgram aks pp
    EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      (C.g₀, C.g₁) ∈ P.Gbox →
      4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
      ∀ μ : C.Vec →₀ ℝ, (∀ c, 0 ≤ μ c) → (∀ c ∈ μ.support, c ∈ C.LNBt) →
        μ.sum (fun _ m => m) = 1 →
        (∀ S ⊆ C.LNBt, |∑ c ∈ S, μ c - C.P0 C.LNBt S| ≤ 2 * L23 P.N (-1 / 2)) →
        let Good : C.Vec → C.Vec → Prop := fun c₁ c₂ =>
          Int.gcd (C.cd c₁ * C.cd c₂) P.N = 1 ∧
          Int.gcd (C.g₁ ^ (P.d - 1) * (derivative (C.ftil c₂)).eval (C.cd c₁ * C.mN)) P.N = 1 ∧
          Int.gcd (C.g₁ ^ (P.d - 1) * (derivative (C.ftil c₁)).eval (C.cd c₂ * C.mN)) P.N = 1 ∧
          3 * (P.rootPrimes C.g₀ C.g₁).card ≤ 4 *
            ((P.goodRootPrimes C.g₀ C.g₁).filter fun (q₀ : ℕ) =>
              ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
              1 - (log P.N) ^ (-(2 : ℝ)) ≤
                (fp.descentP.prob (FactorProgram.descentInput C q₀ c₁ c₂)
                  FactorProgram.NotFail).toReal).card
        (9 / 10 : ℝ) ≤ ∑ c₁ ∈ μ.support, ∑ c₂ ∈ μ.support,
          if Good c₁ c₂ then μ c₁ * μ c₂ else 0 := by
  sorry

/-- **T6.1** (§6 Step 1) zero-error correctness and deterministic termination: on every coin
sequence, `Factor(N)` halts within `K N (log₂ N)³ + K` steps with the exact factorization. -/
theorem step_6_1 (aks : Prog) (pp : ParamProgs) (K : ℝ) (haks : AKSSpec aks) (hpp : pp.Good K) :
    ∃ K' : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, (factorProgram aks pp).factorP.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N ∧ (r.time : ℝ) ≤ K' * N * logb 2 N ^ 3 + K' := by
  sorry

/-- **T6.2** (§6 Step 2) worst-case workspace `S(N) ≤ L_N[1/3, 38]`. -/
theorem step_6_2 (aks : Prog) (pp : ParamProgs) (K : ℝ) (haks : AKSSpec aks) (hpp : pp.Good K) :
    LeL13 (fun N => ((factorProgram aks pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  sorry

/-- **T6.3** (§6 Step 3) for large odd composite `N` that is not a prime power and has no prime
factor `≤ B`, one outer phase of `SingleSplit(N)` returns a proper divisor with probability
`> 1/3`. -/
theorem step_6_3 (hC : ClassicalInputs) (aks : Prog) (pp : ParamProgs) (K : ℝ)
    (haks : AKSSpec aks) (hpp : pp.Good K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p) →
      (1 / 3 : ℝ≥0∞) < (factorProgram aks pp).phaseP.prob [(N : ℤ)]
        {o | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N} := by
  sorry

/-- **T6.4** (§6 Step 4) expected running time `E[T(N)] ≤ L_N[1/3, 104]`. -/
theorem step_6_4 (hC : ClassicalInputs) (aks : Prog) (pp : ParamProgs) (K : ℝ)
    (haks : AKSSpec aks) (hpp : pp.Good K) :
    LeL13 (fun N => (factorProgram aks pp).factorP.expTime [(N : ℤ)]) 104 := by
  sorry

/-- **Theorem 1.1 at program level**: a zero-error factoring program, halting on every coin
sequence, with expected time `L_N[1/3, 104]` and worst-case space `L_N[1/3, 38]`. -/
theorem factoring_program_exists (hC : ClassicalInputs) : ∃ p : Prog,
    (∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, p.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N) ∧
    LeL13 (fun N => p.expTime [(N : ℤ)]) 104 ∧
    LeL13 (fun N => (p.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  obtain ⟨aks, haks⟩ := hC.aks
  obtain ⟨pp, K, hpp⟩ := lemma_2_8_0
  obtain ⟨K', h1⟩ := step_6_1 aks pp K haks hpp
  exact ⟨(factorProgram aks pp).factorP, fun N hN ω => by
      obtain ⟨r, hr, he, -⟩ := h1 N hN ω
      exact ⟨r, hr, he⟩,
    step_6_4 hC aks pp K haks hpp, step_6_2 aks pp K haks hpp⟩

end IntegerFactorization
