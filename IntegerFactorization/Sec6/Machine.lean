import IntegerFactorization.Sec4.Concentration
import IntegerFactorization.Sec4.Sampler
import IntegerFactorization.Sec5.Algorithms
import IntegerFactorization.Sec3.Algorithms
import IntegerFactorization.Model.Compile
import IntegerFactorization.Sec6.Descent

/-!
# Definition 4.5, Lemma 4.6, Definition 6.1 and the proof of Theorem 1.1 at program level
(`paper.txt:3129–3371`, `3670–4014`) — items D4.5, L4.6(1), L4.6(2), D6.1, T6.1–T6.4

The factoring program is one `Prog` whose procedure table contains `Factor`, `SingleSplit`, the
outer phase of `SingleSplit`, and `DescentTree` (with `AlgNode`). Primality tests use the primitive
`primeTest` (AKS, classical input C8 via `Model.compile`); the parameters come from the programs
`pp` (L2.8(0)). The remaining subroutines come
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
noncomputable def factorProgram (pp : ParamProgs) : FactorProgram := sorry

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

/-- **L4.6(1)** deterministic tree size and cofactor bound, in cost form: the expected cost of
`DescentTree` is at most `exp((ln ln N)²) L_N(1/3, 2.06)` times the cost of a call of `Factor`
on an integer `≤ N^{1/10}` (plus `(ln N)^K`). Its space is `(ln N)^K` plus that of one such call. -/
theorem lemma_4_6_1 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    let fp := factorProgram pp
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

/-- **T6.1** (§6 Step 1) zero-error correctness and termination: on every coin sequence,
`Factor(N)` halts with the exact factorization. (The paper also bounds the worst-case time by
`C₁ N (log₂ N)³` via 1:1 interleaving with trial division on a Turing machine; that bound is not
used and is not stated here. Termination on every coin sequence comes from the phase cap with
trial-division fallback, `PLAN.md` D6.1 option B.) -/
theorem step_6_1 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, (factorProgram pp).factorP.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N := by
  sorry

/-- **T6.2** (§6 Step 2) worst-case workspace `S(N) ≤ L_N[1/3, 38]`. -/
theorem step_6_2 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    LeL13 (fun N => ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  sorry

/-- **T6.3** (§6 Step 3) for large odd composite `N` that is not a prime power and has no prime
factor `≤ B`, one outer phase of `SingleSplit(N)` returns a proper divisor with probability
`> 1/3`. -/
theorem step_6_3 (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p) →
      (1 / 3 : ℝ≥0∞) < (factorProgram pp).phaseP.prob [(N : ℤ)]
        {o | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N} := by
  sorry

/-- **T6.4** (§6 Step 4) expected running time `E[T(N)] ≤ L_N[1/3, 104]`. -/
theorem step_6_4 (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    LeL13 (fun N => (factorProgram pp).factorP.expTime [(N : ℤ)]) 104 := by
  sorry

/-- **Theorem 1.1 at program level**: a zero-error factoring program, halting on every coin
sequence, with expected time `L_N[1/3, 104]` and worst-case space `L_N[1/3, 38]`. -/
theorem factoring_program_exists (hC : ClassicalInputs) : ∃ p : Prog,
    (∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, p.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N) ∧
    LeL13 (fun N => p.expTime [(N : ℤ)]) 104 ∧
    LeL13 (fun N => (p.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  obtain ⟨pp, K, hpp⟩ := lemma_2_8_0
  exact ⟨(factorProgram pp).factorP, step_6_1 pp K hpp,
    step_6_4 hC pp K hpp, step_6_2 pp K hpp⟩

end IntegerFactorization
