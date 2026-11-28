import IntegerFactorization.Sec4.Concentration
import IntegerFactorization.Sec4.Sampler
import IntegerFactorization.Sec5.Algorithms
import IntegerFactorization.Sec3.Algorithms
import IntegerFactorization.Model.Compile
import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec6.FactorProgram

/-!
# Definition 4.5, Lemma 4.6, Definition 6.1 and the proof of Theorem 1.1 at program level
(PDF pp. 38–41, 44–49) — items D4.5, L4.6(1), L4.6(2), D6.1, T6.1–T6.4

The factoring program is one `Prog` whose procedure table contains `Factor`, `SingleSplit`, the
outer phase of `SingleSplit`, and `DescentTree` (with `AlgNode`). Primality tests use the primitive
`primeTest` (AKS, classical input C8 via `Model.compile`); the parameters come from the programs
`pp` (L2.8(0)). The remaining subroutines come
from the algorithmic lemmas. The program itself is written (`factorProgram`, items D4.5 and D6.1);
the open items are the assembly theorems `lemma_4_6_1`, `step_6_1` and `step_6_3` below
(each still `sorry`).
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
  /-- `SingleSplit(N)` (parameters, `ParamsValid` test, outer-phase loop with cap `⌈3 L̂₁⌉`, then
  trial-division fallback; D9a): input `[N]`, output `[d*]` with `1 < d* < N`, `d* ∣ N`.
  D9a is to be undone (owner decision 2026-11-27). -/
  singleSplit : ℕ
  /-- `DescentTree(q₀)`: input `C.input ++ [q₀] ++ c̃⁽¹⁾ ++ c̃⁽²⁾`; output `[0]` (FAIL),
  `[1, g]` (SPLIT), or `2 :: relations`. -/
  descent : ℕ

/-- **D4.5 + D6.1** The program: the table `FP.table pp (FP.stdLib pp)` (Sec6/FactorProgram.lean),
`Factor` = procedure `0`, `SingleSplit` = `1`, the outer phase = `2`, `DescentTree` = `3` (it reads
its input word from array `0`, convention (B) of Sec6/FactorProgramBase.lean). -/
noncomputable def factorProgram (pp : ParamProgs) : FactorProgram where
  prog := ⟨FP.table pp (FP.stdLib pp), FP.Idx.factor⟩
  factor := FP.Idx.factor
  outerPhase := FP.Idx.outerPhase
  singleSplit := FP.Idx.singleSplit
  descent := FP.Idx.descent

namespace FactorProgram

variable (fp : FactorProgram)

def factorP : Prog := fp.prog.entry fp.factor
def phaseP : Prog := fp.prog.entry fp.outerPhase
def singleSplitP : Prog := fp.prog.entry fp.singleSplit
def descentP : Prog := fp.prog.entry fp.descent

/-- Input of `DescentTree(q₀)`. -/
def descentInput (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) : List ℤ :=
  C.input ++ [(q₀ : ℤ)] ++ C.encVec c₁ ++ C.encVec c₂

/-- `DescentTree(q₀)` does not fail. -/
def NotFail : Set (List ℤ) := {o | o.headD 0 ≠ 0}

/-- Start frame of the `DescentTree` entry point: the variable-length descent input word is placed
in **array `0`** (so the procedure can iterate over it via `runFr`/`.get`/`.len`), with no scalars.
This is the frame convention the program laws (`Sec6/ProgLaw.lean`) already use; `descTime`/
`descSpace`/`lemma_4_6_1` are stated against it (owner decision, round 3b). -/
def descentFrame (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) : Frame :=
  ⟨[], [descentInput C q₀ c₁ c₂]⟩

end FactorProgram

/-- **L4.6(1)**, cost half, for a root prime `q₀ ∈ P₀(g₀, g₁)` (`rootPrimes`; owner decision,
round 3b — the phase calls `DescentTree` on every `q₀ ∈ A_m ∪ B_m ⊆ P₀(g₀, g₁)`, so the cost bound
must hold there, and the paper's tree-size proof uses only `q₀ ≤ Q₀`, not rational goodness).
Deterministic tree size and cofactor bound, in cost form: the expected cost of `DescentTree` is at
most `exp((ln ln N)²) L_N(1/3, 2.06)` times the cost of a call of `Factor` on an integer
`≤ N^{1/10}` (plus `(ln N)^K`). Its space is `(ln N)^K` plus that of one such call.

The descent is entered from `descentFrame` (variable-length data in array `0`), so the costs are the
frame-started `expTimeFr`/`worstSpaceFr`; `⟨[], [x]⟩` is `descentFrame C q₀ c₁ c₂` unfolded. -/
theorem lemma_4_6_1 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    let fp := factorProgram pp
    ∃ K' : ℝ, EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ (q₀ : ℕ) (c₁ c₂ : C.Vec), c₁ ∈ C.LNBt → c₂ ∈ C.LNBt →
        q₀ ∈ P.rootPrimes C.g₀ C.g₁ →
        let x := FactorProgram.descentInput C q₀ c₁ c₂
        let S : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10)
        fp.descentP.expTimeFr ⟨[], [x]⟩ ≤ ENNReal.ofReal (exp (P.llN ^ 2) * L13 P.N 2.06) *
          (ENNReal.ofReal ((logb 2 P.N) ^ K') + ⨆ (m : ℕ) (_ : S m), fp.factorP.expTime [(m : ℤ)]) ∧
        (fp.descentP.worstSpaceFr ⟨[], [x]⟩ : ℝ≥0∞) ≤
          ENNReal.ofReal ((logb 2 P.N) ^ K') + ⨆ (m : ℕ) (_ : S m),
            (fp.factorP.worstSpace [(m : ℤ)] : ℝ≥0∞) := by
  sorry

/-- **T6.1** (§6 Step 1) zero-error correctness and termination: on every coin sequence,
`Factor(N)` halts with the exact factorization. (The paper also bounds the worst-case time by
`C₁ N (log₂ N)³` via 1:1 interleaving with trial division on a Turing machine; that bound is not
used and is not stated here. Termination on every coin sequence comes from the phase cap with
trial-division fallback.)

Deviation (owner-accepted 2026-11-28): the program's phase cap is `⌈3 L̂₁⌉`, `L̂₁` the parameter
word's computable approximation of `ln N`, not D9a's `⌈3 ln N⌉`; see `docs/DEVIATIONS-draft.md`. -/
theorem step_6_1 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, (factorProgram pp).factorP.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N := by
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

end IntegerFactorization
