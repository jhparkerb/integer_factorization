module

public import IntegerFactorization.Sec6.FactorC
public import IntegerFactorization.Sec6.BudgetC
public import IntegerFactorization.Sec6.FactorWorstTimeC
public import IntegerFactorization.ClassicalInputs

@[expose] public section

/-!
# Theorem 1.1 (PDF p. 2), in the paper's cost model: statement and proof

The paper proves its bounds for algorithms whose §2.1 primitives have stated costs (PDF pp. 7–8),
costs added up; it never builds a machine. This formalization states Theorem 1.1 the same way.

* The model (`CostModel.lean`) is the cost-and-coins monad `Comp`: on a fair-coin sequence
  `ω ∈ {0,1}^ℕ` (Def. 2.1, PDF p. 7) a computation diverges or returns a value with its time
  (Def. 2.1 "transitions") and peak space (Def. 2.1 "cells visited …, excluding the coin tape").
  `Comp.time` and `Comp.space` are the charged steps' time and the work tape's space; the bounds
  are stated with the input and output tapes Def. 2.1 also counts: `Comp.tapeTime` (one more
  transition per output bit), `Comp.tapeSpace` (input bits `+` workspace `+` output bits),
  `Comp.worstTapeSpace` (`S_M(N) = sup_ω S_M(N; ω)`), `Comp.expTapeTime` (`E_ω[T_M(N; ω)]`);
  `Comp.Halts` (termination within finite time on every coin sequence, Remark 1.2(b–c)).
* The §2.1 primitives are the hypothesis `Primitives`, each with its stated cost; the paper's
  cited classical results are the hypothesis `ClassicalInputs`. The larger steps whose cost the
  paper states without deriving it from primitives (e.g. `Γ̃`;
  `docs/costs.md` §B) are each charged in one step, at a cost within the stated bound given by
  the hypothesis `sc : StatedStepCosts prim.C`; the theorem holds for every such `sc`, and
  `StatedStepCosts.exact` (each step at exactly its bound) shows the hypothesis is satisfiable.
* The theorem is about the **named** algorithm `Factor` (Definition 6.1, PDF pp. 44–45;
  `Sec6/FactorC.lean`), which the reader audits to be the paper's algorithm.
  Steps between primitive calls are free, as in the paper.
* The output is the returned value, the sorted factorization `p₁ < ⋯ < p_k` (PDF p. 2), as the
  list `sortedFactorization N` of pairs `(pᵢ, eᵢ)`.
* The bounds are the paper's square-bracket `limsup` bounds (abstract, PDF p. 1), as the paper
  defines them: `LeL13Paper` (`Asymp/LNotation.lean`).

* The root `Theorem_1_1` states Theorem 1.1 (PDF p. 2, `paper.txt:70-90`) and nothing more. Two
  stronger facts of the proof are stated after it: `factor_halts` (`Factor(N)` halts on every coin
  sequence, where clause (1) asks for probability 1) and `factor_halts_within` (Step 1 of the
  proof, PDF pp. 46–47: one constant `C₁`, depending on the primitives' constant, with
  `T(Factor(N); ω) ≤ C₁ N (log₂ N)³` for every `N ≥ 2` and every coin sequence `ω`).

**Not formalized:** the effectivity of the constants (the end of clause (2) and Remark 1.2(a),
PDF p. 2).

The proof follows "Proof of Theorem 1.1 … in four steps" (PDF pp. 46–49):
* Step 1: `factorC_returns_meas_out_eq` (zero error, termination on every coin sequence,
  measurability), `halts_factorC` and `exists_factorC_time_le` (the worst-case time
  `C₁ N (log₂ N)³`; with the output tape, `factor_halts_within`);
* Step 2: `factorC_worstSpace_leL13` (workspace);
* Step 3: `phaseC_facBelow_one_third` (one outer phase succeeds with probability `> 1/3`, used
  inside Step 4);
* Step 4: `factorC_expTime_leL13` (expected time).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-- The paper's sorted factorization `N = ∏ pᵢ^{eᵢ}`, `p₁ < ⋯ < p_k` (PDF p. 2), as a list of
`(prime, exponent)` pairs in increasing prime order. -/
noncomputable def sortedFactorization (N : ℕ) : List (ℕ × ℕ) :=
  (N.primeFactors.sort (· ≤ ·)).map fun p => (p, N.factorization p)

section Tapes

open Real Filter


/-! ### The input and output tapes (Def. 2.1, PDF p. 7) -/

namespace Comp

variable {α : Type} [Sized α] (c : Comp α)

/-- `T_M(N; ω)` of Def. 2.1 (PDF p. 7, "transitions"): the run's time plus one transition per
bit of the returned value written on the output tape; `⊤` on a diverging run. -/
noncomputable def tapeTime (ω : ℕ → Bool) : ℕ∞ :=
  (c ω).elim ⊤ fun p => p.2.time + Sized.bits p.1

/-- `S_M(N; ω)` of Def. 2.1 (PDF p. 7: "cells visited across the input, work and output tapes,
excluding the coin tape"), for an input of `input` bits: the input's bits, the workspace
(`Comp.space`) and the bits of the returned value; `⊤` on a diverging run. -/
noncomputable def tapeSpace (input : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  (c ω).elim ⊤ fun p => (input : ℕ∞) + p.2.space + Sized.bits p.1

/-- `E_ω[T_M(N; ω)]` with the output tape (`tapeTime`). -/
noncomputable def expTapeTime : ℝ≥0∞ := ∫⁻ ω, (c.tapeTime ω : ℝ≥0∞) ∂coinMeasure

/-- `S_M(N) = sup_ω S_M(N; ω)` with the input and output tapes (`tapeSpace`). -/
noncomputable def worstTapeSpace (input : ℕ) : ℕ∞ := ⨆ ω, c.tapeSpace input ω

variable {c}

theorem tapeTime_eq {v : α} (h : ∀ ω, c.out ω = some v) (ω : ℕ → Bool) :
    c.tapeTime ω = c.time ω + Sized.bits v := by
  have hω := h ω
  unfold out at hω
  rcases hc : c ω with _ | ⟨w, k⟩
  · simp [hc] at hω
  · simp only [hc, Option.map_some, Option.some.injEq] at hω
    subst hω
    simp [tapeTime, time, hc]

theorem tapeSpace_eq {v : α} (h : ∀ ω, c.out ω = some v) (input : ℕ) (ω : ℕ → Bool) :
    c.tapeSpace input ω = input + c.space ω + Sized.bits v := by
  have hω := h ω
  unfold out at hω
  rcases hc : c ω with _ | ⟨w, k⟩
  · simp [hc] at hω
  · simp only [hc, Option.map_some, Option.some.injEq] at hω
    subst hω
    simp [tapeSpace, space, hc]

theorem expTapeTime_le {v : α} (h : ∀ ω, c.out ω = some v) :
    c.expTapeTime ≤ c.expTime + Sized.bits v := by
  unfold expTapeTime expTime
  simp_rw [tapeTime_eq h, ENat.toENNReal_add]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  push_cast; exact le_rfl

theorem worstTapeSpace_le {v : α} (h : ∀ ω, c.out ω = some v) (input : ℕ) :
    c.worstTapeSpace input ≤ c.worstSpace + (input + Sized.bits v : ℕ) := by
  refine iSup_le fun ω => ?_
  rw [tapeSpace_eq h]
  push_cast
  have : c.space ω ≤ c.worstSpace := le_iSup (fun ω => c.space ω) ω
  calc (input : ℕ∞) + c.space ω + Sized.bits v = c.space ω + (input + Sized.bits v) := by ring
    _ ≤ c.worstSpace + (input + Sized.bits v) := by gcongr

end Comp

/-- The sorted factorization of `N ≥ 1` (`facList N`) has at most `2 (lg N + 1)²` bits: at most
`lg N` pairs `(p, e)`, each with `p, e ≤ N`. -/
theorem bits_facList_le (N : ℕ) (hN : 1 ≤ N) : Sized.bits (facList N) ≤ 2 * (lg N + 1) ^ 2 := by
  show ((facList N).map Sized.bits).sum + 1 ≤ _
  have hpe : ∀ pe ∈ facList N, Sized.bits pe ≤ 2 * (lg N + 1) := by
    intro pe hpe
    obtain ⟨hp, he⟩ := mem_facList.1 hpe
    have hpN : pe.1 ≤ N := Nat.le_of_mem_primeFactors hp
    have hpr := (Nat.mem_primeFactors.1 hp).1
    have heN : pe.2 ≤ N := by
      rw [he]
      have h1 : pe.1 ^ N.factorization pe.1 ≤ N := Nat.ordProj_le pe.1 (by omega)
      have h2 : N.factorization pe.1 < pe.1 ^ N.factorization pe.1 :=
        Nat.lt_pow_self hpr.one_lt
      omega
    show (pe.1.size + 1) + (pe.2.size + 1) ≤ _
    have := Nat.size_le_size hpN
    have := Nat.size_le_size heN
    have : N.size ≤ lg N := le_max_right 1 N.size
    omega
  have hs : ((facList N).map Sized.bits).sum ≤ ((facList N).map Sized.bits).length •
      (2 * (lg N + 1)) :=
    List.sum_le_length_nsmul _ _ fun b hb => by
      obtain ⟨pe, hpe', rfl⟩ := List.mem_map.1 hb
      exact hpe pe hpe'
  simp only [List.length_map, smul_eq_mul, length_facList] at hs
  have hc := Primitives.card_primeFactors_le_lg N
  have : N.primeFactors.card * (2 * (lg N + 1)) ≤ lg N * (2 * (lg N + 1)) :=
    Nat.mul_le_mul_right _ hc
  nlinarith

/-- The input and output tapes of `Factor(N)` together hold `≤ 3 (lg N + 1)²` bits. -/
theorem inout_bits_le (N : ℕ) (hN : 1 ≤ N) :
    Sized.bits N + Sized.bits (facList N) ≤ 3 * (lg N + 1) ^ 2 := by
  have h1 := bits_facList_le N hN
  have h2 : Sized.bits N ≤ lg N + 1 := by
    show N.size + 1 ≤ _; have : N.size ≤ lg N := le_max_right 1 N.size; omega
  nlinarith

/-- A polylogarithmic function is `≤ L_N[1/3, c]` for every `c ≥ 0`. -/
theorem leL13_polylog (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    LeL13 (fun N => ENNReal.ofReal (K * (log (N : ℝ) + 1) ^ k)) c := by
  intro ε hε
  filter_upwards [polylog_le_L13 K k (show 0 < c + ε by linarith)] with N h
  exact ENNReal.ofReal_le_ofReal h

/-- `3 (lg N + 1)² ≤ 27 (ln N + 1)²` for `N ≥ 1`. -/
theorem lg_sq_le_log_sq (N : ℕ) (hN : 1 ≤ N) :
    ((3 * (lg N + 1) ^ 2 : ℕ) : ℝ) ≤ 27 * (log (N : ℝ) + 1) ^ 2 := by
  have h := lg_le_two_log hN
  have hl : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  push_cast
  have h0 : (0 : ℝ) ≤ (lg N : ℝ) + 1 := by positivity
  have h1 : ((lg N : ℝ) + 1) ≤ 3 * (log (N : ℝ) + 1) := by linarith
  nlinarith [pow_le_pow_left₀ h0 h1 2]



/-- `f ≤ g` eventually and `g ≤ L_N[1/3, c]` give `f ≤ L_N[1/3, c]`. -/
theorem LeL13.of_eventually_le {f g : ℕ → ℝ≥0∞} {c : ℝ} (hg : LeL13 g c)
    (h : ∀ᶠ N : ℕ in atTop, f N ≤ g N) : LeL13 f c := by
  intro ε hε
  filter_upwards [hg ε hε, h] with N h1 h2
  exact h2.trans h1

/-- The input and output tapes of `Factor(N)` hold `≤ 27 (ln N + 1)²` bits. -/
theorem inout_le (N : ℕ) (hN : 1 ≤ N) :
    ((Sized.bits N + Sized.bits (facList N) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (27 * (log (N : ℝ) + 1) ^ 2) := by
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((by exact_mod_cast inout_bits_le N hN :
    ((Sized.bits N + Sized.bits (facList N) : ℕ) : ℝ) ≤ ((3 * (lg N + 1) ^ 2 : ℕ) : ℝ)).trans
    (lg_sq_le_log_sq N hN))

/-- The expected-time and workspace bounds of Theorem 1.1 (2) with the input and output tapes of
Def. 2.1 (PDF p. 7): `E[tapeTime] ≤ L_N[1/3, 105]` and `sup tapeSpace ≤ L_N[1/3, 40]` (Steps 4
and 2, PDF pp. 46–49): the work tape's bounds (`factorC_expTime_leL13`,
`factorC_worstSpace_leL13`) plus the input and output, `≤ 3 (lg N + 1)²` bits
(`inout_bits_le`). -/
theorem tapeBounds (prim : Primitives) [StatedStepCosts prim.C] (hC : ClassicalInputs) :
    LeL13Paper (fun N => (prim.factorC N).expTapeTime) 105 ∧
    LeL13Paper (fun N => ((prim.factorC N).worstTapeSpace (Sized.bits N) : ℝ≥0∞)) 40 := by
  have hout : ∀ N, 2 ≤ N → ∀ ω, (prim.factorC N).out ω = some (facList N) :=
    (factorC_returns_meas_out_eq prim).2.2
  refine ⟨?_, ?_⟩
  · refine (leL13_iff_paper (by norm_num)).1 ?_
    refine LeL13.of_eventually_le (g := fun N => (prim.factorC N).expTime +
      ENNReal.ofReal (27 * (log (N : ℝ) + 1) ^ 2))
      (LeL13.add (by norm_num) (factorC_expTime_leL13 hC prim) (leL13_polylog 27 2 (by norm_num)))
      ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    refine (Comp.expTapeTime_le (hout N hN)).trans ?_
    gcongr
    refine le_trans ?_ (inout_le N (by omega))
    exact_mod_cast Nat.le_add_left _ _
  · refine (leL13_iff_paper (by norm_num)).1 ?_
    refine LeL13.of_eventually_le (g := fun N => ((prim.factorC N).worstSpace : ℝ≥0∞) +
      ENNReal.ofReal (27 * (log (N : ℝ) + 1) ^ 2))
      (LeL13.add (by norm_num) (factorC_worstSpace_leL13 hC prim)
        (leL13_polylog 27 2 (by norm_num))) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h := Comp.worstTapeSpace_le (hout N hN) (Sized.bits N)
    calc (((prim.factorC N).worstTapeSpace (Sized.bits N) : ℕ∞) : ℝ≥0∞)
        ≤ (((prim.factorC N).worstSpace + ((Sized.bits N + Sized.bits (facList N) : ℕ) : ℕ∞) :
            ℕ∞) : ℝ≥0∞) := by exact_mod_cast h
      _ = ((prim.factorC N).worstSpace : ℝ≥0∞) +
            ((Sized.bits N + Sized.bits (facList N) : ℕ) : ℝ≥0∞) := by
          rw [ENat.toENNReal_add, ENat.toENNReal_coe]
      _ ≤ _ := by gcongr; exact inout_le N (by omega)

end Tapes

/-- **Theorem 1.1** (PDF p. 2, `paper.txt:70-90`), in the cost model, about the named algorithm
`Factor`. Modulo `ClassicalInputs`, the §2.1 primitive costs `Primitives` and the costs `sc` of
the steps whose cost the paper states (`StatedStepCosts`, each within its stated bound), for every
`N ≥ 2`, the conjuncts are the paper's clauses:
* (1) "`M(N)` halts with probability 1 over its internal fair coin flips `ω`": the coin sequences
  on which `Factor(N)` halts within finitely many transitions (`Comp.tapeTime` finite) have
  `coinMeasure` 1. This set is `Factor(N)⁻¹'` of a set of outcomes, which `Comp.Meas` (the
  third conjunct) makes measurable, so `coinMeasure … = 1` is a probability statement.
  "Every halting execution outputs the exact complete prime factorization":
  every value `Factor(N)` returns is `sortedFactorization N`.
* (2) "`E_ω[T_M(N; ω)] ≤ L_N[1/3, 105]`": `Factor(N)` is measurable (`Comp.Meas`). The
  measurability is what makes the expectation of (2) an expectation: `Comp.expTapeTime` is
  Lean's `∫⁻` of `T_M(N; ω)` over `coinMeasure`, which is a lower integral for a function that
  is not measurable. The expectation satisfies the paper's `limsup` bound (`LeL13Paper … 105`).
* (2) "Moreover, the worst-case deterministic workspace satisfies `S_M(N) ≤ L_N[1/3, 40]`":
  `Comp.worstTapeSpace` on the input's `Sized.bits N` bits, `LeL13Paper … 40`.

Time and space are Def. 2.1's `T_M` and `S_M` with the input and output tapes (`Comp.tapeTime`,
`Comp.tapeSpace`). The `L`-bounds are proved in the form `LeL13` and converted to the paper's
`limsup` form by `leL13_iff_paper` (Steps 4 and 2 of the proof, PDF pp. 46–49).

Not formalized: "All implied constants and finite thresholds in the proof are effectively
computable" (the end of (2)). -/
theorem Theorem_1_1 (prim : Primitives) (hC : ClassicalInputs) (sc : StatedStepCosts prim.C) :
    (∀ N ≥ 2, coinMeasure {ω | (Factor prim sc N).tapeTime ω < ⊤} = 1) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim sc N).out ω = some r → r = sortedFactorization N) ∧
    (∀ N ≥ 2, (Factor prim sc N).Meas) ∧
    LeL13Paper (fun N => (Factor prim sc N).expTapeTime) 105 ∧
    LeL13Paper (fun N => ((Factor prim sc N).worstTapeSpace (Sized.bits N) : ℝ≥0∞)) 40 :=
  ⟨fun N hN => by
      have hu : {ω | (Factor prim sc N).tapeTime ω < ⊤} = Set.univ :=
        Set.eq_univ_of_forall fun ω => by
          rw [Set.mem_ofPred_eq,
            Comp.tapeTime_eq ((factorC_returns_meas_out_eq prim).2.2 N hN) ω]
          exact ENat.add_lt_top.2 ⟨halts_factorC prim N ω, ENat.natCast_lt_top _⟩
      rw [hu, measure_univ],
    fun N hN ω r hr => by
      rw [(factorC_returns_meas_out_eq prim).2.2 N hN ω] at hr
      exact (Option.some.inj hr).symm,
    fun N _ => (factorC_returns_meas_out_eq prim).2.1 N,
    tapeBounds prim hC⟩

/-! ### Stronger facts of the proof -/

/-- **`Factor(N)` halts on every coin sequence** (`Comp.Halts`), for every `N ≥ 2`. Clause (1) of
Theorem 1.1 asks for halting with probability 1; the proof gives it on every coin sequence
(Step 1, PDF p. 46; Remark 1.2(b), "zero-error termination on every coin tape `ω`"). -/
theorem factor_halts (prim : Primitives) (sc : StatedStepCosts prim.C) :
    ∀ N ≥ 2, (Factor prim sc N).Halts :=
  fun N _ => halts_factorC prim N

open Real in
/-- **`Factor(N)` halts within `C₁ N (log₂ N)³` transitions on every coin sequence**: one constant
`C₁`, depending on the primitives' constant, with `T(Factor(N); ω) ≤ C₁ N (log₂ N)³`
(`Comp.tapeTime`, `⊤` on a diverging run) for every `N ≥ 2` and every coin sequence `ω`. This is
Step 1 of the proof of Theorem 1.1 (PDF pp. 46–47, `paper.txt:3839`: "`Factor(N)` … halts
deterministically within `C₁ N (log₂ N)³` transitions for every `N ≥ 2`"): the work tape's bound
`exists_factorC_time_le` plus the output, `≤ 2 (lg N + 1)²` bits (`bits_facList_le`). -/
theorem factor_halts_within (prim : Primitives) (sc : StatedStepCosts prim.C) :
    ∃ C₁ : ℝ, ∀ N ≥ 2, ∀ ω, ((Factor prim sc N).tapeTime ω : ℝ≥0∞) ≤
      ENNReal.ofReal (C₁ * N * Real.logb 2 N ^ 3) := by
  have hout : ∀ N, 2 ≤ N → ∀ ω, (prim.factorC N).out ω = some (facList N) :=
    (factorC_returns_meas_out_eq prim).2.2
  obtain ⟨C₁, hT⟩ := exists_factorC_time_le prim
  refine ⟨max C₁ 0 + 18, fun N hN ω => ?_⟩
  rw [Comp.tapeTime_eq (hout N hN) ω, ENat.toENNReal_add]
  have hl1 : 1 ≤ logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : 0 ≤ (N : ℝ) * logb 2 N ^ 3 := by positivity
  have hlg : (lg N : ℝ) ≤ logb 2 N + 1 := by
    have := lg_le_log N (by omega); rwa [Real.log_div_log] at this
  have hb : ((Sized.bits (facList N) : ℕ) : ℝ) ≤ 18 * ((N : ℝ) * logb 2 N ^ 3) := by
    have h := bits_facList_le N (by omega)
    have h' : ((Sized.bits (facList N) : ℕ) : ℝ) ≤ 2 * ((lg N : ℝ) + 1) ^ 2 := by
      exact_mod_cast h
    have h3 : (lg N : ℝ) + 1 ≤ 3 * logb 2 N := by linarith
    have h4 : ((lg N : ℝ) + 1) ^ 2 ≤ 9 * logb 2 N ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (lg N : ℝ) + 1) h3 2]
    have h5 : logb 2 (N : ℝ) ^ 2 ≤ (N : ℝ) * logb 2 N ^ 3 := by
      have : logb 2 (N : ℝ) ^ 2 ≤ logb 2 (N : ℝ) ^ 3 :=
        pow_le_pow_right₀ hl1 (by norm_num)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < logb 2 N) 3]
    linarith
  calc ((prim.factorC N).time ω : ℝ≥0∞) + ((Sized.bits (facList N) : ℕ∞) : ℝ≥0∞)
      ≤ ENNReal.ofReal (max C₁ 0 * N * logb 2 N ^ 3) +
          ENNReal.ofReal (18 * ((N : ℝ) * logb 2 N ^ 3)) := by
        gcongr
        · exact (hT N hN ω).trans (ENNReal.ofReal_le_ofReal (by
            have := le_max_left C₁ 0
            nlinarith))
        · rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hb
    _ = ENNReal.ofReal ((max C₁ 0 + 18) * N * logb 2 N ^ 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end IntegerFactorization
