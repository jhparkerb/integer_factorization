import IntegerFactorization.Sec4.Laplace
import IntegerFactorization.ParamsComp

/-!
# Lemma 4.2(2), algorithmic part — the layer-cake LLL sampler (PDF pp. 29–30)

Item L4.2(2) (sampler). Stated for the capped sampler used by the machine (Definition 6.1,
Step 1). The output law is within `L_N(2/3, −1/2) + e^{−5(ln N)²}` of `P_Lap` in total variation.
-/

namespace IntegerFactorization

open Model Real
open scoped ENNReal

/-- Input encoding of a `PolyCtx`: `[N, g₀, g₁, h̄₀, …, h̄_{d−1}]`. -/
def PolyCtx.input (C : PolyCtx) : List ℤ :=
  (C.N : ℤ) :: C.g₀ :: C.g₁ :: (List.range C.d).map fun i => (C.hbar i : ℤ)

/-- Encoding of a coefficient vector `c̃`. -/
def PolyCtx.encVec (C : PolyCtx) (c : C.Vec) : List ℤ := List.ofFn c

open Classical in
/-- **L4.2(2)** (sampler), **frame form (round 3b, now the main statement).** The variable-length
input word `C.input` is supplied as array `0` of the start frame (so the sampler can iterate over
it, which `run`'s scalar-only input forbids); output stays array `0`. For parameter programs `pp`,
there is a capped zero-error sampler that halts on every coin sequence, runs in `(ln N)^{O(1)}`
expected time and worst-case space (as `ℝ≥0∞`), outputs `FAIL = []` with probability
`≤ e^{−5(ln N)²}`, and otherwise outputs some `c̃ ∈ L̃_N ∩ B̃` with law within
`L_N(2/3, −1/2) + e^{−5(ln N)²}` of `P_Lap` in total variation. (Replaces the round-1 `run`-based
statement and the interim `ProgLaw.lemma_4_2_2_sampler_fr`.) -/
theorem lemma_4_2_2_sampler (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ (samp : Prog) (K' : ℝ) (N₀ : ℕ), ∀ C : PolyCtx, C.P = pp.toParams C.N → N₀ ≤ C.N →
      C.Hyp →
      let fr : Frame := ⟨[], [C.input]⟩
      (∀ ω, samp.HaltsFr fr ω) ∧
      (∀ ω r, samp.runFr fr ω = some r → r.out = [] ∨ ∃ c ∈ C.LNBt, r.out = C.encVec c) ∧
      samp.expTimeFr fr ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.probFr fr {[]}).toReal ≤ exp (-5 * log C.N ^ 2) ∧
      ∀ S ⊆ C.LNBt,
        |(samp.probFr fr (C.encVec '' S)).toReal - C.P0 C.LNBt S| ≤
          L23 C.N (-1 / 2) + exp (-5 * log C.N ^ 2) := by
  sorry

end IntegerFactorization
