import IntegerFactorization.Sec6.CostFrameC
import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.Sec6.CharCostL
import IntegerFactorization.Sec6.PhaseStep1C

/-!
# The draws of Definition 6.1 Steps 1–2: almost-sure outputs and costs (PDF pp. 45, 47–48)

The draws of Steps 1–2 (PDF p. 45: "Draw `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3 …), draw a monic
irreducible `h₀ ∈ 𝔽₃[X]` of odd degree `d` (Section 2.1 …), and draw `c̃⁽¹⁾, c̃⁽²⁾` independently
from `P_alg` via Lemma 4.2(2)") as time judgments `Comp.TB` (Sec6/CostFrameC.lean): their stated
expected costs (PDF p. 48, "Step 1 uses `(ln N)^{O(1)}` bit operations") and the facts of their
laws, almost surely: `(g₀, g₁) ∈ G_box` (Lemma 4.3), `h₀ ∈ IrredF3 d` (§2.1), `c̃ ∈ L̃_N ∩ B̃`
(Lemma 4.2(2)).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-- A computation with countably many outputs whose outputs off `Q` each have probability `0`
satisfies `Q` almost surely. -/
theorem aeOut_of_countable [Countable α] {c : Comp α} {Q : α → Prop}
    (h : ∀ v, ¬ Q v → c.outProb (· = v) = 0) : c.AEOut Q := by
  show coinMeasure {ω | ∃ v, c.out ω = some v ∧ ¬ Q v} = 0
  refine measure_mono_null (t := ⋃ v : α, {ω | ¬ Q v ∧ c.out ω = some v}) ?_
    (measure_iUnion_null fun v => ?_)
  · rintro ω ⟨v, hv, hq⟩
    exact Set.mem_iUnion.2 ⟨v, hq, hv⟩
  · by_cases hv : Q v
    · simp [hv]
    · have h0 := h v hv
      refine measure_mono_null (fun ω hω => ?_) h0
      exact ⟨v, hω.2, rfl⟩

/-- A deterministic bound is a time bound. -/
theorem DetB.tb [Sized α] {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) (hm : c.Meas) :
    c.TB (t : ℝ≥0∞) (· = v) :=
  ⟨hm, (expTime_le_of_time_le h.time).trans (by simp),
    aeOut_of_allOut fun ω x hx => by rw [h.out] at hx; exact (Option.some.inj hx).symm⟩

/-- A deterministic bound is a space bound. -/
theorem DetB.sb {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) : c.SB (s : ℕ∞) (· = v) :=
  fun ω => by
    obtain ⟨q, hq, -, hqs⟩ := h.eq_some ω
    exact ⟨v, q, hq, rfl, hqs⟩

end Comp

end IntegerFactorization
