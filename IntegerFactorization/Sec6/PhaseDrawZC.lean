import IntegerFactorization.Sec6.PhaseStep2C

/-!
# Step 3 of the proof of Theorem 1.1 over `Comp`: the law of one capped draw `z_m` (PDF p. 47)

PDF p. 47 (proof of Theorem 1.1, Step 3): "View the `M_cap` independent capped draws
`z₁, …, z_{M_cap}` from `{1, …, N − 1}` as pre-sampled (inspected only up to the stopping index of
Step 3). All `M_cap` draws succeed without coin timeout with probability
`≥ 1 − M_cap 2^{−10(ln N)²} = 1 − o(1)`."

One draw (`drawZC`, Definition 6.1 Step 3(a), PDF p. 45: "Draw `z_m ∼ Unif({1, …, N − 1})`") is
the §2.1 capped uniform draw `u ∼ Unif({0, …, N − 2})` read as `z_m = u + 1`. Its law:
* `lintegral_drawZC`, `outProb_drawZC_bind`: it times out (`none`) with probability
  `f = fU (N − 1) T_el` and returns `some z`, `1 ≤ z ≤ N − 1`, with probability `(1 − f)/(N − 1)`
  each (`qU`);
* `drawZC_timeout_lt`: `f < 2^{−T_el}` (§2.1, PDF p. 8: "Capping at `T` attempts fails with
  probability `< 2⁻ᵀ`"), and `T_el ≥ 10 (ln N)²` (`Params.Tel_ge`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace PhaseC

variable (prim : Primitives) {P : Params}

/-- The value of `drawZC`: the capped draw `u` (on the even coins), read as `u + 1`. -/
theorem out_drawZC (ω : ℕ → Bool) :
    (drawZC prim (P := P)).out ω =
      ((prim.drawU (P.N - 1) P.Tel).out (evens ω)).map fun o => o.map (· + 1) := by
  unfold drawZC
  rw [Comp.out_bind]
  rcases (prim.drawU (P.N - 1) P.Tel).out (evens ω) with _ | _ | u
  · rfl
  · rfl
  · rw [Option.bind_some, Comp.out_bind_pure_of (DetCost.out_run _)]
    simp only [Option.map_some]
    congr 2

/-- **Integrating against one capped draw `z_m`**: timeout (`none`) with probability
`fU (N − 1) T_el`, and each `z ∈ {1, …, N − 1}` with probability `qU (N − 1) T_el`. -/
theorem lintegral_drawZC (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) (h : Option ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((drawZC prim (P := P)).out ω).elim 0 h ∂coinMeasure =
      h none * prim.fU (P.N - 1) P.Tel +
        ∑ k ∈ Finset.range (P.N - 1), h (some (k + 1)) * prim.qU (P.N - 1) P.Tel := by
  have hpt : ∀ ω, ((drawZC prim (P := P)).out ω).elim 0 h =
      ((prim.drawU (P.N - 1) P.Tel >>=ᶜ fun o => Comp.pure (o.map (· + 1))).out ω).elim 0 h := by
    intro ω
    rw [out_drawZC, Comp.out_bind]
    rcases (prim.drawU (P.N - 1) P.Tel).out (evens ω) with _ | o <;> rfl
  rw [lintegral_congr hpt, Comp.lintegral_bind_pure (prim.meas_drawU _ _),
    prim.lintegral_drawU _ _ (by omega) hT]
  rfl

/-- **Binding one capped draw `z_m`**: the continuation's law averaged over the timeout
(probability `fU (N − 1) T_el`) and `z ∈ {1, …, N − 1}` (probability `qU (N − 1) T_el` each). -/
theorem outProb_drawZC_bind {β : Type} (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) (Q : β → Prop) :
    (drawZC prim (P := P) >>=ᶜ g).outProb Q =
      (g none).outProb Q * prim.fU (P.N - 1) P.Tel +
        ∑ k ∈ Finset.range (P.N - 1), (g (some (k + 1))).outProb Q * prim.qU (P.N - 1) P.Tel := by
  rw [Comp.outProb_bind_out (ok_drawZC prim).1 hg, lintegral_drawZC prim hN hT]

/-- §2.1 (PDF p. 8): "Capping at `T` attempts fails with probability `< 2⁻ᵀ`" — one draw `z_m`
times out with probability `< 2^{−T_el}`. -/
theorem drawZC_timeout_lt (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) :
    prim.fU (P.N - 1) P.Tel < 2⁻¹ ^ P.Tel :=
  prim.fU_lt _ _ (by omega) hT

end PhaseC

end IntegerFactorization
