module

public import IntegerFactorization.Sec6.PhaseStep2C

@[expose] public section

/-!
# Step 3 of the proof of Theorem 1.1 over `Comp`: the law of one capped draw `z_m` (PDF p. 47)

PDF p. 47 (proof of Theorem 1.1, Step 3): "View the `M_cap` independent capped draws
`z₁, …, z_{M_cap}` from `{1, …, N − 1}` as pre-sampled (inspected only up to the stopping index of
Step 3). All `M_cap` draws succeed without coin timeout with probability
`≥ 1 − M_cap 2^{−10(ln N)²} = 1 − o(1)`."

One draw (`drawZC`, Definition 6.1 Step 3(a), PDF p. 45: "Draw `z_m ∼ Unif({1, …, N − 1})`") is
the §2.1 capped uniform draw `u ∼ Unif({0, …, N − 2})` read as `z_m = u + 1`. Its law:
* `lintegral_drawZC`: it times out (`none`) with probability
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

/-- The value of `drawZTail K`: the capped draw `u` (on the even coins), read as `u + 1`. -/
theorem out_drawZTail (K : ℕ) (ω : ℕ → Bool) :
    (drawZTail prim (P := P) K).out ω =
      ((prim.drawU K P.Tel).out (evens ω)).map fun o => o.map (· + 1) := by
  unfold drawZTail
  rw [Comp.out_bind]
  rcases (prim.drawU K P.Tel).out (evens ω) with _ | _ | u
  · rfl
  · rfl
  · rw [Option.bind_some, Comp.out_bind_pure_of (DetCost.out_run _)]
    simp only [Option.map_some]
    congr 2

/-- The value of `drawZC`: the subtraction `N − 1` is deterministic, then the capped draw `u` (on
the even coins of the odd coins), read as `u + 1`. -/
theorem out_drawZC (ω : ℕ → Bool) :
    (drawZC prim (P := P)).out ω =
      ((prim.drawU (P.N - 1) P.Tel).out (evens (odds ω))).map fun o => o.map (· + 1) := by
  unfold drawZC
  rw [Comp.out_bind, prim.out_subC, Option.bind_some]
  have : (((P.N : ℕ) : ℤ) - 1).toNat = P.N - 1 := by omega
  rw [this, out_drawZTail]

/-- Reading the odd coins of a fair coin sequence preserves the integral. -/
theorem lintegral_odds {Φ : (ℕ → Bool) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (odds ω) ∂coinMeasure = ∫⁻ ω, Φ ω ∂coinMeasure := by
  have hF2 : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) => Φ p.2 := hΦ.comp measurable_snd
  change ∫⁻ ω, (fun p : (ℕ → Bool) × (ℕ → Bool) => Φ p.2) (coinSplit ω) ∂coinMeasure = _
  rw [measurePreserving_coinSplit.lintegral_comp hF2, lintegral_prod _ hF2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- **A drawn `z_m` lies in `{1, …, N − 1}`**, on every coin sequence (Definition 6.1 Step 3(a),
PDF p. 45: "Draw `z_m ∼ Unif({1, …, N − 1})`"; the support clause of `Primitives.uniformCapped`). -/
theorem drawZC_mem (ω : ℕ → Bool) (z : ℕ) (hz : (drawZC prim (P := P)).out ω = some (some z)) :
    1 ≤ z ∧ z < P.N := by
  rw [out_drawZC] at hz
  rcases ho : (prim.drawU (P.N - 1) P.Tel).out (evens (odds ω)) with _ | _ | u
  · rw [ho] at hz; cases hz
  · rw [ho] at hz; cases hz
  · rw [ho] at hz
    simp only [Option.map_some, Option.some.injEq] at hz
    subst hz
    have := prim.drawU_lt _ _ _ u ho
    omega

/-- **Integrating against one capped draw `z_m`**: timeout (`none`) with probability
`fU (N − 1) T_el`, and each `z ∈ {1, …, N − 1}` with probability `qU (N − 1) T_el`. -/
theorem lintegral_drawZC (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) (h : Option ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((drawZC prim (P := P)).out ω).elim 0 h ∂coinMeasure =
      h none * prim.fU (P.N - 1) P.Tel +
        ∑ k ∈ Finset.range (P.N - 1), h (some (k + 1)) * prim.qU (P.N - 1) P.Tel := by
  have hpt : ∀ ω, ((drawZC prim (P := P)).out ω).elim 0 h =
      (fun q => ((prim.drawU (P.N - 1) P.Tel >>=ᶜ fun o => Comp.pure (o.map (· + 1))).out q).elim
        0 h) (odds ω) := by
    intro ω
    show _ = ((prim.drawU (P.N - 1) P.Tel >>=ᶜ fun o => Comp.pure (o.map (· + 1))).out
      (odds ω)).elim 0 h
    rw [out_drawZC, Comp.out_bind]
    rcases (prim.drawU (P.N - 1) P.Tel).out (evens (odds ω)) with _ | o <;> rfl
  have hmeas : Measurable fun q => ((prim.drawU (P.N - 1) P.Tel >>=ᶜ
      fun o => Comp.pure (o.map (· + 1))).out q).elim 0 h :=
    ((Comp.meas_bind (prim.meas_drawU _ _) fun _ => Comp.meas_pure _).measurable_comp
      (fun o : Option (Option ℕ × Cost) => (o.map Prod.fst).elim 0 h))
  rw [lintegral_congr hpt, lintegral_odds hmeas, Comp.lintegral_bind_pure (prim.meas_drawU _ _),
    prim.lintegral_drawU _ _ (by omega) hT]
  rfl

/-- §2.1 (PDF p. 8): "Capping at `T` attempts fails with probability `< 2⁻ᵀ`" — one draw `z_m`
times out with probability `< 2^{−T_el}`. -/
theorem drawZC_timeout_lt (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) :
    prim.fU (P.N - 1) P.Tel < 2⁻¹ ^ P.Tel :=
  prim.fU_lt _ _ (by omega) hT

end PhaseC

end IntegerFactorization
