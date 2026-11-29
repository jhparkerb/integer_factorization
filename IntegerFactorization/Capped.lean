import IntegerFactorization.CostModel

/-!
# Capped rejection loops over `Comp` (PDF pp. 8, 45)

The paper caps every rejection sampler: "Capping at `T` attempts fails with probability `< 2⁻ᵀ`
while keeping the conditional output law given acceptance equal to `Unif({0, …, K−1})`" (§2.1,
PDF p. 8), and in Definition 6.1 every draw is capped, "restarting the phase on any timeout"
(PDF p. 45).

`Comp.capLoop T prop` runs the proposal `prop` up to `T` times. A proposal returns
* `none`: an inner timeout (an elementary capped draw inside it timed out) — the loop returns
  `none` (timeout);
* `some none`: the proposal is rejected — try again;
* `some (some a)`: accepted — return `some a`.
After `T` rejections the loop returns `none` (timeout).

* `capLoop_some`: `Pr[out = some a] = p_a · ∑_{k<T} rᵏ` with `p_a = Pr[prop accepts a]` and
  `r = Pr[prop rejects]`. So if `p_a` is the same for every `a` of a set, the loop's law given
  success is uniform on it (the paper's "conditional output law given acceptance").
* `capLoop_none`: `Pr[out = none] = t · ∑_{k<T} rᵏ + r^T` with `t = Pr[prop times out]`; hence
  `≤ T t + r^T` (`capLoop_none_le`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-! ### Probability toolkit -/

theorem outProb_pure (a : α) (Q : α → Prop) [Decidable (Q a)] :
    (pure a).outProb Q = if Q a then 1 else 0 := by
  unfold outProb
  by_cases h : Q a
  · simp [out, pure, h]
  · simp [out, pure, h]

theorem measurableSet_out_eq {c : Comp α} (hc : c.Meas) (v : α) :
    MeasurableSet {ω | c.out ω = some v} := by
  have := hc.measurableSet_out (· = v)
  simpa using this

/-- An integrand that depends on the run only through its output. -/
theorem lintegral_elim_fst (c : Comp α) (g : α → ℝ≥0∞) :
    ∫⁻ ω, (c ω).elim 0 (fun p : α × Cost => g p.1) ∂coinMeasure =
      ∫⁻ ω, (c.out ω).elim 0 g ∂coinMeasure := by
  refine lintegral_congr fun ω => ?_
  simp only [out]
  rcases c ω with _ | ⟨x, k⟩ <;> rfl

/-- `outProb_bind` with the integrand read off the first part's output. -/
theorem outProb_bind' {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q = ∫⁻ ω, (c.out ω).elim 0 (fun x => (f x).outProb Q) ∂coinMeasure := by
  rw [outProb_bind hc hf Q]
  exact lintegral_elim_fst c (fun x => (f x).outProb Q)

open Classical in
/-- The integral of `x · 1[out = v₁] + 1[out = v₂]` (`v₁ ≠ v₂`). -/
theorem lintegral_two {c : Comp α} (hc : c.Meas) {v₁ v₂ : α} (hne : v₁ ≠ v₂) (x : ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 (fun v => if v = v₁ then x else if v = v₂ then 1 else 0)
      ∂coinMeasure = x * c.outProb (· = v₁) + c.outProb (· = v₂) := by
  classical
  have hfun : (fun ω => (c.out ω).elim 0
      (fun v => if v = v₁ then x else if v = v₂ then 1 else 0)) =
      fun ω => {ω | c.out ω = some v₁}.indicator (fun _ => x) ω +
        {ω | c.out ω = some v₂}.indicator (fun _ => 1) ω := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rcases h : c.out ω with _ | v
    · simp
    · simp only [Option.elim_some, Option.some.injEq]
      by_cases h1 : v = v₁
      · subst h1; simp [hne]
      · by_cases h2 : v = v₂
        · subst h2; simp [h1]
        · simp [h1, h2]
  rw [hfun, lintegral_add_left ((measurable_const.indicator (measurableSet_out_eq hc v₁))),
    lintegral_indicator (measurableSet_out_eq hc v₁),
    lintegral_indicator (measurableSet_out_eq hc v₂), setLIntegral_const, setLIntegral_const,
    one_mul]
  simp [outProb]

/-- `∑_{k<T} r^{k+1} = r ∑_{k<T} rᵏ`. -/
theorem geom_shift (r : ℝ≥0∞) (T : ℕ) :
    ∑ k ∈ Finset.range T, r ^ (k + 1) = r * ∑ k ∈ Finset.range T, r ^ k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => pow_succ' r k

/-- Binding a first part whose output always satisfies `R`, into a continuation whose
probability of `Q` is the same `x` for every such output. -/
theorem outProb_bind_const {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) (Q : β → Prop) (R : α → Prop)
    (hdet : ∀ ω, ∃ v, c.out ω = some v ∧ R v) {x : ℝ≥0∞}
    (hx : ∀ v, R v → (f v).outProb Q = x) : (c >>=ᶜ f).outProb Q = x := by
  rw [outProb_bind' hc hf Q]
  have : ∀ ω, (c.out ω).elim 0 (fun v => (f v).outProb Q) = x := by
    intro ω
    obtain ⟨v, hv, hR⟩ := hdet ω
    rw [hv]; exact hx v hR
  simp [this]

/-- An integral over a run, through its output, is a finite sum over a finite set `s` of values
that the output lies in almost surely. -/
theorem lintegral_out_eq_sum [DecidableEq α] {c : Comp α} (hc : c.Meas) (s : Finset α)
    (hs : coinMeasure {ω | ∀ v ∈ s, c.out ω ≠ some v} = 0) (h : α → ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 h ∂coinMeasure = ∑ v ∈ s, h v * c.outProb (· = v) := by
  have hae : (fun ω => (c.out ω).elim 0 h) =ᵐ[coinMeasure]
      fun ω => ∑ v ∈ s, {ω | c.out ω = some v}.indicator (fun _ => h v) ω := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hs
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro v hv hcv
    apply hω
    rw [hcv, Option.elim_some, Finset.sum_eq_single v]
    · simp [Set.indicator, hcv]
    · intro b _ hb; simp [Set.indicator, hcv, Ne.symm hb]
    · intro h'; exact absurd hv h'
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ fun v _ =>
    (measurable_const.indicator (measurableSet_out_eq hc v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lintegral_indicator (measurableSet_out_eq hc v), setLIntegral_const]
  simp [outProb]

/-- If the output's probabilities on a finite set `s` sum to `1`, the output lies in `s`
almost surely. -/
theorem ae_mem_of_sum [DecidableEq α] {c : Comp α} (hc : c.Meas) (s : Finset α)
    (h1 : ∑ v ∈ s, c.outProb (· = v) = 1) :
    coinMeasure {ω | ∀ v ∈ s, c.out ω ≠ some v} = 0 := by
  have hU : {ω | ∀ v ∈ s, c.out ω ≠ some v} = (⋃ v ∈ s, {ω | c.out ω = some v})ᶜ := by
    ext ω; simp
  have hA : coinMeasure (⋃ v ∈ s, {ω | c.out ω = some v}) = 1 := by
    rw [measure_biUnion_finset (fun a _ b _ hab => ?_) (fun v _ => measurableSet_out_eq hc v)]
    · simpa [outProb] using h1
    · rw [Function.onFun, Set.disjoint_left]
      intro ω ha hb
      simp only [Set.mem_ofPred_eq] at ha hb
      rw [ha] at hb; exact hab (Option.some.inj hb)
  rw [hU, measure_compl (Finset.measurableSet_biUnion s fun v _ =>
    measurableSet_out_eq hc v) (measure_ne_top _ _), hA, measure_univ, tsub_self]

theorem outProb_eq_failProb (c : Comp (Option α)) : c.outProb (· = none) = failProb c := by
  simp [outProb, failProb]

theorem outProb_eq_sampleProb (c : Comp (Option α)) (a : α) :
    c.outProb (· = some a) = sampleProb c a := by
  simp [outProb, sampleProb]

/-! ### The capped loop -/

theorem halts_bind {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Halts)
    (hf : ∀ x, (f x).Halts) : (c >>=ᶜ f).Halts := by
  intro ω
  rw [bind_eq]
  obtain ⟨⟨x, k⟩, hx⟩ := Option.isSome_iff_exists.1 (hc (evens ω))
  rw [hx]
  simp only [bindRest, Option.bind_some, Option.isSome_map]
  exact hf x (odds ω)

theorem halts_of_out {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v) : c.Halts := by
  intro ω
  have := h ω
  simp only [out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

/-- A deterministic first part: the bind's law is the continuation's at its value. -/
theorem outProb_det_bind {β : Type} [Sized α] {c : Comp α} (hc : c.Meas) {v : α}
    (hv : ∀ ω, c.out ω = some v) {f : α → Comp β} (hf : ∀ x, (f x).Meas) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q = (f v).outProb Q :=
  outProb_bind_const hc hf Q (· = v) (fun ω => ⟨v, hv ω, rfl⟩) (fun _ h => h ▸ rfl)

/-- Run `prop` up to `T` times (see the module docstring). The attempt counter is charged
(owner rule: nothing the paper counts is free; "Capping at `T` attempts", PDF pp. 8, 45): each
attempt first tests the counter for zero (`eqC`, a §2.1 subtraction and a zero read) and, on a
rejection, decrements it (`subC`). Reading the proposal's returned tag is free. -/
noncomputable def capLoop [Sized α] (prim : Primitives) :
    ℕ → Comp (Option (Option α)) → Comp (Option α)
  | 0, _ => prim.eqC 0 0 >>=ᶜ fun _ => pure none
  | T + 1, prop => prim.eqC ((T + 1 : ℕ) : ℤ) 0 >>=ᶜ fun z => if z then pure none else
      prop >>=ᶜ fun r => match r with
      | none => pure none
      | some none => prim.subC ((T + 1 : ℕ) : ℤ) 1 >>=ᶜ fun _ => capLoop prim T prop
      | some (some a) => pure (some a)

theorem meas_capLoop [Sized α] (prim : Primitives) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) : ∀ T, (capLoop prim T prop).Meas
  | 0 => meas_bind (prim.meas_eqC _ _) fun _ => meas_pure _
  | T + 1 => meas_bind (prim.meas_eqC _ _) fun z => by
      split
      · exact meas_pure _
      · exact meas_bind hp fun r => by
          rcases r with _ | _ | a
          · exact meas_pure _
          · exact meas_bind (prim.meas_subC _ _) fun _ => meas_capLoop prim hp T
          · exact meas_pure _

theorem halts_capLoop [Sized α] (prim : Primitives) {prop : Comp (Option (Option α))}
    (hp : prop.Halts) : ∀ T, (capLoop prim T prop).Halts
  | 0 => halts_bind (halts_of_out (prim.out_eqC _ _)) fun _ _ => rfl
  | T + 1 => halts_bind (halts_of_out (prim.out_eqC _ _)) fun z => by
      split
      · exact fun _ => rfl
      · exact halts_bind hp fun r => by
          rcases r with _ | _ | a
          · exact fun _ => rfl
          · exact halts_bind (halts_of_out (prim.out_subC _ _)) fun _ => halts_capLoop prim hp T
          · exact fun _ => rfl

/-- One attempt of the loop with counter `T + 1`: the counter test reads `false`, so the attempt
runs the proposal; a rejection decrements the counter and continues with `capLoop T`. -/
theorem outProb_capLoop_succ [Sized α] (prim : Primitives) (T : ℕ)
    {prop : Comp (Option (Option α))} (hp : prop.Meas) (Q : Option α → Prop) :
    (capLoop prim (T + 1) prop).outProb Q =
      ∫⁻ ω, (prop.out ω).elim 0 (fun r => (match r with
        | none => pure none
        | some none => capLoop prim T prop
        | some (some a) => pure (some a) : Comp (Option α)).outProb Q) ∂coinMeasure := by
  rw [capLoop, outProb_det_bind (prim.meas_eqC _ _) (prim.out_eqC _ _) (fun z => by
      split
      · exact meas_pure _
      · exact meas_bind hp fun r => by
          rcases r with _ | _ | a
          · exact meas_pure _
          · exact meas_bind (prim.meas_subC _ _) fun _ => meas_capLoop prim hp T
          · exact meas_pure _)]
  have h0 : decide (((T + 1 : ℕ) : ℤ) = 0) = false := by simp; omega
  rw [h0]
  simp only [Bool.false_eq_true, ite_false]
  rw [outProb_bind' hp (fun r => by
      rcases r with _ | _ | b
      · exact meas_pure _
      · exact meas_bind (prim.meas_subC _ _) fun _ => meas_capLoop prim hp T
      · exact meas_pure _)]
  refine lintegral_congr fun ω => ?_
  rcases prop.out ω with _ | _ | _ | b
  · rfl
  · rfl
  · simp only [Option.elim_some]
    exact outProb_det_bind (prim.meas_subC _ _) (prim.out_subC _ _)
      (fun _ => meas_capLoop prim hp T) Q
  · rfl

theorem outProb_capLoop_zero [Sized α] (prim : Primitives) (prop : Comp (Option (Option α)))
    (Q : Option α → Prop) [Decidable (Q none)] :
    (capLoop prim 0 prop).outProb Q = if Q none then 1 else 0 := by
  rw [capLoop, outProb_det_bind (prim.meas_eqC _ _) (prim.out_eqC _ _) (fun _ => meas_pure _),
    outProb_pure]

/-- `Pr[capLoop T prop = some a] = Pr[prop accepts a] · ∑_{k<T} Pr[prop rejects]ᵏ`. -/
theorem capLoop_some [Sized α] (prim : Primitives) (T : ℕ) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) (a : α) :
    (capLoop prim T prop).outProb (· = some a) =
      prop.outProb (· = some (some a)) *
        ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k := by
  classical
  induction T with
  | zero => simp [outProb_capLoop_zero]
  | succ T ih =>
    rw [outProb_capLoop_succ prim T hp]
    refine (lintegral_congr fun ω => ?_).trans
      (lintegral_two hp (v₁ := some none) (v₂ := some (some a)) (by simp)
        ((capLoop prim T prop).outProb (· = some a))) |>.trans ?_
    · rcases prop.out ω with _ | _ | _ | b
      · rfl
      · simp only [Option.elim_some]; rw [outProb_pure]; simp
      · simp
      · simp only [Option.elim_some]
        rw [outProb_pure]
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
    rw [ih, Finset.sum_range_succ', pow_zero, geom_shift]
    ring

/-- `Pr[capLoop T prop = none] = Pr[prop times out] · ∑_{k<T} rᵏ + r^T`. -/
theorem capLoop_none [Sized α] (prim : Primitives) (T : ℕ) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) :
    (capLoop prim T prop).outProb (· = none) =
      prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k +
        prop.outProb (· = some none) ^ T := by
  classical
  induction T with
  | zero => simp [outProb_capLoop_zero]
  | succ T ih =>
    rw [outProb_capLoop_succ prim T hp]
    refine (lintegral_congr fun ω => ?_).trans
      (lintegral_two hp (v₁ := some none) (v₂ := none) (by simp)
        ((capLoop prim T prop).outProb (· = none))) |>.trans ?_
    · rcases prop.out ω with _ | _ | _ | b
      · rfl
      · simp only [Option.elim_some]; rw [outProb_pure]; simp
      · simp
      · simp only [Option.elim_some]; rw [outProb_pure]; simp
    rw [ih, Finset.sum_range_succ', pow_zero, geom_shift, pow_succ']
    ring

/-- The timeout bound: `Pr[capLoop T prop = none] ≤ T · Pr[prop times out] + Pr[prop rejects]^T`
(each `rᵏ ≤ 1`). -/
theorem capLoop_none_le [Sized α] (prim : Primitives) (T : ℕ)
    {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    (capLoop prim T prop).outProb (· = none) ≤
      T * prop.outProb (· = none) + prop.outProb (· = some none) ^ T := by
  rw [capLoop_none prim T hp]
  refine add_le_add ?_ le_rfl
  have hr : prop.outProb (· = some none) ≤ 1 := prob_le_one
  calc prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k
      ≤ prop.outProb (· = none) * ∑ _k ∈ Finset.range T, (1 : ℝ≥0∞) := by
        gcongr with k _; exact pow_le_one₀ (zero_le) hr
    _ = T * prop.outProb (· = none) := by simp [mul_comm]

end Comp


open _root_.IntegerFactorization.Comp

/-- The capped uniform sampler of §2.1 (PDF p. 8): its output is `none` (timeout) or `some k`,
`k < K`, almost surely, with `Pr[none] = f` and `Pr[some k] = (1 − f)/K`. -/
theorem Primitives.uniform_sum (prim : Primitives) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ∑ v ∈ insert none ((Finset.range K).image some),
      (prim.uniform K T hK hT).1.outProb (· = v) = 1 := by
  obtain ⟨⟨hm, -, -⟩, hf, hs⟩ := (prim.uniform K T hK hT).2
  set U := (prim.uniform K T hK hT).1
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
    outProb_eq_failProb]
  have : ∀ k ∈ Finset.range K, U.outProb (· = some k) = (1 - failProb U) / K := by
    intro k hk
    rw [outProb_eq_sampleProb]; exact hs k (Finset.mem_range.1 hk)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hf1 : failProb U ≤ 1 := prob_le_one
  rw [ENNReal.mul_div_cancel hK0 (ENNReal.natCast_ne_top K), add_tsub_cancel_of_le hf1]

/-- Integrating against the capped uniform sampler's output. -/
theorem Primitives.lintegral_uniform (prim : Primitives) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (h : Option ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((prim.uniform K T hK hT).1.out ω).elim 0 h ∂coinMeasure =
      h none * failProb (prim.uniform K T hK hT).1 +
        ∑ k ∈ Finset.range K, h (some k) * ((1 - failProb (prim.uniform K T hK hT).1) / K) := by
  obtain ⟨⟨hm, -, -⟩, hf, hs⟩ := (prim.uniform K T hK hT).2
  rw [lintegral_out_eq_sum hm _ (ae_mem_of_sum hm _ (prim.uniform_sum K T hK hT)),
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
    outProb_eq_failProb]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [outProb_eq_sampleProb, hs k (Finset.mem_range.1 hk)]

/-! ### Counted loops (owner rule, 2026-11-28: nothing the paper counts is free)

A loop of `n` passes keeps a counter. As in `capLoop`, each pass with `k ≥ 1` passes left tests
the counter for zero (`eqC k 0`, a §2.1 subtraction and a zero read) and decrements it
(`subC k 1`); the exit tests the counter `0` for zero. The tests read only stored values, so
the loop's output and law are those of the uncharged loop (`out_loopStep`, `outProb_loopStep`). -/

namespace Primitives

open scoped _root_.IntegerFactorization.Comp

variable (prim : Primitives) {α : Type}

/-- One pass of a counted loop with `k` passes left: test the counter, decrement it, run `c`. -/
noncomputable def loopStep (k : ℕ) (c : Comp α) : Comp α :=
  prim.eqC (k : ℤ) 0 >>=ᶜ fun _ => prim.subC (k : ℤ) 1 >>=ᶜ fun _ => c

/-- The exit of a counted loop: the counter's zero test, then `c`. -/
noncomputable def loopStop (c : Comp α) : Comp α := prim.eqC ((0 : ℕ) : ℤ) 0 >>=ᶜ fun _ => c

theorem out_loopStep (k : ℕ) (c : Comp α) (ω : ℕ → Bool) :
    (prim.loopStep k c).out ω = c.out (odds (odds ω)) := by
  simp [loopStep, Comp.out_bind, prim.out_eqC, prim.out_subC]

theorem out_loopStop (c : Comp α) (ω : ℕ → Bool) : (prim.loopStop c).out ω = c.out (odds ω) := by
  simp [loopStop, Comp.out_bind, prim.out_eqC]

theorem meas_loopStep (k : ℕ) {c : Comp α} (hc : c.Meas) : (prim.loopStep k c).Meas :=
  Comp.meas_bind (prim.meas_eqC _ _) fun _ => Comp.meas_bind (prim.meas_subC _ _) fun _ => hc

theorem meas_loopStop {c : Comp α} (hc : c.Meas) : (prim.loopStop c).Meas :=
  Comp.meas_bind (prim.meas_eqC _ _) fun _ => hc

theorem halts_loopStep (k : ℕ) {c : Comp α} (hc : c.Halts) : (prim.loopStep k c).Halts :=
  Comp.halts_bind (Comp.halts_of_out (prim.out_eqC _ _)) fun _ =>
    Comp.halts_bind (Comp.halts_of_out (prim.out_subC _ _)) fun _ => hc

theorem halts_loopStop {c : Comp α} (hc : c.Halts) : (prim.loopStop c).Halts :=
  Comp.halts_bind (Comp.halts_of_out (prim.out_eqC _ _)) fun _ => hc

theorem outProb_loopStep (k : ℕ) {c : Comp α} (hc : c.Meas) (Q : α → Prop) :
    (prim.loopStep k c).outProb Q = c.outProb Q := by
  rw [loopStep, Comp.outProb_det_bind (prim.meas_eqC _ _) (prim.out_eqC _ _)
      (fun _ => Comp.meas_bind (prim.meas_subC _ _) fun _ => hc),
    Comp.outProb_det_bind (prim.meas_subC _ _) (prim.out_subC _ _) (fun _ => hc)]

theorem outProb_loopStop {c : Comp α} (hc : c.Meas) (Q : α → Prop) :
    (prim.loopStop c).outProb Q = c.outProb Q := by
  rw [loopStop, Comp.outProb_det_bind (prim.meas_eqC _ _) (prim.out_eqC _ _) (fun _ => hc)]

end Primitives

end IntegerFactorization
