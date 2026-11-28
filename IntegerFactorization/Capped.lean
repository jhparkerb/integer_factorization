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

/-! ### The capped loop -/

/-- Run `prop` up to `T` times (see the module docstring). -/
noncomputable def capLoop [Sized α] : ℕ → Comp (Option (Option α)) → Comp (Option α)
  | 0, _ => pure none
  | T + 1, prop => prop >>=ᶜ fun r => match r with
    | none => pure none
    | some none => capLoop T prop
    | some (some a) => pure (some a)

theorem meas_capLoop [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    ∀ T, (capLoop T prop).Meas
  | 0 => meas_pure _
  | T + 1 => meas_bind hp fun r => by
      rcases r with _ | _ | a
      · exact meas_pure _
      · exact meas_capLoop hp T
      · exact meas_pure _

theorem halts_capLoop [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Halts) :
    ∀ T, (capLoop T prop).Halts
  | 0 => fun _ => rfl
  | T + 1 => fun ω => by
      unfold capLoop
      rw [bind_eq]
      obtain ⟨⟨r, k⟩, hr⟩ := Option.isSome_iff_exists.1 (hp (evens ω))
      rw [hr]
      rcases r with _ | _ | a
      · rfl
      · simp only [bindRest, Option.bind_some, Option.isSome_map]
        exact halts_capLoop hp T (odds ω)
      · rfl

/-- `Pr[capLoop T prop = some a] = Pr[prop accepts a] · ∑_{k<T} Pr[prop rejects]ᵏ`. -/
theorem capLoop_some [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas)
    (a : α) :
    (capLoop T prop).outProb (· = some a) =
      prop.outProb (· = some (some a)) *
        ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k := by
  classical
  induction T with
  | zero => simp [capLoop, outProb_pure]
  | succ T ih =>
    rw [capLoop, outProb_bind' hp (fun r => by
        rcases r with _ | _ | b
        · exact meas_pure _
        · exact meas_capLoop hp T
        · exact meas_pure _)]
    refine (lintegral_congr fun ω => ?_).trans
      (lintegral_two hp (v₁ := some none) (v₂ := some (some a)) (by simp)
        ((capLoop T prop).outProb (· = some a))) |>.trans ?_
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
theorem capLoop_none [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    (capLoop T prop).outProb (· = none) =
      prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k +
        prop.outProb (· = some none) ^ T := by
  classical
  induction T with
  | zero => simp [capLoop, outProb_pure]
  | succ T ih =>
    rw [capLoop, outProb_bind' hp (fun r => by
        rcases r with _ | _ | b
        · exact meas_pure _
        · exact meas_capLoop hp T
        · exact meas_pure _)]
    refine (lintegral_congr fun ω => ?_).trans
      (lintegral_two hp (v₁ := some none) (v₂ := none) (by simp)
        ((capLoop T prop).outProb (· = none))) |>.trans ?_
    · rcases prop.out ω with _ | _ | _ | b
      · rfl
      · simp only [Option.elim_some]; rw [outProb_pure]; simp
      · simp
      · simp only [Option.elim_some]; rw [outProb_pure]; simp
    rw [ih, Finset.sum_range_succ', pow_zero, geom_shift, pow_succ']
    ring

/-- The timeout bound: `Pr[capLoop T prop = none] ≤ T · Pr[prop times out] + Pr[prop rejects]^T`
(each `rᵏ ≤ 1`). -/
theorem capLoop_none_le [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    (capLoop T prop).outProb (· = none) ≤
      T * prop.outProb (· = none) + prop.outProb (· = some none) ^ T := by
  rw [capLoop_none T hp]
  refine add_le_add ?_ le_rfl
  have hr : prop.outProb (· = some none) ≤ 1 := prob_le_one
  calc prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k
      ≤ prop.outProb (· = none) * ∑ _k ∈ Finset.range T, (1 : ℝ≥0∞) := by
        gcongr with k _; exact pow_le_one₀ (zero_le) hr
    _ = T * prop.outProb (· = none) := by simp [mul_comm]

end Comp

end IntegerFactorization
