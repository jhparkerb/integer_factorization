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
theorem outProb_bind_out {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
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
  rw [outProb_bind_out hc hf Q]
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

/-- A computation with one value on every coin sequence has that value's law. -/
theorem outProb_of_out {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v)
    (Q : α → Prop) [Decidable (Q v)] : c.outProb Q = if Q v then 1 else 0 := by
  unfold outProb
  by_cases hq : Q v
  · simp [h, hq]
  · simp [h, hq]

open Classical in
/-- Binding into `pure ∘ φ` transports the event. -/
theorem outProb_bind_pure {β : Type} [Sized α] {c : Comp α} (hc : c.Meas) (φ : α → β)
    (Q : β → Prop) : (c >>=ᶜ fun a => pure (φ a)).outProb Q = c.outProb (fun a => Q (φ a)) := by
  rw [outProb_bind_out hc (fun _ => meas_pure _)]
  have : (fun ω => (c.out ω).elim 0 fun x => (pure (φ x)).outProb Q) =
      {ω | ∃ v, c.out ω = some v ∧ Q (φ v)}.indicator 1 := by
    funext ω
    simp only [outProb_pure]
    rcases h : c.out ω with _ | v
    · simp [Set.indicator, h]
    · by_cases hq : Q (φ v) <;> simp [Set.indicator, h, hq]
  rw [this, lintegral_indicator_one (hc.measurableSet_out _)]
  rfl

/-! ### The overwrite loop

The paper's machine keeps a loop's state in one workspace and overwrites it at every pass:
"by overwriting `u`" (§2.1, PDF p. 8); "each iteration of the outer-phase loop overwrites its
phase workspace" (Definition 6.1, PDF p. 45); Lagrange–Gauss runs in "space `O(ln B₀)`" while
taking up to `2 + log₃(B₀²)` steps of "`O(ln B₀)` space" each (proof of Proposition 2.3(1),
PDF p. 50). A loop written as recursion inside `bind` holds every pass's value until the end
(`bind` charges the value it holds for the whole continuation), so its space is the sum over
the passes. `Comp.iterate step xs s` runs one pass `step x` for each `x ∈ xs` in order, the
state of each pass replacing the previous one:
* coins: pass `i` reads the coins `evens (odds^[i] ω)` (the split of `bind`);
* time: the sum of the passes' times (`time_iterate_cons`, `time_iterate_le`);
* space: the maximum over the passes of the pass's space plus the size of the state it reads
  (`space_iterate_cons`, `space_iterate_le`): the input state is held while the pass runs, and
  the pass's result overwrites it.
The pass index `x` is not charged (the paper charges no loop counter). Values, laws and expected
times are those of the same passes sequenced by `bind` (`out_iterate_cons`,
`outProb_iterate_cons`, `expTime_iterate_cons`): only the space differs. -/

/-- The cost rule of one overwrite pass from state `s`: times add; space is
`max (bits s + pass's space) (rest's space)`. -/
noncomputable def overCost {σ : Type} [Sized σ] (s : σ) : σ → Cost → Cost → Cost :=
  fun _ p q => ⟨p.time + q.time, max (Sized.bits s + p.space) q.space⟩

/-- **The overwrite loop**: run `step x` for `x ∈ xs` in order, starting from state `s`, each pass's
state replacing the previous one (see the section docstring). -/
noncomputable def iterate {γ σ : Type} [Sized σ] (step : γ → σ → Comp σ) : List γ → σ → Comp σ
  | [], s => pure s
  | x :: xs, s => seqWith (overCost s) (step x s) (iterate step xs)

section Iterate

variable {γ σ : Type} [Sized σ] (step : γ → σ → Comp σ)

theorem iterate_nil (s : σ) : iterate step [] s = pure s := rfl

theorem iterate_cons (x : γ) (xs : List γ) (s : σ) :
    iterate step (x :: xs) s = seqWith (overCost s) (step x s) (iterate step xs) := rfl

theorem out_iterate_cons (x : γ) (xs : List γ) (s : σ) (ω : ℕ → Bool) :
    (iterate step (x :: xs) s).out ω =
      ((step x s).out (evens ω)).bind fun s' => (iterate step xs s').out (odds ω) :=
  out_seqWith _ _ _ ω

/-- The loop's value is that of the same passes sequenced by `bind`. -/
theorem out_iterate_eq_bind (x : γ) (xs : List γ) (s : σ) (ω : ℕ → Bool) :
    (iterate step (x :: xs) s).out ω = (step x s >>=ᶜ iterate step xs).out ω := by
  rw [out_iterate_cons, out_bind]

/-- The loop's time is that of the same passes sequenced by `bind`. -/
theorem time_iterate_eq_bind (x : γ) (xs : List γ) (s : σ) (ω : ℕ → Bool) :
    (iterate step (x :: xs) s).time ω = (step x s >>=ᶜ iterate step xs).time ω := by
  rw [iterate_cons, bind_eq_seqWith]
  exact time_seqWith_eq (step x s) (overCost s)
    (fun x p q => ⟨p.time + q.time, max p.space (Sized.bits x + q.space)⟩) (fun _ _ _ => rfl) _ ω

theorem time_iterate_cons (x : γ) (xs : List γ) (s : σ) (ω : ℕ → Bool) :
    (iterate step (x :: xs) s).time ω =
      ((step x s) (evens ω)).elim ⊤ fun p => p.2.time + (iterate step xs p.1).time (odds ω) := by
  simp only [iterate_cons, time, seqWith_eq, seqRest]
  rcases step x s (evens ω) with _ | ⟨y, k⟩
  · rfl
  · simp only [Option.bind_some, Option.elim_some]
    rcases iterate step xs y (odds ω) with _ | ⟨z, q⟩
    · simp
    · simp [overCost]

theorem space_iterate_cons (x : γ) (xs : List γ) (s : σ) (ω : ℕ → Bool) :
    (iterate step (x :: xs) s).space ω =
      ((step x s) (evens ω)).elim ⊤ fun p =>
        max (Sized.bits s + p.2.space) ((iterate step xs p.1).space (odds ω)) := by
  simp only [iterate_cons, space, seqWith_eq, seqRest]
  rcases step x s (evens ω) with _ | ⟨y, k⟩
  · rfl
  · simp only [Option.bind_some, Option.elim_some]
    rcases iterate step xs y (odds ω) with _ | ⟨z, q⟩
    · simp
    · simp [overCost]

theorem meas_iterate (hs : ∀ x s, (step x s).Meas) : ∀ (xs : List γ) (s : σ),
    (iterate step xs s).Meas
  | [], s => meas_pure s
  | _ :: xs, _ => meas_seqWith _ (hs _ _) fun s' => meas_iterate hs xs s'

theorem returns_iterate (hs : ∀ x s, (step x s).Returns) : ∀ (xs : List γ) (s : σ),
    (iterate step xs s).Returns
  | [], _ => fun _ => rfl
  | _ :: xs, _ => returns_seqWith _ (hs _ _) fun s' => returns_iterate hs xs s'

/-- The loop's law, one pass at a time: condition on the first pass's state. -/
theorem outProb_iterate_cons (hs : ∀ x s, (step x s).Meas) (x : γ) (xs : List γ) (s : σ)
    (Q : σ → Prop) :
    (iterate step (x :: xs) s).outProb Q =
      ∫⁻ ω, ((step x s).out ω).elim 0 (fun s' => (iterate step xs s').outProb Q)
        ∂coinMeasure := by
  have : (iterate step (x :: xs) s).outProb Q = (step x s >>=ᶜ iterate step xs).outProb Q := by
    unfold outProb
    simp only [out_iterate_eq_bind]
  rw [this, outProb_bind_out (hs x s) (fun s' => meas_iterate step hs xs s')]

/-- Expected time, one pass at a time (`expTime_bind`). -/
theorem expTime_iterate_cons (hs : ∀ x s, (step x s).Meas) (x : γ) (xs : List γ) (s : σ) :
    (iterate step (x :: xs) s).expTime =
      (step x s).expTime +
        ∫⁻ ω, ((step x s) ω).elim 0 (fun p => (iterate step xs p.1).expTime) ∂coinMeasure := by
  have : (iterate step (x :: xs) s).expTime = (step x s >>=ᶜ iterate step xs).expTime := by
    unfold expTime
    simp only [time_iterate_eq_bind]
  rw [this, expTime_bind (hs x s) (fun s' => meas_iterate step hs xs s')]

/-- A loop whose passes are deterministic computes the fold of their values. -/
theorem out_iterate_foldl (g : γ → σ → σ) (hg : ∀ x s ω, (step x s).out ω = some (g x s)) :
    ∀ (xs : List γ) (s : σ) (ω : ℕ → Bool),
      (iterate step xs s).out ω = some (xs.foldl (fun s x => g x s) s)
  | [], s, ω => rfl
  | x :: xs, s, ω => by
    rw [out_iterate_cons, hg, Option.bind_some, out_iterate_foldl g hg xs]
    rfl

/-- An invariant kept by every pass holds of the loop's result. -/
theorem out_iterate_inv (I : σ → Prop)
    (hI : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' → I s') :
    ∀ (xs : List γ) (s : σ), I s → ∀ ω s', (iterate step xs s).out ω = some s' → I s'
  | [], s, hs, ω, s', h => by
    rw [iterate_nil] at h
    cases h; exact hs
  | x :: xs, s, hs, ω, s', h => by
    rw [out_iterate_cons] at h
    obtain ⟨s₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    exact out_iterate_inv I hI xs s₁ (hI x s hs _ s₁ h₁) _ s' h

/-- **Time of the loop**: if every pass from a state satisfying the invariant `I` takes time
`≤ t x` and keeps `I`, the loop takes time `≤ ∑_{x ∈ xs} t x`. -/
theorem time_iterate_le (I : σ → Prop) (t : γ → ℕ∞)
    (hI : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' → I s')
    (ht : ∀ x s, I s → ∀ ω, (step x s).time ω ≤ t x) :
    ∀ (xs : List γ) (s : σ), I s → ∀ ω, (iterate step xs s).time ω ≤ (xs.map t).sum
  | [], s, _, ω => by simp [iterate_nil, time, pure]
  | x :: xs, s, hs, ω => by
    rw [time_iterate_cons, List.map_cons, List.sum_cons]
    have h1 := ht x s hs (evens ω)
    rcases hp : step x s (evens ω) with _ | ⟨s', k⟩
    · simp only [time, hp, Option.elim_none] at h1
      simp [top_le_iff.1 h1]
    · simp only [time, hp, Option.elim_some] at h1
      simp only [Option.elim_some]
      exact add_le_add h1 (time_iterate_le I t hI ht xs s'
        (hI x s hs (evens ω) s' (by simp [out, hp])) (odds ω))

/-- **Space of the loop**: if every pass from a state `s` satisfying the invariant `I` keeps `I`
and runs in space `≤ S − bits s` (`bits s + pass space ≤ S`), the loop runs in space `≤ S`: the
maximum over the passes, not the sum (each pass overwrites the state). -/
theorem space_iterate_le (I : σ → Prop) (S : ℕ∞)
    (hI : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' → I s')
    (hS : ∀ x s, I s → ∀ ω, Sized.bits s + (step x s).space ω ≤ S) :
    ∀ (xs : List γ) (s : σ), I s → ∀ ω, (iterate step xs s).space ω ≤ S
  | [], s, _, ω => by simp [iterate_nil, space, pure]
  | x :: xs, s, hs, ω => by
    rw [space_iterate_cons]
    have h1 := hS x s hs (evens ω)
    rcases hp : step x s (evens ω) with _ | ⟨s', k⟩
    · simp only [space, hp, Option.elim_none, add_top] at h1
      simp [top_le_iff.1 h1]
    · simp only [space, hp, Option.elim_some] at h1
      simp only [Option.elim_some]
      exact max_le h1 (space_iterate_le I S hI hS xs s'
        (hI x s hs (evens ω) s' (by simp [out, hp])) (odds ω))

/-- **Expected time of the loop**: if every pass from a state satisfying the invariant `I` keeps
`I` and has expected time `≤ t`, the loop has expected time `≤ |xs| · t`. -/
theorem expTime_iterate_le (hs : ∀ x s, (step x s).Meas) (I : σ → Prop) (t : ℝ≥0∞)
    (hI : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' → I s')
    (ht : ∀ x s, I s → (step x s).expTime ≤ t) :
    ∀ (xs : List γ) (s : σ), I s → (iterate step xs s).expTime ≤ xs.length * t
  | [], s, _ => by simp [iterate_nil, expTime_pure]
  | x :: xs, s, hsI => by
    rw [expTime_iterate_cons step hs, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm _ t]
    refine add_le_add (ht x s hsI) ?_
    calc ∫⁻ ω, ((step x s) ω).elim 0 (fun p => (iterate step xs p.1).expTime) ∂coinMeasure
        ≤ ∫⁻ _ω, (xs.length * t : ℝ≥0∞) ∂coinMeasure := by
          refine lintegral_mono fun ω => ?_
          rcases hp : step x s ω with _ | ⟨s', k⟩
          · exact zero_le
          · exact expTime_iterate_le hs I t hI ht xs s'
              (hI x s hsI ω s' (by simp [out, hp]))
      _ = xs.length * t := by simp

end Iterate

/-- Smoke test: three passes of space `5` over a one-bit state run in space `1 + 5` (the
maximum, not the sum) and time `3` (the sum). -/
example (ω : ℕ → Bool) :
    (iterate (fun (_ : Unit) (b : Bool) => charge 1 5 b) [(), (), ()] true).space ω = 6 ∧
    (iterate (fun (_ : Unit) (b : Bool) => charge 1 5 b) [(), (), ()] true).time ω = 3 := by
  refine ⟨?_, ?_⟩
  · simp only [space_iterate_cons, charge, Option.elim_some]
    simp [iterate_nil, space, pure, Sized.bits]
    norm_num
  · simp only [time_iterate_cons, charge, Option.elim_some]
    simp [iterate_nil, time, pure]
    norm_num

/-! ### The capped loop -/

theorem returns_bind {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Returns)
    (hf : ∀ x, (f x).Returns) : (c >>=ᶜ f).Returns := by
  intro ω
  rw [bind_eq]
  obtain ⟨⟨x, k⟩, hx⟩ := Option.isSome_iff_exists.1 (hc (evens ω))
  rw [hx]
  simp only [bindRest, Option.bind_some, Option.isSome_map]
  exact hf x (odds ω)

theorem returns_of_out {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v) : c.Returns := by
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

/-- One attempt of the capped loop from the state `s`: `some none` (no proposal accepted yet)
runs the proposal `prop`; a finished state (`none`: an inner timeout; `some (some a)`: `a`
accepted) is kept, at no cost. -/
noncomputable def capPass [Sized α] (prop : Comp (Option (Option α))) (_ : Unit) :
    Option (Option α) → Comp (Option (Option α))
  | some none => prop
  | s => pure s

/-- Run `prop` up to `T` times (see the module docstring), as an overwrite loop
(`Comp.iterate`): the state is the last proposal's result, each attempt overwriting the last.
The result is read off the final state (`Option.join`: a state still `some none` after `T`
attempts is a timeout). The attempt counter and the reading of the proposal's tag are not
charged: the paper charges only the proposals ("Capping at `T` attempts", §2.1, PDF p. 8;
Definition 6.1, PDF p. 45). -/
noncomputable def capLoop [Sized α] (T : ℕ) (prop : Comp (Option (Option α))) :
    Comp (Option α) :=
  iterate (capPass prop) (List.replicate T ()) (some none) >>=ᶜ fun s => pure s.join

theorem meas_capPass [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Meas) (u : Unit)
    (s : Option (Option α)) : (capPass prop u s).Meas := by
  rcases s with _ | _ | a
  · exact meas_pure _
  · exact hp
  · exact meas_pure _

theorem returns_capPass [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Returns) (u : Unit)
    (s : Option (Option α)) : (capPass prop u s).Returns := by
  rcases s with _ | _ | a
  · exact fun _ => rfl
  · exact hp
  · exact fun _ => rfl

theorem meas_capLoop [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    ∀ T, (capLoop T prop).Meas := fun _ =>
  meas_bind (meas_iterate _ (meas_capPass hp) _ _) fun _ => meas_pure _

theorem returns_capLoop [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Returns) :
    ∀ T, (capLoop T prop).Returns := fun _ =>
  returns_bind (returns_iterate _ (returns_capPass hp) _ _) fun _ => fun _ => rfl

/-- A finished state is kept by the remaining attempts. -/
theorem out_iterate_capPass_done [Sized α] (prop : Comp (Option (Option α)))
    {s : Option (Option α)} (hs : s ≠ some none) :
    ∀ (T : ℕ) (ω : ℕ → Bool), (iterate (capPass prop) (List.replicate T ()) s).out ω = some s
  | 0, _ => rfl
  | T + 1, ω => by
    have hp : capPass prop () s = pure s := by
      rcases s with _ | _ | a
      · rfl
      · exact absurd rfl hs
      · rfl
    rw [List.replicate_succ, out_iterate_cons, hp]
    exact out_iterate_capPass_done prop hs T (odds ω)

/-- The attempts' law: `Pr[state = some (some a)] = Pr[prop accepts a] · ∑_{k<T} rᵏ` and
`Pr[state is a timeout] = Pr[prop times out] · ∑_{k<T} rᵏ + r^T`, `r = Pr[prop rejects]`. -/
theorem iterate_capPass_law [Sized α] (T : ℕ) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) :
    (∀ a, (iterate (capPass prop) (List.replicate T ()) (some none)).outProb
        (· = some (some a)) =
      prop.outProb (· = some (some a)) *
        ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k) ∧
    (iterate (capPass prop) (List.replicate T ()) (some none)).outProb
        (fun s => s.join = none) =
      prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k +
        prop.outProb (· = some none) ^ T := by
  classical
  induction T with
  | zero =>
    refine ⟨fun a => ?_, ?_⟩ <;> simp [iterate_nil, outProb_pure]
  | succ T ih =>
    have hm := meas_capPass hp
    have hcp : capPass prop () (some none) = prop := rfl
    refine ⟨fun a => ?_, ?_⟩
    · rw [List.replicate_succ, outProb_iterate_cons _ hm, hcp]
      refine (lintegral_congr fun ω => ?_).trans
        (lintegral_two hp (v₁ := some none) (v₂ := some (some a)) (by simp)
          ((iterate (capPass prop) (List.replicate T ()) (some none)).outProb
            (· = some (some a)))) |>.trans ?_
      · rcases prop.out ω with _ | _ | _ | b
        · rfl
        · simp only [Option.elim_some]
          rw [outProb_of_out (out_iterate_capPass_done prop (by simp) T)]; simp
        · simp
        · simp only [Option.elim_some]
          rw [outProb_of_out (out_iterate_capPass_done prop (by simp) T)]
          by_cases hb : b = a
          · subst hb; simp
          · simp [hb]
      rw [ih.1, Finset.sum_range_succ', pow_zero, geom_shift]
      ring
    · rw [List.replicate_succ, outProb_iterate_cons _ hm, hcp]
      refine (lintegral_congr fun ω => ?_).trans
        (lintegral_two hp (v₁ := some none) (v₂ := none) (by simp)
          ((iterate (capPass prop) (List.replicate T ()) (some none)).outProb
            (fun s => s.join = none))) |>.trans ?_
      · rcases prop.out ω with _ | _ | _ | b
        · rfl
        · simp only [Option.elim_some]
          rw [outProb_of_out (out_iterate_capPass_done prop (by simp) T)]; simp
        · simp
        · simp only [Option.elim_some]
          rw [outProb_of_out (out_iterate_capPass_done prop (by simp) T)]; simp
      rw [ih.2, Finset.sum_range_succ', pow_zero, geom_shift, pow_succ']
      ring

/-- `Pr[capLoop T prop = some a] = Pr[prop accepts a] · ∑_{k<T} Pr[prop rejects]ᵏ`. -/
theorem capLoop_some [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas)
    (a : α) :
    (capLoop T prop).outProb (· = some a) =
      prop.outProb (· = some (some a)) *
        ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k := by
  rw [capLoop, outProb_bind_pure (meas_iterate _ (meas_capPass hp) _ _), ←
    (iterate_capPass_law T hp).1 a]
  congr 1; funext s
  simp only [Option.join_eq_some_iff]

/-- `Pr[capLoop T prop = none] = Pr[prop times out] · ∑_{k<T} rᵏ + r^T`. -/
theorem capLoop_none [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas) :
    (capLoop T prop).outProb (· = none) =
      prop.outProb (· = none) * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k +
        prop.outProb (· = some none) ^ T := by
  rw [capLoop, outProb_bind_pure (meas_iterate _ (meas_capPass hp) _ _),
    (iterate_capPass_law T hp).2]

/-- A computation whose time is `≤ t` on every coin sequence has expected time `≤ t`. -/
theorem expTime_le_of_time_le {c : Comp α} {t : ℕ∞} (h : ∀ ω, c.time ω ≤ t) :
    c.expTime ≤ (t : ℝ≥0∞) := by
  unfold expTime
  calc ∫⁻ ω, (c.time ω : ℝ≥0∞) ∂coinMeasure ≤ ∫⁻ _ω, (t : ℝ≥0∞) ∂coinMeasure :=
        lintegral_mono fun ω => ENat.toENNReal_le.2 (h ω)
    _ = t := by simp

/-- **Expected time of the capped loop**: at most `T` proposals, so `≤ T · E[proposal]`
(a finished state costs nothing). -/
theorem expTime_capLoop_le [Sized α] (T : ℕ) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) {t : ℝ≥0∞} (ht : prop.expTime ≤ t) : (capLoop T prop).expTime ≤ T * t := by
  rw [capLoop, expTime_bind (meas_iterate _ (meas_capPass hp) _ _) fun _ => meas_pure _]
  simp only [expTime_pure]
  have h0 : ∀ ω, ((iterate (capPass prop) (List.replicate T ()) (some none)) ω).elim 0
      (fun p => (0 : ℝ≥0∞)) = 0 := fun ω => by
    rcases iterate (capPass prop) (List.replicate T ()) (some none) ω <;> rfl
  simp only [h0, lintegral_zero, add_zero]
  have := expTime_iterate_le (capPass prop) (meas_capPass hp) (fun _ => True) t
    (fun _ _ _ _ _ _ => trivial) (fun _ s _ => by
      rcases s with _ | _ | a
      · rw [show capPass prop () none = pure none from rfl, expTime_pure]; exact zero_le
      · exact ht
      · rw [show capPass prop () (some (some a)) = pure (some (some a)) from rfl, expTime_pure]
        exact zero_le) (List.replicate T ()) (some none) trivial
  simpa using this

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


open _root_.IntegerFactorization.Comp

/-- The capped uniform sampler of §2.1 (PDF p. 8): its output is `none` (timeout) or `some k`,
`k < K`, almost surely, with `Pr[none] = f` and `Pr[some k] = (1 − f)/K`. -/
theorem Primitives.uniform_sum (prim : Primitives) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ∑ v ∈ insert none ((Finset.range K).image some),
      (prim.uniform K T hK hT).1.outProb (· = v) = 1 := by
  obtain ⟨⟨hm, -, -⟩, hf, hs, -⟩ := (prim.uniform K T hK hT).2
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
  obtain ⟨⟨hm, -, -⟩, hf, hs, -⟩ := (prim.uniform K T hK hT).2
  rw [lintegral_out_eq_sum hm _ (ae_mem_of_sum hm _ (prim.uniform_sum K T hK hT)),
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
    outProb_eq_failProb]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [outProb_eq_sampleProb, hs k (Finset.mem_range.1 hk)]

end IntegerFactorization
