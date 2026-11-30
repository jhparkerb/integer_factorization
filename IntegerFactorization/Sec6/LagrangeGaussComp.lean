import IntegerFactorization.Prop23
import IntegerFactorization.Capped
import IntegerFactorization.StatedStepCosts

/-!
# Lagrange–Gauss reduction as a computation (Proposition 2.3(1), PDF pp. 9, 50)

Definition 6.1, Step 3(b) (PDF p. 45): "Run Lagrange–Gauss reduction (Proposition 2.3(1)) on
`L_{w_m}` … to find a shortest nonzero vector `(x₁, y₁)` with `x₁ > 0`."

**Cost, as the paper states it.** Proof of Proposition 2.3(1) (PDF p. 50): "Order the input basis
so `‖w₁‖₂ ≤ ‖w₂‖₂`, and repeat: set `k := ⌊⟨w₁, w₂⟩/‖w₁‖₂² + ½⌋ ∈ ℤ` and `w₂′ := w₂ − k w₁` … If
`‖w₂′‖₂ ≥ ‖w₁‖₂`, halt and return `(w₁, w₂′)`; otherwise swap `(w₁, w₂) ← (w₂′, w₁)` and
continue. … All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit
operations and `O(ln B₀)` space, giving total time `O((ln B₀)³)` and space `O(ln B₀)`."
So each pass of the loop is one step charged `C · (lg B₀)²` time and `C · lg B₀` space
(`lgStepC`; `C` the constant of `Primitives`, logarithms as bit lengths `lg`), where `B₀ ≥ 2`
bounds both input norms (Proposition 2.3(1), PDF p. 9: "`max(‖w₁‖₂, ‖w₂‖₂) ≤ B₀` (`B₀ ≥ 2`)";
here `lgB0`, the least such integer of the form `max 2 (⌊√·⌋ + 1)`). The initial ordering, the
halting test, the swap and the sign normalisation `x₁ > 0` of Step 3(b) are not charged
separately: the paper charges them nowhere (PDF pp. 45, 50).

The loop's values are the repository's `lagrangeGauss` (`Lattice2.lean`), whose correctness is
Proposition 2.3(1) (`lagrangeGauss_spec`): `out_lgAuxC`, `out_lgOutC`.

The loop overwrites its state, as the paper's machine does: it is the overwrite loop
`Comp.iterate` (`Capped.lean`) over the state `(w₁, w₂, halted)`, each step's pair replacing the
last ("each step takes … `O(ln B₀)` space, giving … space `O(ln B₀)`", PDF p. 50). The loop runs at
most `fuel` passes; a pass from a halted state does nothing. The bound `fuel` is there only
because a Lean loop needs a length (the loop's own termination is the strict decrease of `‖w₁‖²`
at every swap); the bound used always exceeds the number of steps (`out_lgAuxC`), so it is never
reached and is not part of the algorithm.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-- `B₀`: an integer `≥ 2` bounding the norms of both input vectors (Proposition 2.3(1), PDF
p. 9: "`max(‖w₁‖₂, ‖w₂‖₂) ≤ B₀` (`B₀ ≥ 2`)"). -/
def lgB0 (w₁ w₂ : ℤ × ℤ) : ℕ := max 2 (Nat.sqrt (max (nsq w₁).toNat (nsq w₂).toNat) + 1)

/-- The state of the Lagrange–Gauss loop: the current pair `(w₁, w₂)` and whether the loop has
halted. -/
abbrev LgState : Type := (ℤ × ℤ) × (ℤ × ℤ) × Bool

namespace Primitives

variable (prim : Primitives)

/-- One Lagrange–Gauss step, within its stated cost (PDF p. 50: "each step takes `O((ln B₀)²)` bit
operations and `O(ln B₀)` space"), the field `lgStep` of `StatedStepCosts`: it returns the
size-reduced vector `w₂′ = w₂ − k w₁`. -/
noncomputable def lgStepC [sc : StatedStepCosts prim.C] (B₀ : ℕ) (w₁ w₂ : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  Comp.charge (sc.lgStep B₀).time (sc.lgStep B₀).space (sizeReduce w₁ w₂)

/-- **One pass of the Lagrange–Gauss loop** (PDF p. 50): from `(w₁, w₂)`, one step gives
`w₂′ = w₂ − k w₁`; "If `‖w₂′‖₂ ≥ ‖w₁‖₂`, halt and return `(w₁, w₂′)`; otherwise swap
`(w₁, w₂) ← (w₂′, w₁)` and continue" (and halt at `(w₁, w₂′)` when `w₂′ = 0`, a dependent input;
halt at once when `w₁ = 0`). A halted state is kept. -/
noncomputable def lgPassC [StatedStepCosts prim.C] (B₀ : ℕ) (_ : Unit)
    (s : LgState) : Comp LgState :=
  if s.2.2 then Comp.pure s else
  if s.1 = 0 then Comp.pure (s.1, s.2.1, true) else
  prim.lgStepC B₀ s.1 s.2.1 >>=ᶜ fun w₂' =>
    if nsq s.1 ≤ nsq w₂' then Comp.pure (s.1, w₂', true) else
    if w₂' = 0 then Comp.pure (s.1, w₂', true) else Comp.pure (w₂', s.1, false)

/-- The Lagrange–Gauss loop from an ordered pair `(w₁, w₂)` (PDF p. 50): at most `fuel` passes of
`lgPassC` in the overwrite loop, then the final pair is read off the state. -/
noncomputable def lgAuxC [StatedStepCosts prim.C] (B₀ fuel : ℕ)
    (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ()) (w₁, w₂, false) >>=ᶜ fun s =>
    Comp.pure (s.1, s.2.1)

/-- Lagrange–Gauss on a basis `(w₁, w₂)`: order the input so `‖w₁‖ ≤ ‖w₂‖`, then loop. -/
noncomputable def lgC [StatedStepCosts prim.C] (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  if nsq w₁ ≤ nsq w₂ then prim.lgAuxC (lgB0 w₁ w₂) ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₁ w₂
  else prim.lgAuxC (lgB0 w₁ w₂) ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₂ w₁

/-- Step 3(b)'s blind smoothing: a shortest nonzero vector of `L_z = {(x, y) : x ≡ z y (mod N)}`
from the basis `(N, 0), (z, 1)`, with sign flipped if its first coordinate is negative. -/
noncomputable def lgOutC [StatedStepCosts prim.C] (N z : ℤ) : Comp (ℤ × ℤ) :=
  prim.lgC (N, 0) (z, 1) >>=ᶜ fun r => Comp.pure (if r.1.1 < 0 then -r.1 else r.1)

/-! ### Values -/

theorem out_pure {α : Type} (a : α) (ω : ℕ → Bool) : (Comp.pure a).out ω = some a := rfl

theorem out_lgStepC [StatedStepCosts prim.C] (B₀ : ℕ) (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgStepC B₀ w₁ w₂).out ω = some (sizeReduce w₁ w₂) := rfl

/-- A halted state is kept by the remaining passes. -/
theorem out_iterate_lgPassC_done [StatedStepCosts prim.C] (B₀ : ℕ) {s : LgState}
    (hs : s.2.2 = true) :
    ∀ (fuel : ℕ) (ω : ℕ → Bool),
      (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ()) s).out ω = some s
  | 0, _ => rfl
  | fuel + 1, ω => by
    have hp : prim.lgPassC B₀ () s = Comp.pure s := by simp [lgPassC, hs]
    rw [List.replicate_succ, Comp.out_iterate_cons, hp]
    exact out_iterate_lgPassC_done B₀ hs fuel (odds ω)

/-- The loop's state ends at `lagrangeGaussAux` (halted) when the bound exceeds `‖w₁‖²`. -/
theorem out_iterate_lgPassC [StatedStepCosts prim.C]
    (B₀ : ℕ) : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (nsq w₁).toNat < fuel →
    ∀ ω, (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ()) (w₁, w₂, false)).out ω =
      some ((lagrangeGaussAux w₁ w₂).1, (lagrangeGaussAux w₁ w₂).2, true)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, w₁, w₂, h, ω => by
    rw [List.replicate_succ, Comp.out_iterate_cons, lagrangeGaussAux.eq_1]
    by_cases hw : w₁ = 0
    · simp only [lgPassC, hw, Bool.false_eq_true, ite_false, ite_true, out_pure,
        Option.bind_some, dite_true]
      exact prim.out_iterate_lgPassC_done B₀ rfl fuel _
    · simp only [lgPassC, hw, Bool.false_eq_true, ite_false, dite_false, Comp.out_bind,
        out_lgStepC, Option.bind_some]
      by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
      · simp only [h1, ite_true, dite_true, out_pure, Option.bind_some]
        exact prim.out_iterate_lgPassC_done B₀ rfl fuel _
      · by_cases h2 : sizeReduce w₁ w₂ = 0
        · rw [ite_eq_right h1, ite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
          exact prim.out_iterate_lgPassC_done B₀ rfl fuel _
        · simp only [h1, h2, ite_false, dite_false, out_pure, Option.bind_some]
          apply out_iterate_lgPassC B₀ fuel
          have := nsq_nonneg (sizeReduce w₁ w₂)
          omega

/-- The loop computes `lagrangeGaussAux` when the bound exceeds `‖w₁‖²`. -/
theorem out_lgAuxC [StatedStepCosts prim.C] (B₀ : ℕ) (fuel : ℕ) (w₁ w₂ : ℤ × ℤ)
    (h : (nsq w₁).toNat < fuel)
    (ω : ℕ → Bool) : (prim.lgAuxC B₀ fuel w₁ w₂).out ω = some (lagrangeGaussAux w₁ w₂) := by
  rw [lgAuxC, Comp.out_bind, prim.out_iterate_lgPassC B₀ fuel w₁ w₂ h, Option.bind_some]
  rfl

theorem out_lgC [StatedStepCosts prim.C] (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).out ω = some (lagrangeGauss w₁ w₂) := by
  unfold lgC lagrangeGauss
  by_cases h : nsq w₁ ≤ nsq w₂
  · simp only [h, ite_true]
    exact prim.out_lgAuxC _ _ _ _ (by omega) _
  · simp only [h, ite_false]
    exact prim.out_lgAuxC _ _ _ _ (by omega) _

/-- **Step 3(b)'s Lagrange–Gauss returns `lgOut N z`** (Proposition 2.3(1)). -/
theorem out_lgOutC [StatedStepCosts prim.C] (N z : ℤ)
    (ω : ℕ → Bool) : (prim.lgOutC N z).out ω = some (lgOut N z) := by
  simp only [lgOutC, Comp.out_bind, out_lgC, Option.bind_some, lgOut]
  rfl

/-! ### Measurability and returning a value (no coins are read) -/

theorem meas_lgPassC [StatedStepCosts prim.C] (B₀ : ℕ) (u : Unit)
    (s : LgState) : (prim.lgPassC B₀ u s).Meas := by
  unfold lgPassC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _
  · refine Comp.meas_bind (Comp.meas_charge _ _ _) fun w₂' => ?_
    split_ifs
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _

theorem meas_lgAuxC [StatedStepCosts prim.C] (B₀ fuel : ℕ)
    (w₁ w₂ : ℤ × ℤ) : (prim.lgAuxC B₀ fuel w₁ w₂).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ (prim.meas_lgPassC B₀) _ _) fun _ => Comp.meas_pure _

theorem meas_lgC [StatedStepCosts prim.C] (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).Meas := by
  unfold lgC
  split_ifs
  · exact prim.meas_lgAuxC _ _ _ _
  · exact prim.meas_lgAuxC _ _ _ _

theorem meas_lgOutC [StatedStepCosts prim.C] (N z : ℤ) : (prim.lgOutC N z).Meas :=
  Comp.meas_bind (prim.meas_lgC _ _) fun _ => Comp.meas_pure _

theorem returns_lgOutC [StatedStepCosts prim.C] (N z : ℤ) : (prim.lgOutC N z).Returns := by
  intro ω
  have := prim.out_lgOutC N z ω
  simp only [Comp.out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

end Primitives

/-! ### The derived class `O((ln B₀)³)` (proof of Proposition 2.3(1), PDF p. 50)

"Suppose a non-halting step satisfies `‖w₂′‖₂² > ⅓‖w₁‖₂²`. In the immediately following
iteration, `|⟨w₂′, w₁⟩| ≤ ½‖w₁‖₂² < (3/2)‖w₂′‖₂²`, so the next rounding integer `k′` lies in
`{−1, 0, 1}`. If `k′ = 0`, then `‖w₁‖₂ > ‖w₂′‖₂` halts immediately; if `k′ = ±1`, then
`w₁′ := w₁ − k′w₂′` obeys `‖w₁′‖₂² = ‖w₁‖₂² − 2|⟨w₁, w₂′⟩| + ‖w₂′‖₂² ≥ ‖w₂′‖₂²` (since
`2|⟨w₁, w₂′⟩| ≤ ‖w₁‖₂²`), which also halts immediately. Hence every non-final swap shrinks
`‖w₂′‖₂² ≤ ⅓‖w₁‖₂²`, capping the iteration count at `2 + log₃(B₀²)`. All vectors remain bounded
in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations …, giving total time
`O((ln B₀)³)`."

`lg_shrink` is the first two sentences; `time_lgAuxC_le` the iteration cap times the per-step
charge; `time_lgC_le` the total: time `≤ 4C · (lg B₀)³`.

The space bound `O(ln B₀)` is derived below (`space_lgC_le`). -/

/-- The loop does not halt at `(w₁, w₂)`: the size-reduced `w₂′` is shorter than `w₁` and
nonzero. -/
def LgGo (w₁ w₂ : ℤ × ℤ) : Prop :=
  ¬ nsq w₁ ≤ nsq (sizeReduce w₁ w₂) ∧ sizeReduce w₁ w₂ ≠ 0

/-- `|p| < (3/2) q` (`q > 0`) puts the rounding `⌊p/q + ½⌋` in `{−1, 0, 1}`. -/
theorem roundDiv_small (p q : ℤ) (hq : 0 < q) (hp : 2 * |p| < 3 * q) :
    roundDiv p q = -1 ∨ roundDiv p q = 0 ∨ roundDiv p q = 1 := by
  unfold roundDiv
  have h1 := Int.emod_nonneg (2 * p + q) (by positivity : (2 * q) ≠ 0)
  have h2 := Int.emod_lt_of_pos (2 * p + q) (by positivity : 0 < 2 * q)
  have h3 := Int.emod_add_mul_ediv (2 * p + q) (2 * q)
  have hp' : -(3 * q) < 2 * p ∧ 2 * p < 3 * q := by
    constructor <;> cases abs_cases p <;> linarith
  set k := (2 * p + q) / (2 * q)
  have hk1 : -2 < k := by
    by_contra h; push Not at h; nlinarith
  have hk2 : k < 2 := by
    by_contra h; push Not at h; nlinarith
  omega

/-- **A non-halting step followed by a non-halting step shrinks by `3`** (PDF p. 50): if the
loop does not halt at `(w₁, w₂)` nor at the next pair `(w₂′, w₁)`, then
`3‖w₂′‖² ≤ ‖w₁‖²`. -/
theorem lg_shrink {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) (h₁ : LgGo w₁ w₂)
    (h₂ : LgGo (sizeReduce w₁ w₂) w₁) : 3 * nsq (sizeReduce w₁ w₂) ≤ nsq w₁ := by
  set v := sizeReduce w₁ w₂ with hv
  by_contra hlt
  push Not at hlt
  have hip : 2 * |ip w₁ v| ≤ nsq w₁ := sizeReduce_ip_le w₁ w₂ hw
  have hvpos : 0 < nsq v := lt_of_le_of_ne (nsq_nonneg _) (fun h => h₁.2 (nsq_eq_zero.1 h.symm))
  have hsym : ip v w₁ = ip w₁ v := by simp only [ip]; ring
  -- `|⟨w₂′, w₁⟩| ≤ ½‖w₁‖² < (3/2)‖w₂′‖²`, so `k′ ∈ {−1, 0, 1}`
  have hsmall : 2 * |ip v w₁| < 3 * nsq v := by rw [hsym]; linarith
  have hk := roundDiv_small (ip v w₁) (nsq v) hvpos hsmall
  -- the next pair halts: `‖w₁′‖² ≥ ‖w₂′‖²`
  apply h₂.1
  have hw1 : sizeReduce v w₁ = w₁ - roundDiv (ip v w₁) (nsq v) • v := rfl
  have hab := abs_le.1 (le_refl |ip w₁ v|)
  rcases hk with hk | hk | hk
  · rw [hw1, hk, show w₁ - (-1 : ℤ) • v = (1 : ℤ) • w₁ + (1 : ℤ) • v by
      ext <;> simp, nsq_comb]
    have := neg_abs_le (ip w₁ v)
    nlinarith
  · rw [hw1, hk, zero_smul, sub_zero]; exact le_of_lt (not_le.1 h₁.1)
  · rw [hw1, hk, show w₁ - (1 : ℤ) • v = (1 : ℤ) • w₁ + (-1 : ℤ) • v by
      ext <;> simp <;> ring, nsq_comb]
    have := le_abs_self (ip w₁ v)
    nlinarith

/-- The state after one step from the unhalted pair `(w₁, w₂)`, `w₁ ≠ 0` (PDF p. 50). -/
def lgNext (w₁ w₂ : ℤ × ℤ) : LgState :=
  if nsq w₁ ≤ nsq (sizeReduce w₁ w₂) then (w₁, sizeReduce w₁ w₂, true) else
  if sizeReduce w₁ w₂ = 0 then (w₁, sizeReduce w₁ w₂, true) else (sizeReduce w₁ w₂, w₁, false)

/-- The state after one pass from `s` (`lgPassC`'s value). -/
def lgPassV (s : LgState) : LgState :=
  if s.2.2 then s else if s.1 = 0 then (s.1, s.2.1, true) else lgNext s.1 s.2.1

namespace Primitives

variable (prim : Primitives)

/-- One pass from an unhalted pair with `w₁ ≠ 0` is one step: the step's time (`≤ C (lg B₀)²`),
space the step's (`≤ C lg B₀`) or the held `w₂′`. -/
theorem lgPassC_go [StatedStepCosts prim.C] (B₀ : ℕ) {w₁ : ℤ × ℤ} (hw : w₁ ≠ 0) (w₂ : ℤ × ℤ)
    (ω : ℕ → Bool) :
    prim.lgPassC B₀ () (w₁, w₂, false) ω = some (lgNext w₁ w₂,
      ⟨((StatedStepCosts.lgStep (C := prim.C) B₀).time : ℕ),
        max ((StatedStepCosts.lgStep (C := prim.C) B₀).space : ℕ)
          (Sized.bits (sizeReduce w₁ w₂))⟩) := by
  simp only [lgPassC, hw, Bool.false_eq_true, ite_false, lgStepC, Comp.bind_eq, Comp.bindRest,
    Comp.charge, Option.bind_some, lgNext]
  split_ifs <;> simp [Comp.pure]

/-- One pass from a halted state, or from `w₁ = 0`, costs nothing. -/
theorem lgPassC_stop [StatedStepCosts prim.C] (B₀ : ℕ) {s : LgState} (hs : s.2.2 = true ∨ s.1 = 0)
    (ω : ℕ → Bool) :
    prim.lgPassC B₀ () s ω = some (lgPassV s, ⟨0, 0⟩) := by
  rcases hs with hs | hs
  · simp [lgPassC, lgPassV, hs, Comp.pure]
  · by_cases h : s.2.2 = true
    · simp [lgPassC, lgPassV, h, Comp.pure]
    · simp [lgPassC, lgPassV, h, hs, Comp.pure]

theorem out_lgPassC [StatedStepCosts prim.C] (B₀ : ℕ) (s : LgState) (ω : ℕ → Bool) :
    (prim.lgPassC B₀ () s).out ω = some (lgPassV s) := by
  by_cases hs : s.2.2 = true ∨ s.1 = 0
  · simp [Comp.out, prim.lgPassC_stop B₀ hs ω]
  · push Not at hs
    obtain ⟨w₁, w₂, b⟩ := s
    simp only [Bool.not_eq_true] at hs
    obtain ⟨rfl, hw⟩ := hs
    simp [Comp.out, prim.lgPassC_go B₀ hw w₂ ω, lgPassV, hw]

/-- From a halted state the remaining passes take no time. -/
theorem time_iterate_lgPassC_done [StatedStepCosts prim.C] (B₀ : ℕ) {s : LgState}
    (hs : s.2.2 = true) :
    ∀ (fuel : ℕ) (ω : ℕ → Bool),
      (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ()) s).time ω = 0
  | 0, _ => rfl
  | fuel + 1, ω => by
    rw [List.replicate_succ, Comp.time_iterate_cons, prim.lgPassC_stop B₀ (Or.inl hs)]
    simp only [Option.elim_some, zero_add, lgPassV, hs, ite_true]
    exact time_iterate_lgPassC_done B₀ hs fuel (odds ω)

/-- **The iteration cap times the per-step charge** (PDF p. 50): from `(w₁, w₂)` with
`‖w₁‖² ≤ M`, the loop takes at most `2 + log₃ M` steps, each charged `C (lg B₀)²`. -/
theorem time_iterate_lgPassC_le [StatedStepCosts prim.C]
    (B₀ : ℕ) : ∀ (fuel : ℕ) (ω : ℕ → Bool) (w₁ w₂ : ℤ × ℤ) (M : ℕ),
    nsq w₁ ≤ M →
    (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ()) (w₁, w₂, false)).time ω ≤
      ((2 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ)
  | 0, ω, _, _, _, _ => by simp [Comp.iterate_nil, Comp.time, Comp.pure]
  | fuel + 1, ω, w₁, w₂, M, hM => by
    rw [List.replicate_succ, Comp.time_iterate_cons]
    by_cases hw : w₁ = 0
    · rw [prim.lgPassC_stop B₀ (Or.inr hw)]
      simp only [Option.elim_some, zero_add]
      rw [prim.time_iterate_lgPassC_done B₀ (by simp [lgPassV, hw]) fuel]
      exact bot_le
    rw [prim.lgPassC_go B₀ hw w₂, Option.elim_some]
    by_cases g₁ : LgGo w₁ w₂
    · have hn : lgNext w₁ w₂ = (sizeReduce w₁ w₂, w₁, false) := by
        simp [lgNext, g₁.1, g₁.2]
      rw [hn]
      -- the rest of the loop, from `(w₂′, w₁)`
      have hrest : (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ())
          (sizeReduce w₁ w₂, w₁, false)).time (odds ω) ≤
          ((1 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) := by
        rcases fuel with _ | fuel
        · simp [Comp.iterate_nil, Comp.time, Comp.pure]
        by_cases g₂ : LgGo (sizeReduce w₁ w₂) w₁
        · have h3 := lg_shrink hw g₁ g₂
          have hM3 : nsq (sizeReduce w₁ w₂) ≤ ((M / 3 : ℕ) : ℤ) := by
            have : 3 * nsq (sizeReduce w₁ w₂) ≤ (M : ℤ) := h3.trans hM
            omega
          have hv0 : 0 < nsq (sizeReduce w₁ w₂) :=
            lt_of_le_of_ne (nsq_nonneg _) (fun h => g₁.2 (nsq_eq_zero.1 h.symm))
          have hM3' : 3 ≤ M := by omega
          have hlog : Nat.log 3 (M / 3) + 1 = Nat.log 3 M := by
            rw [Nat.log_div_base]
            exact Nat.sub_add_cancel (Nat.log_pos (by norm_num) hM3')
          refine (time_iterate_lgPassC_le B₀ (fuel + 1) (odds ω) _ w₁ (M / 3) hM3).trans ?_
          rw [← hlog]
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        · rw [List.replicate_succ, Comp.time_iterate_cons, prim.lgPassC_go B₀ g₁.2,
            Option.elim_some, prim.time_iterate_lgPassC_done B₀ (by
              unfold lgNext; split_ifs with hh hz
              · rfl
              · rfl
              · exact absurd ⟨hh, hz⟩ g₂) fuel, add_zero]
          dsimp only
          have := (StatedStepCosts.lgStep (C := prim.C) B₀).time_le
          exact_mod_cast this.trans (Nat.le_mul_of_pos_left _ (by omega))
      calc (((StatedStepCosts.lgStep (C := prim.C) B₀).time : ℕ) : ℕ∞) +
            (Comp.iterate (prim.lgPassC B₀) (List.replicate fuel ())
              (sizeReduce w₁ w₂, w₁, false)).time (odds ω)
          ≤ ((prim.C * lg B₀ ^ 2 : ℕ) : ℕ∞) + ((1 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) :=
            add_le_add (by exact_mod_cast (StatedStepCosts.lgStep (C := prim.C) B₀).time_le) hrest
        _ = ((2 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) := by push_cast; ring
    · rw [prim.time_iterate_lgPassC_done B₀ (by
          unfold lgNext; split_ifs with hh hz
          · rfl
          · rfl
          · exact absurd ⟨hh, hz⟩ g₁) fuel, add_zero]
      dsimp only
      have := (StatedStepCosts.lgStep (C := prim.C) B₀).time_le
      exact_mod_cast this.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The loop's time is the passes' time (reading off the final pair is free). -/
theorem time_lgAuxC_le [StatedStepCosts prim.C] (B₀ : ℕ) (fuel : ℕ) (ω : ℕ → Bool) (w₁ w₂ : ℤ × ℤ)
    (M : ℕ)
    (hM : nsq w₁ ≤ M) : (prim.lgAuxC B₀ fuel w₁ w₂).time ω ≤
      ((2 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) := by
  have := Comp.time_bind_le (t₂ := 0)
    (fun ω' => prim.time_iterate_lgPassC_le B₀ fuel ω' w₁ w₂ M hM)
    (f := fun s => Comp.pure (s.1, s.2.1)) (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω
  rwa [add_zero] at this

/-- `2 + log₃(B₀²) ≤ 4 lg B₀` for `B₀ ≥ 2` (`log₃ ≤ log₂ < size`, `size(B₀²) ≤ 2 size B₀`). -/
theorem log3_sq_le (B₀ : ℕ) (hB : 2 ≤ B₀) : 2 + Nat.log 3 (B₀ ^ 2) ≤ 4 * lg B₀ := by
  have h1 : Nat.log 3 (B₀ ^ 2) ≤ Nat.log 2 (B₀ ^ 2) :=
    Nat.log_anti_left (by norm_num) (by norm_num)
  have h2 : Nat.log 2 (B₀ ^ 2) < (B₀ ^ 2).size := by
    have hp := Nat.pow_log_le_self 2 (show B₀ ^ 2 ≠ 0 by positivity)
    have hs := Nat.lt_size_self (B₀ ^ 2)
    by_contra h; push Not at h
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    omega
  have h3 : (B₀ ^ 2).size ≤ 2 * B₀.size := by
    rw [Nat.size_le]
    have := Nat.lt_size_self B₀
    calc B₀ ^ 2 < (2 ^ B₀.size) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
      _ = 2 ^ (2 * B₀.size) := by rw [← pow_mul, mul_comm]
  have h4 : 1 ≤ B₀.size := by
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]; omega
  unfold lg
  omega

/-- `‖w₁‖², ‖w₂‖² ≤ (lgB0 w₁ w₂)²` (`B₀` bounds both input norms). -/
theorem nsq_le_lgB0 (w₁ w₂ : ℤ × ℤ) :
    nsq w₁ ≤ ((lgB0 w₁ w₂ ^ 2 : ℕ) : ℤ) ∧ nsq w₂ ≤ ((lgB0 w₁ w₂ ^ 2 : ℕ) : ℤ) := by
  have key : ∀ n : ℕ, n ≤ (max 2 (Nat.sqrt n + 1)) ^ 2 := fun n => by
    have h := Nat.lt_succ_sqrt' n
    have : (Nat.sqrt n + 1) ^ 2 ≤ (max 2 (Nat.sqrt n + 1)) ^ 2 :=
      Nat.pow_le_pow_left (le_max_right _ _) 2
    nlinarith
  have h0 := nsq_nonneg w₁
  have h0' := nsq_nonneg w₂
  have m1 : (nsq w₁).toNat ≤ max (nsq w₁).toNat (nsq w₂).toNat := le_max_left _ _
  have m2 : (nsq w₂).toNat ≤ max (nsq w₁).toNat (nsq w₂).toNat := le_max_right _ _
  have k := key (max (nsq w₁).toNat (nsq w₂).toNat)
  unfold lgB0
  constructor <;> omega

/-- **Lagrange–Gauss runs in time `O((ln B₀)³)`** (Proposition 2.3(1), PDF pp. 9, 50): at most
`4C (lg B₀)³` on every coin sequence, `B₀ = lgB0 w₁ w₂` the bound on the input norms. -/
theorem time_lgC_le [StatedStepCosts prim.C] (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).time ω ≤ ((4 * prim.C) * lg (lgB0 w₁ w₂) ^ 3 : ℕ) := by
  have hB : 2 ≤ lgB0 w₁ w₂ := le_max_left _ _
  have hb := nsq_le_lgB0 w₁ w₂
  have hlog := log3_sq_le (lgB0 w₁ w₂) hB
  have hfin : (2 + Nat.log 3 (lgB0 w₁ w₂ ^ 2)) * (prim.C * lg (lgB0 w₁ w₂) ^ 2) ≤
      (4 * prim.C) * lg (lgB0 w₁ w₂) ^ 3 := by
    calc (2 + Nat.log 3 (lgB0 w₁ w₂ ^ 2)) * (prim.C * lg (lgB0 w₁ w₂) ^ 2)
        ≤ (4 * lg (lgB0 w₁ w₂)) * (prim.C * lg (lgB0 w₁ w₂) ^ 2) := Nat.mul_le_mul_right _ hlog
      _ = (4 * prim.C) * lg (lgB0 w₁ w₂) ^ 3 := by ring
  unfold lgC
  split_ifs
  · exact (prim.time_lgAuxC_le _ _ ω w₁ w₂ _ hb.1).trans (by exact_mod_cast hfin)
  · exact (prim.time_lgAuxC_le _ _ ω w₂ w₁ _ hb.2).trans (by exact_mod_cast hfin)

/-- **Step 3(b)'s Lagrange–Gauss runs in time `O((ln B₀)³)`**, `B₀` the bound on `‖(N, 0)‖`,
`‖(z, 1)‖` (the sign normalisation is free). -/
theorem time_lgOutC_le [StatedStepCosts prim.C] (N z : ℤ) (ω : ℕ → Bool) :
    (prim.lgOutC N z).time ω ≤ ((4 * prim.C) * lg (lgB0 (N, 0) (z, 1)) ^ 3 : ℕ) := by
  have h := prim.time_lgC_le (N, 0) (z, 1) (evens ω)
  simp only [lgOutC, Comp.time, Comp.bind_eq, Comp.bindRest] at h ⊢
  rcases hc : prim.lgC (N, 0) (z, 1) (evens ω) with _ | ⟨x, k⟩
  · rw [hc] at h
    simp only [Option.elim_none, top_le_iff] at h
    exact absurd h (by exact_mod_cast ENat.natCast_ne_top _)
  · rw [hc] at h; simpa [Comp.pure] using h

end Primitives

/-! ### The derived class `O(ln B₀)` for space (proof of Proposition 2.3(1), PDF p. 50)

"All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations and
`O(ln B₀)` space, giving total time `O((ln B₀)³)` and space `O(ln B₀)`." The loop overwrites its
state (`Comp.iterate`), so its space is the largest pass's space plus the state it reads
(`Comp.space_iterate_le`). `nsq_sizeReduce_le` is "all vectors remain bounded in norm by `B₀`"
(each step's `w₂′` is no longer than `w₂`); `bits_le_of_nsq_le` turns a norm bound `B` into
`2 lg B + 2` stored bits; `space_lgC_le` is the total: space `≤ (C + 13) · lg B₀`. -/

/-- A size reduction does not lengthen `w₂`: `‖w₂ − k w₁‖ ≤ ‖w₂‖` for the rounding `k`. -/
theorem nsq_sizeReduce_le (w₁ w₂ : ℤ × ℤ) : nsq (sizeReduce w₁ w₂) ≤ nsq w₂ := by
  by_cases hw : w₁ = 0
  · subst hw; simp [sizeReduce]
  have hq : 0 < nsq w₁ := lt_of_le_of_ne (nsq_nonneg _) (fun h => hw (nsq_eq_zero.1 h.symm))
  have hspec := abs_le.1 (roundDiv_spec (ip w₁ w₂) (nsq w₁) hq)
  have hexp : nsq (sizeReduce w₁ w₂) = nsq w₂ - 2 * roundDiv (ip w₁ w₂) (nsq w₁) * ip w₁ w₂ +
      roundDiv (ip w₁ w₂) (nsq w₁) ^ 2 * nsq w₁ := by
    simp only [sizeReduce, nsq, ip, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [hexp]
  set k := roundDiv (ip w₁ w₂) (nsq w₁)
  rcases lt_trichotomy k 0 with hk | hk | hk
  · nlinarith [mul_le_mul_of_nonpos_left hspec.2 hk.le,
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hk.le (show k + 1 ≤ 0 by omega)) hq.le]
  · rw [hk]; simp
  · nlinarith [mul_le_mul_of_nonneg_left hspec.1 hk.le,
      mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ k - 1 by omega) hk.le) hq.le]

/-- A vector of norm `≤ B` is stored in `≤ 2 lg B + 2` bits. -/
theorem bits_le_of_nsq_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) :
    Sized.bits w ≤ 2 * lg B + 2 := by
  have key : ∀ a : ℤ, a ^ 2 ≤ (B : ℤ) ^ 2 → a.natAbs.size ≤ lg B := by
    intro a ha
    have h1 : a.natAbs ≤ B := by
      have h2 : (a.natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 := by rw [Int.natAbs_sq]; exact ha
      have h3 : a.natAbs ^ 2 ≤ B ^ 2 := by exact_mod_cast h2
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3
    exact (Nat.size_le_size h1).trans (le_max_right _ _)
  have h1 := key w.1 (by unfold nsq at h; nlinarith [sq_nonneg w.2])
  have h2 := key w.2 (by unfold nsq at h; nlinarith [sq_nonneg w.1])
  show (w.1.natAbs.size + 1) + (w.2.natAbs.size + 1) ≤ 2 * lg B + 2
  omega

/-- The loop's invariant: both vectors have norm `≤ B₀`. -/
def LgInv (B₀ : ℕ) (s : LgState) : Prop := nsq s.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq s.2.1 ≤ (B₀ : ℤ) ^ 2

/-- "All vectors remain bounded in norm by `B₀`" (PDF p. 50). -/
theorem lgPassV_inv {B₀ : ℕ} {s : LgState} (hs : LgInv B₀ s) : LgInv B₀ (lgPassV s) := by
  have hv : nsq (sizeReduce s.1 s.2.1) ≤ (B₀ : ℤ) ^ 2 := (nsq_sizeReduce_le _ _).trans hs.2
  unfold lgPassV lgNext
  obtain ⟨h1, h2⟩ := hs
  split_ifs <;> simp_all [LgInv]

namespace Primitives

variable (prim : Primitives)

/-- One pass, with the state it reads, runs in space `≤ (C + 13) lg B₀`. -/
theorem space_lgPassC_le [StatedStepCosts prim.C] (B₀ : ℕ) {s : LgState} (hs : LgInv B₀ s)
    (ω : ℕ → Bool) :
    (Sized.bits s : ℕ∞) + (prim.lgPassC B₀ () s).space ω ≤ ((prim.C + 13) * lg B₀ : ℕ) := by
  obtain ⟨w₁, w₂, b⟩ := s
  have hl : 1 ≤ lg B₀ := le_max_left _ _
  have hb1 : Sized.bits w₁ ≤ 2 * lg B₀ + 2 := bits_le_of_nsq_le hs.1
  have hb2 : Sized.bits w₂ ≤ 2 * lg B₀ + 2 := bits_le_of_nsq_le hs.2
  have hbs : Sized.bits ((w₁, w₂, b) : LgState) = Sized.bits w₁ + (Sized.bits w₂ + 1) := rfl
  have hsplit : (prim.C + 13) * lg B₀ = prim.C * lg B₀ + 13 * lg B₀ := by ring
  rw [hbs, hsplit]
  by_cases hstop : b = true ∨ w₁ = 0
  · simp only [Comp.space, prim.lgPassC_stop B₀ (s := (w₁, w₂, b)) hstop ω, Option.elim_some,
      add_zero]
    exact_mod_cast (by omega : Sized.bits w₁ + (Sized.bits w₂ + 1) ≤
      prim.C * lg B₀ + 13 * lg B₀)
  · push Not at hstop
    obtain ⟨hb, hw⟩ := hstop
    simp only [Bool.not_eq_true] at hb
    subst hb
    have hv : Sized.bits (sizeReduce w₁ w₂) ≤ 2 * lg B₀ + 2 :=
      bits_le_of_nsq_le ((nsq_sizeReduce_le w₁ w₂).trans hs.2)
    simp only [Comp.space, prim.lgPassC_go B₀ hw w₂ ω, Option.elim_some]
    have hsp := (StatedStepCosts.lgStep (C := prim.C) B₀).space_le
    calc ((Sized.bits w₁ + (Sized.bits w₂ + 1) : ℕ) : ℕ∞) +
          max (((StatedStepCosts.lgStep (C := prim.C) B₀).space : ℕ) : ℕ∞)
            ((Sized.bits (sizeReduce w₁ w₂) : ℕ) : ℕ∞)
        ≤ ((Sized.bits w₁ + (Sized.bits w₂ + 1) : ℕ) : ℕ∞) +
            ((prim.C * lg B₀ + (2 * lg B₀ + 2) : ℕ) : ℕ∞) := by
          gcongr
          exact max_le (by exact_mod_cast hsp.trans (Nat.le_add_right _ _))
            (by exact_mod_cast hv.trans (Nat.le_add_left _ _))
      _ ≤ ((prim.C * lg B₀ + 13 * lg B₀ : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : Sized.bits w₁ + (Sized.bits w₂ + 1) +
            (prim.C * lg B₀ + (2 * lg B₀ + 2)) ≤ prim.C * lg B₀ + 13 * lg B₀)

/-- The loop's results satisfy the invariant. -/
theorem out_lgAuxC_inv [StatedStepCosts prim.C] (B₀ fuel : ℕ) {w₁ w₂ : ℤ × ℤ}
    (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) (x : (ℤ × ℤ) × (ℤ × ℤ))
    (hx : (prim.lgAuxC B₀ fuel w₁ w₂).out ω = some x) :
    nsq x.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq x.2 ≤ (B₀ : ℤ) ^ 2 := by
  rw [lgAuxC, Comp.out_bind] at hx
  obtain ⟨s, hs, hx⟩ := Option.bind_eq_some_iff.1 hx
  have hI := Comp.out_iterate_inv (prim.lgPassC B₀) (LgInv B₀)
    (fun _ s hs ω s' h => by
      rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs) _ _ ⟨h₁, h₂⟩ _ s hs
  cases hx
  exact hI

/-- **The Lagrange–Gauss loop runs in space `O(ln B₀)`** (PDF p. 50): `≤ (C + 13) lg B₀` when
both input vectors have norm `≤ B₀`. -/
theorem space_lgAuxC_le [StatedStepCosts prim.C] (B₀ fuel : ℕ) {w₁ w₂ : ℤ × ℤ}
    (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.lgAuxC B₀ fuel w₁ w₂).space ω ≤ ((prim.C + 13) * lg B₀ : ℕ) := by
  have hl : 1 ≤ lg B₀ := le_max_left _ _
  refine Comp.space_bind_le (fun ω' => Comp.space_iterate_le (prim.lgPassC B₀) (LgInv B₀) _
    (fun _ s hs ω s' h => by rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs)
    (fun _ s hs ω => prim.space_lgPassC_le B₀ hs ω) _ _ ⟨h₁, h₂⟩ ω') (fun ω' x hx ω'' => ?_) ω
  have hI := Comp.out_iterate_inv (prim.lgPassC B₀) (LgInv B₀)
    (fun _ s hs ω s' h => by
      rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs) _ _ ⟨h₁, h₂⟩ _ x hx
  have hb1 := bits_le_of_nsq_le hI.1
  have hb2 := bits_le_of_nsq_le hI.2
  have hbs : Sized.bits x = Sized.bits x.1 + (Sized.bits x.2.1 + 1) := rfl
  have hsplit : (prim.C + 13) * lg B₀ = prim.C * lg B₀ + 13 * lg B₀ := by ring
  simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
  rw [hbs, hsplit]
  exact_mod_cast (by omega : Sized.bits x.1 + (Sized.bits x.2.1 + 1) ≤
    prim.C * lg B₀ + 13 * lg B₀)

/-- **Lagrange–Gauss runs in space `O(ln B₀)`** (Proposition 2.3(1), PDF pp. 9, 50): at most
`(C + 13) lg B₀` on every coin sequence, `B₀ = lgB0 w₁ w₂` the bound on the input norms. -/
theorem space_lgC_le [StatedStepCosts prim.C] (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).space ω ≤ ((prim.C + 13) * lg (lgB0 w₁ w₂) : ℕ) := by
  have hb := nsq_le_lgB0 w₁ w₂
  push_cast at hb
  unfold lgC
  split_ifs
  · exact prim.space_lgAuxC_le _ _ hb.1 hb.2 ω
  · exact prim.space_lgAuxC_le _ _ hb.2 hb.1 ω

/-- **Step 3(b)'s Lagrange–Gauss runs in space `O(ln B₀)`**: `≤ (C + 13) lg B₀`, `B₀` the bound
on `‖(N, 0)‖`, `‖(z, 1)‖` (the sign normalisation is free). -/
theorem space_lgOutC_le [StatedStepCosts prim.C] (N z : ℤ) (ω : ℕ → Bool) :
    (prim.lgOutC N z).space ω ≤ ((prim.C + 13) * lg (lgB0 (N, 0) (z, 1)) : ℕ) := by
  set B₀ := lgB0 (N, 0) (z, 1)
  have hl : 1 ≤ lg B₀ := le_max_left _ _
  have hb := nsq_le_lgB0 (N, 0) (z, 1)
  push_cast at hb
  refine Comp.space_bind_le (fun ω' => prim.space_lgC_le _ _ ω') (fun ω' x hx ω'' => ?_) ω
  have hI : nsq x.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq x.2 ≤ (B₀ : ℤ) ^ 2 := by
    unfold lgC at hx
    split_ifs at hx
    · exact prim.out_lgAuxC_inv _ _ hb.1 hb.2 ω' x hx
    · exact prim.out_lgAuxC_inv _ _ hb.2 hb.1 ω' x hx
  have hb1 := bits_le_of_nsq_le hI.1
  have hb2 := bits_le_of_nsq_le hI.2
  have hbs : Sized.bits x = Sized.bits x.1 + Sized.bits x.2 := rfl
  have hsplit : (prim.C + 13) * lg B₀ = prim.C * lg B₀ + 13 * lg B₀ := by ring
  simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
  rw [hbs, hsplit]
  exact_mod_cast (by omega : Sized.bits x.1 + Sized.bits x.2 ≤ prim.C * lg B₀ + 13 * lg B₀)

end Primitives


/-! ### The non-skewness reduction of Lemma 3.6(2) (proof, PDF p. 25)

"Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` to obtain a reduced basis
`(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space": for `r < q ≤ N` the input
norms are `≤ q + 1` (`lgB0_basis_le`), so Proposition 2.3(1)'s `O((ln B₀)³)` and `O(ln B₀)`
(`time_lgC_le`, `space_lgC_le`) give `≤ 32 C (lg N)³` time and `≤ 2(C + 13) lg N` space. -/

/-- `B₀` for the basis `(q, 0), (r, 1)` with `r < q`: at most `q + 1`. -/
theorem lgB0_basis_le {q r : ℕ} (hr : r < q) : lgB0 ((q : ℤ), 0) ((r : ℤ), 1) ≤ q + 1 := by
  have h1 : (nsq ((q : ℤ), 0)).toNat = q ^ 2 := by
    simp only [nsq]; rw [show ((q : ℤ) ^ 2 + 0 ^ 2) = ((q ^ 2 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have h2 : (nsq ((r : ℤ), 1)).toNat = r ^ 2 + 1 := by
    simp only [nsq]; rw [show ((r : ℤ) ^ 2 + 1 ^ 2) = ((r ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have h3 : r ^ 2 + 1 ≤ q ^ 2 := by nlinarith
  unfold lgB0
  rw [h1, h2, max_eq_left h3, Nat.sqrt_eq']
  omega

/-- `lg B₀ ≤ 2 lg N` for that basis, `r < q ≤ N`, `N ≥ 2`. -/
theorem lg_lgB0_basis_le {q r N : ℕ} (hr : r < q) (hq : q ≤ N) (hN : 2 ≤ N) :
    lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ≤ 2 * lg N :=
  (lg_mono ((lgB0_basis_le hr).trans (show q + 1 ≤ N ^ 2 by nlinarith))).trans (lg_sq_le N)

namespace Primitives

variable (prim : Primitives)

/-- **The reduced basis of Lemma 3.6(2) in `O((ln N)³)` time** (proof, PDF p. 25):
`≤ 32 C (lg N)³` for `r < q ≤ N`. -/
theorem time_lgC_basis_le [StatedStepCosts prim.C] {q r N : ℕ} (hr : r < q) (hq : q ≤ N)
    (hN : 2 ≤ N) (ω : ℕ → Bool) :
    (prim.lgC ((q : ℤ), 0) ((r : ℤ), 1)).time ω ≤ ((32 * prim.C) * lg N ^ 3 : ℕ) := by
  refine (prim.time_lgC_le _ _ ω).trans ?_
  have h := lg_lgB0_basis_le hr hq hN
  have : (4 * prim.C) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ^ 3 ≤ (32 * prim.C) * lg N ^ 3 :=
    calc (4 * prim.C) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ^ 3
        ≤ (4 * prim.C) * (2 * lg N) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
      _ = (32 * prim.C) * lg N ^ 3 := by ring
  exact_mod_cast this

/-- **The reduced basis of Lemma 3.6(2) in `O(ln N)` space** (proof, PDF p. 25):
`≤ 2(C + 13) lg N` for `r < q ≤ N`. -/
theorem space_lgC_basis_le [StatedStepCosts prim.C] {q r N : ℕ} (hr : r < q) (hq : q ≤ N)
    (hN : 2 ≤ N) (ω : ℕ → Bool) :
    (prim.lgC ((q : ℤ), 0) ((r : ℤ), 1)).space ω ≤ ((2 * (prim.C + 13)) * lg N : ℕ) := by
  refine (prim.space_lgC_le _ _ ω).trans ?_
  have h := lg_lgB0_basis_le hr hq hN
  have : (prim.C + 13) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ≤ (2 * (prim.C + 13)) * lg N :=
    calc (prim.C + 13) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1))
        ≤ (prim.C + 13) * (2 * lg N) := Nat.mul_le_mul_left _ h
      _ = (2 * (prim.C + 13)) * lg N := by ring
  exact_mod_cast this

end Primitives

end IntegerFactorization
