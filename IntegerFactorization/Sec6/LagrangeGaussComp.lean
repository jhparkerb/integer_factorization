module

public import IntegerFactorization.Prop23Lattice
public import IntegerFactorization.Elementary
public import IntegerFactorization.PrimSteps
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Lagrange–Gauss reduction as a computation (Proposition 2.3(1), PDF pp. 9, 50)

Definition 6.1, Step 3(b) (PDF p. 45): "Run Lagrange–Gauss reduction (Proposition 2.3(1)) on
`L_{w_m}` … to find a shortest nonzero vector `(x₁, y₁)` with `x₁ > 0`."

**Cost.** Proof of Proposition 2.3(1) (PDF p. 50): "Order the input basis so `‖w₁‖₂ ≤ ‖w₂‖₂`, and
repeat: set `k := ⌊⟨w₁, w₂⟩/‖w₁‖₂² + ½⌋ ∈ ℤ` and `w₂′ := w₂ − k w₁` … If `‖w₂′‖₂ ≥ ‖w₁‖₂`, halt
and return `(w₁, w₂′)`; otherwise swap `(w₁, w₂) ← (w₂′, w₁)` and continue. … All vectors remain
bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations and `O(ln B₀)` space,
giving total time `O((ln B₀)³)` and space `O(ln B₀)`." Each step is computed by §2.1 arithmetic
(`lgStepC`): `‖w₁‖₂²` (`nsqC`: two `mul`, one `add`), `⟨w₁, w₂⟩` (`ipC`: two `mul`, one `add`),
`k = ⌊(2⟨w₁, w₂⟩ + ‖w₁‖₂²)/(2‖w₁‖₂²)⌋` (`roundDivC`: two `mul`, one `add`, one `divmod`),
`w₂′ = w₂ − k w₁` (`subSmulC`: two `mul`, two subtractions) and `‖w₂′‖₂²` (`nsqC`) for the halting
test. With both vectors of norm `≤ B₀` every operand is below `8B₀³`, so a step takes time
`≤ 188 C (lg B₀)²` and space `≤ 4C lg B₀ + 7(4 lg B₀ + 1)` (`detB_lgStepC`; `C` the constant of
`Primitives`, logarithms as bit lengths `lg`), where `B₀ ≥ 2` bounds both input norms
(Proposition 2.3(1), PDF p. 9: "`max(‖w₁‖₂, ‖w₂‖₂) ≤ B₀` (`B₀ ≥ 2`)"; here `lgB0`, the least such
integer of the form `max 2 (⌊√·⌋ + 1)`). The initial ordering "Order the input basis so
`‖w₁‖₂ ≤ ‖w₂‖₂`" computes the two squared norms by `nsqC`; the comparisons, the halting and zero
tests, the swap and the sign normalisation `x₁ > 0` of Step 3(b) are not charged: the paper
charges them nowhere (PDF pp. 45, 50; `docs/costs.md` §A).

The loop's values are the repository's `lagrangeGauss` (`Prop23Lattice.lean`, correctness
`lagrangeGauss_spec`): `out_lgAuxC`, `out_lgOutC`. Proposition 2.3(1) in the paper's form, the
algorithm with its cost and the properties of every reduced basis, is `prop_2_3_1`.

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

/-- The squared norm `‖w‖₂² = w₁² + w₂²` by §2.1 arithmetic: two `mul`, one `add`. -/
noncomputable def nsqC (w : ℤ × ℤ) : Comp ℤ :=
  (prim.mul w.1 w.1).run >>=ᶜ fun a => (prim.mul w.2 w.2).run >>=ᶜ fun b => (prim.add a b).run

/-- The inner product `⟨v, w⟩₂ = v₁w₁ + v₂w₂` by §2.1 arithmetic: two `mul`, one `add`. -/
noncomputable def ipC (v w : ℤ × ℤ) : Comp ℤ :=
  (prim.mul v.1 w.1).run >>=ᶜ fun a => (prim.mul v.2 w.2).run >>=ᶜ fun b => (prim.add a b).run

/-- The rounding `k = ⌊p/q + ½⌋ = ⌊(2p + q)/(2q)⌋` (`roundDiv`) by §2.1 arithmetic: `2p` (`mul`),
`2p + q` (`add`), `2q` (`mul`), the quotient (`divC`, the §2.1 `divmod`; `q = 0` gives `0`, as
`roundDiv` does). -/
noncomputable def roundDivC (p q : ℤ) : Comp ℤ :=
  (prim.mul 2 p).run >>=ᶜ fun a => (prim.add a q).run >>=ᶜ fun s =>
  (prim.mul 2 q).run >>=ᶜ fun d => prim.divC s d >>=ᶜ fun r => Comp.pure r.1

/-- `w₂ − k w₁` by §2.1 arithmetic: two `mul`, two subtractions (`subC`). -/
noncomputable def subSmulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  (prim.mul k w₁.1).run >>=ᶜ fun a => (prim.mul k w₁.2).run >>=ᶜ fun b =>
  prim.subC w₂.1 a >>=ᶜ fun x => prim.subC w₂.2 b >>=ᶜ fun y => Comp.pure (x, y)

/-- **One Lagrange–Gauss step** (PDF p. 50: "set `k := ⌊⟨w₁, w₂⟩/‖w₁‖₂² + ½⌋ ∈ ℤ` and
`w₂′ := w₂ − k w₁`"), by §2.1 arithmetic: `‖w₁‖₂²` (`nsqC`), `⟨w₁, w₂⟩` (`ipC`), `k`
(`roundDivC`), `w₂′` (`subSmulC`), and `‖w₂′‖₂²` (`nsqC`) for the halting test
"`‖w₂′‖₂ ≥ ‖w₁‖₂`". It returns `(w₂′, ‖w₁‖₂², ‖w₂′‖₂²)`. Its cost, the paper's "each step takes
`O((ln B₀)²)` bit operations and `O(ln B₀)` space", is `detB_lgStepC`. -/
noncomputable def lgStepC (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × ℤ × ℤ) :=
  prim.nsqC w₁ >>=ᶜ fun n₁ => prim.ipC w₁ w₂ >>=ᶜ fun p => prim.roundDivC p n₁ >>=ᶜ fun k =>
  prim.subSmulC k w₁ w₂ >>=ᶜ fun w₂' => prim.nsqC w₂' >>=ᶜ fun n₂ => Comp.pure (w₂', n₁, n₂)

/-- **One pass of the Lagrange–Gauss loop** (PDF p. 50): from `(w₁, w₂)`, one step gives
`w₂′ = w₂ − k w₁` with the squared norms of `w₁` and `w₂′`; "If `‖w₂′‖₂ ≥ ‖w₁‖₂`, halt and return
`(w₁, w₂′)`; otherwise swap `(w₁, w₂) ← (w₂′, w₁)` and continue" (and halt at `(w₁, w₂′)` when
`w₂′ = 0`, a dependent input; halt at once when `w₁ = 0`: branches the paper's loop does not
have, never taken on a basis, `lgPassC_basis`). A halted state is kept. -/
@[glue_allow instDecidableEqProd rTest]
noncomputable def lgPassC (_ : Unit) (s : LgState) : Comp LgState :=
  if s.2.2 then Comp.pure s else
  if s.1 = 0 then Comp.pure (s.1, s.2.1, true) else
  prim.lgStepC s.1 s.2.1 >>=ᶜ fun r =>
    if r.2.1 ≤ r.2.2 then Comp.pure (s.1, r.1, true) else
    if r.1 = 0 then Comp.pure (s.1, r.1, true) else Comp.pure (r.1, s.1, false)

/-- The Lagrange–Gauss loop from an ordered pair `(w₁, w₂)` (PDF p. 50): at most `fuel` passes of
`lgPassC` in the overwrite loop, then the final pair is read off the state. -/
noncomputable def lgAuxC (fuel : ℕ) (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  Comp.iterate prim.lgPassC (List.replicate fuel ()) (w₁, w₂, false) >>=ᶜ fun s =>
    Comp.pure (s.1, s.2.1)

/-- Lagrange–Gauss on a basis `(w₁, w₂)`: "Order the input basis so `‖w₁‖₂ ≤ ‖w₂‖₂`" (PDF p. 50)
from the squared norms `nsqC w₁`, `nsqC w₂`, then loop (with the loop bound
`‖w₁‖² + ‖w₂‖² + 1` on the number of passes). -/
@[glue_allow HAdd.hAdd@Nat rFuel]
noncomputable def lgC (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  prim.nsqC w₁ >>=ᶜ fun n₁ => prim.nsqC w₂ >>=ᶜ fun n₂ =>
  if n₁ ≤ n₂ then prim.lgAuxC (n₁.toNat + n₂.toNat + 1) w₁ w₂
  else prim.lgAuxC (n₁.toNat + n₂.toNat + 1) w₂ w₁

/-- Step 3(b)'s blind smoothing: a shortest nonzero vector of `L_z = {(x, y) : x ≡ z y (mod N)}`
from the basis `(N, 0), (z, 1)`, with sign flipped if its first coordinate is negative. -/
@[glue_allow Neg.neg@Prod rNeg]
noncomputable def lgOutC (N z : ℤ) : Comp (ℤ × ℤ) :=
  prim.lgC (N, 0) (z, 1) >>=ᶜ fun r => Comp.pure (if r.1.1 < 0 then -r.1 else r.1)

/-! ### Values -/

theorem out_pure {α : Type} (a : α) (ω : ℕ → Bool) : (Comp.pure a).out ω = some a := rfl

theorem out_nsqC (w : ℤ × ℤ) (ω : ℕ → Bool) : (prim.nsqC w).out ω = some (nsq w) := by
  simp only [nsqC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  unfold nsq
  congr 1
  ring

theorem out_ipC (v w : ℤ × ℤ) (ω : ℕ → Bool) : (prim.ipC v w).out ω = some (ip v w) := by
  simp only [ipC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  rfl

theorem out_roundDivC (p q : ℤ) (ω : ℕ → Bool) :
    (prim.roundDivC p q).out ω = some (roundDiv p q) := by
  simp only [roundDivC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_divC]
  rfl

theorem out_subSmulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.subSmulC k w₁ w₂).out ω = some (w₂ - k • w₁) := by
  simp only [subSmulC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_subC]
  rfl

/-- One step returns `(w₂ − k w₁, ‖w₁‖², ‖w₂ − k w₁‖²)`, `w₂ − k w₁ = sizeReduce w₁ w₂`. -/
theorem out_lgStepC (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgStepC w₁ w₂).out ω =
      some (sizeReduce w₁ w₂, nsq w₁, nsq (sizeReduce w₁ w₂)) := by
  simp only [lgStepC, Comp.out_bind, out_nsqC, out_ipC, out_roundDivC, out_subSmulC,
    Option.bind_some]
  rfl

/-- A halted state is kept by the remaining passes. -/
theorem out_iterate_lgPassC_done {s : LgState} (hs : s.2.2 = true) :
    ∀ (fuel : ℕ) (ω : ℕ → Bool),
      (Comp.iterate prim.lgPassC (List.replicate fuel ()) s).out ω = some s
  | 0, _ => rfl
  | fuel + 1, ω => by
    have hp : prim.lgPassC () s = Comp.pure s := by simp [lgPassC, hs]
    rw [List.replicate_succ, Comp.out_iterate_cons, hp]
    exact out_iterate_lgPassC_done hs fuel (odds ω)

/-- The loop's state ends at `lagrangeGaussAux` (halted) when the bound exceeds `‖w₁‖²`. -/
theorem out_iterate_lgPassC : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (nsq w₁).toNat < fuel →
    ∀ ω, (Comp.iterate prim.lgPassC (List.replicate fuel ()) (w₁, w₂, false)).out ω =
      some ((lagrangeGaussAux w₁ w₂).1, (lagrangeGaussAux w₁ w₂).2, true)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, w₁, w₂, h, ω => by
    rw [List.replicate_succ, Comp.out_iterate_cons, lagrangeGaussAux.eq_1]
    by_cases hw : w₁ = 0
    · simp only [lgPassC, hw, Bool.false_eq_true, ite_false, ite_true, out_pure,
        Option.bind_some, dite_true]
      exact prim.out_iterate_lgPassC_done rfl fuel _
    · simp only [lgPassC, hw, Bool.false_eq_true, ite_false, dite_false, Comp.out_bind,
        out_lgStepC, Option.bind_some]
      by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
      · simp only [h1, ite_true, dite_true, out_pure, Option.bind_some]
        exact prim.out_iterate_lgPassC_done rfl fuel _
      · by_cases h2 : sizeReduce w₁ w₂ = 0
        · rw [ite_eq_right h1, ite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
          exact prim.out_iterate_lgPassC_done rfl fuel _
        · simp only [h1, h2, ite_false, dite_false, out_pure, Option.bind_some]
          apply out_iterate_lgPassC fuel
          have := nsq_nonneg (sizeReduce w₁ w₂)
          omega

/-- The loop computes `lagrangeGaussAux` when the bound exceeds `‖w₁‖²`. -/
theorem out_lgAuxC (fuel : ℕ) (w₁ w₂ : ℤ × ℤ) (h : (nsq w₁).toNat < fuel)
    (ω : ℕ → Bool) : (prim.lgAuxC fuel w₁ w₂).out ω = some (lagrangeGaussAux w₁ w₂) := by
  rw [lgAuxC, Comp.out_bind, prim.out_iterate_lgPassC fuel w₁ w₂ h, Option.bind_some]
  rfl

theorem out_lgC (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).out ω = some (lagrangeGauss w₁ w₂) := by
  simp only [lgC, Comp.out_bind, out_nsqC, Option.bind_some]
  unfold lagrangeGauss
  by_cases h : nsq w₁ ≤ nsq w₂
  · simp only [h, ite_true]
    exact prim.out_lgAuxC _ _ _ (by omega) _
  · simp only [h, ite_false]
    exact prim.out_lgAuxC _ _ _ (by omega) _

/-- **Step 3(b)'s Lagrange–Gauss returns `lgOut N z`** (Proposition 2.3(1)). -/
theorem out_lgOutC (N z : ℤ) (ω : ℕ → Bool) : (prim.lgOutC N z).out ω = some (lgOut N z) := by
  simp only [lgOutC, Comp.out_bind, out_lgC, Option.bind_some, lgOut]
  rfl

/-! ### Measurability and returning a value (no coins are read) -/

theorem meas_nsqC (w : ℤ × ℤ) : (prim.nsqC w).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    DetCost.meas_run _

theorem meas_ipC (v w : ℤ × ℤ) : (prim.ipC v w).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    DetCost.meas_run _

theorem meas_roundDivC (p q : ℤ) : (prim.roundDivC p q).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_bind (prim.ok_divC _ _).1 fun _ => Comp.meas_pure _

theorem meas_subSmulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) : (prim.subSmulC k w₁ w₂).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (prim.meas_subC _ _) fun _ => Comp.meas_bind (prim.meas_subC _ _) fun _ =>
      Comp.meas_pure _

theorem meas_lgStepC (w₁ w₂ : ℤ × ℤ) : (prim.lgStepC w₁ w₂).Meas :=
  Comp.meas_bind (prim.meas_nsqC _) fun _ => Comp.meas_bind (prim.meas_ipC _ _) fun _ =>
    Comp.meas_bind (prim.meas_roundDivC _ _) fun _ =>
      Comp.meas_bind (prim.meas_subSmulC _ _ _) fun _ =>
        Comp.meas_bind (prim.meas_nsqC _) fun _ => Comp.meas_pure _

theorem meas_lgPassC (u : Unit) (s : LgState) : (prim.lgPassC u s).Meas := by
  unfold lgPassC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _
  · refine Comp.meas_bind (prim.meas_lgStepC _ _) fun r => ?_
    split_ifs
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _

theorem meas_lgAuxC (fuel : ℕ) (w₁ w₂ : ℤ × ℤ) : (prim.lgAuxC fuel w₁ w₂).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ prim.meas_lgPassC _ _) fun _ => Comp.meas_pure _

theorem meas_lgC (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).Meas := by
  unfold lgC
  refine Comp.meas_bind (prim.meas_nsqC _) fun _ => Comp.meas_bind (prim.meas_nsqC _) fun _ => ?_
  split_ifs
  · exact prim.meas_lgAuxC _ _ _
  · exact prim.meas_lgAuxC _ _ _

theorem meas_lgOutC (N z : ℤ) : (prim.lgOutC N z).Meas :=
  Comp.meas_bind (prim.meas_lgC _ _) fun _ => Comp.meas_pure _

theorem ok_ipC (v w : ℤ × ℤ) : (prim.ipC v w).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    DetCost.ok_run _

theorem ok_nsqC (w : ℤ × ℤ) : (prim.nsqC w).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    DetCost.ok_run _

theorem ok_lgC (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).Ok :=
  ⟨prim.meas_lgC w₁ w₂, Comp.returns_of_out (prim.out_lgC w₁ w₂)⟩

theorem returns_lgOutC (N z : ℤ) : (prim.lgOutC N z).Returns := by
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

`lg_shrink` is the first two sentences; `nsq_sizeReduce_le` is "all vectors remain bounded in
norm by `B₀`" (each step's `w₂′` is no longer than `w₂`); `detB_lgStepC` is "each step takes
`O((ln B₀)²)` bit operations and `O(ln B₀)` space": with every operand below `8B₀³` each §2.1
operation takes time `≤ 16C (lg B₀)²` (`detB_prim_cube`), so a step takes `≤ 188C (lg B₀)²`;
`time_lgAuxC_le` is the iteration cap times the per-step time; `time_lgC_le` the total with the two
squared norms of the ordering (`nsqC`, `≤ 6C (lg B₀)²` each): time
`≤ 752C · (lg B₀)³ + 12C · (lg B₀)²`.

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

/-- A size reduction does not lengthen `w₂`: `‖w₂ − k w₁‖ ≤ ‖w₂‖` for the rounding `k` ("All
vectors remain bounded in norm by `B₀`", PDF p. 50). -/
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

/-- A coordinate of a vector of norm `≤ B` is at most `B` in absolute value. -/
theorem natAbs_coord_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) :
    w.1.natAbs ≤ B ∧ w.2.natAbs ≤ B := by
  have key : ∀ a : ℤ, a ^ 2 ≤ (B : ℤ) ^ 2 → a.natAbs ≤ B := fun a ha => by
    have h2 : (a.natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 := by rw [Int.natAbs_sq]; exact ha
    have h3 : a.natAbs ^ 2 ≤ B ^ 2 := by exact_mod_cast h2
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3
  exact ⟨key w.1 (by unfold nsq at h; nlinarith [sq_nonneg w.2]),
    key w.2 (by unfold nsq at h; nlinarith [sq_nonneg w.1])⟩

/-- `8B³ < 2^{4 lg B}`: an integer of absolute value `≤ 8B³` has at most `4 lg B` bits. -/
theorem eight_mul_cube_lt (B : ℕ) : 8 * B ^ 3 < 2 ^ (4 * lg B) := by
  have hB : B + 1 ≤ 2 ^ lg B :=
    (Nat.lt_size_self B).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have h1 : 8 * B ^ 3 < (B + 1) ^ 4 := by
    rcases Nat.lt_or_ge B 5 with h | h
    · interval_cases B <;> norm_num
    · have h5 : 5 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ h
      have e : (B + 1) ^ 4 = B * B ^ 3 + 4 * B ^ 3 + 6 * B ^ 2 + 4 * B + 1 := by ring
      omega
  calc 8 * B ^ 3 < (B + 1) ^ 4 := h1
    _ ≤ (2 ^ lg B) ^ 4 := Nat.pow_le_pow_left hB 4
    _ = 2 ^ (4 * lg B) := by rw [← pow_mul, mul_comm]

theorem ilg_le_of_le_cube {x : ℤ} {B : ℕ} (h : x.natAbs ≤ 8 * B ^ 3) : ilg x ≤ 4 * lg B :=
  max_le (by have := one_le_lg B; omega)
    (Nat.size_le.2 (lt_of_le_of_lt h (eight_mul_cube_lt B)))

theorem bits_le_of_le_cube {x : ℤ} {B : ℕ} (h : x.natAbs ≤ 8 * B ^ 3) :
    Sized.bits x ≤ 4 * lg B + 1 := by
  have := Nat.size_le.2 (lt_of_le_of_lt h (eight_mul_cube_lt B))
  show x.natAbs.size + 1 ≤ _
  omega

/-- `B ≤ B²` and `B² ≤ B³`. -/
theorem le_sq_le_cube (B : ℕ) : B ≤ B ^ 2 ∧ B ^ 2 ≤ B ^ 3 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · exact ⟨Nat.le_self_pow (by norm_num) B, Nat.pow_le_pow_right hB (by norm_num)⟩

/-- `|roundDiv p q| ≤ 2|p| + |q|`. -/
theorem natAbs_roundDiv_le (p q : ℤ) : (roundDiv p q).natAbs ≤ 2 * p.natAbs + q.natAbs := by
  have := Int.natAbs_ediv_le_natAbs (2 * p + q) (2 * q)
  unfold roundDiv
  omega

/-- `|s mod d| ≤ |s| + |d|` (`s mod 0 = s`). -/
theorem natAbs_emod_le (s d : ℤ) : (s % d).natAbs ≤ s.natAbs + d.natAbs := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have h1 := Int.emod_nonneg s hd
    have h2 := Int.emod_lt s hd
    omega

namespace Primitives

variable (prim : Primitives)

theorem out_lgPassC (s : LgState) (ω : ℕ → Bool) :
    (prim.lgPassC () s).out ω = some (lgPassV s) := by
  unfold lgPassC lgPassV
  by_cases h2 : s.2.2 = true
  · simp [h2, out_pure]
  · by_cases h1 : s.1 = 0
    · simp [h2, h1, out_pure]
    · simp only [h2, h1, Bool.false_eq_true, ite_false, Comp.out_bind, out_lgStepC,
        Option.bind_some, lgNext]
      split_ifs <;> rfl

/-- One pass from a halted state, or from `w₁ = 0`, costs nothing. -/
theorem lgPassC_stop {s : LgState} (hs : s.2.2 = true ∨ s.1 = 0) (ω : ℕ → Bool) :
    prim.lgPassC () s ω = some (lgPassV s, ⟨0, 0⟩) := by
  rcases hs with hs | hs
  · simp [lgPassC, lgPassV, hs, Comp.pure]
  · by_cases h : s.2.2 = true
    · simp [lgPassC, lgPassV, h, Comp.pure]
    · simp [lgPassC, lgPassV, h, hs, Comp.pure]

/-- **The two zero branches of `lgPassC` are never taken on a basis** (proof of Proposition
2.3(1), PDF p. 50, whose loop has no such branch): from an unhalted pair `(w₁, w₂)` with
`det(w₁, w₂) ≠ 0`, `w₁ ≠ 0` and `w₂′ = w₂ − k w₁ ≠ 0`, so the pass is the paper's step ("If
`‖w₂′‖₂ ≥ ‖w₁‖₂`, halt and return `(w₁, w₂′)`; otherwise swap `(w₁, w₂) ← (w₂′, w₁)`"). The
swapped pair has determinant `−det(w₁, w₂) ≠ 0` (`det2_sizeReduce_swap`), so by induction every
pass of a loop started on a basis is of this form. The loop is started on a basis at both of its
uses: `(N, 0), (z, 1)` in Step 3(b) (`lgOutC`, determinant `N`, `det2_lgOut_basis`), and
`(q, 0), (r_q, 1)` in the non-skewness test of Lemma 3.6(2) (`DescCtx.nonSkewC`, determinant
`q ≥ 1`, `det2_qr_ne`). -/
theorem lgPassC_basis {w₁ w₂ : ℤ × ℤ} (hd : det2 w₁ w₂ ≠ 0) :
    prim.lgPassC () (w₁, w₂, false) = (prim.lgStepC w₁ w₂ >>=ᶜ fun r =>
      if r.2.1 ≤ r.2.2 then Comp.pure (w₁, r.1, true) else Comp.pure (r.1, w₁, false)) := by
  have h1 : w₁ ≠ 0 := by rintro rfl; exact hd (by simp [det2])
  have h2 : sizeReduce w₁ w₂ ≠ 0 := by
    intro h; apply hd; rw [← det2_sizeReduce, h]; simp [det2]
  funext ω
  simp only [lgPassC, h1, Bool.false_eq_true, ite_false]
  rw [Comp.bind_eq, Comp.bind_eq]
  have ho := prim.out_lgStepC w₁ w₂ (evens ω)
  rcases hc : prim.lgStepC w₁ w₂ (evens ω) with _ | ⟨r, q⟩
  · simp [Comp.out, hc] at ho
  · simp only [Comp.out, hc, Option.map_some, Option.some.injEq] at ho
    subst ho
    simp only [Comp.bindRest, Option.bind_some, h2, ite_false]

/-- The pair after a swap is again a basis: `det(w₂′, w₁) = −det(w₁, w₂)`. -/
theorem det2_sizeReduce_swap (w₁ w₂ : ℤ × ℤ) :
    det2 (sizeReduce w₁ w₂) w₁ = -det2 w₁ w₂ := by
  rw [det2_swap, det2_sizeReduce]

/-- Step 3(b)'s basis `(N, 0), (z, 1)` (`lgOutC`) has determinant `N`, in either order. -/
theorem det2_lgOut_basis (N z : ℤ) : det2 (N, 0) (z, 1) = N ∧ det2 (z, 1) (N, 0) = -N := by
  constructor <;> simp [det2]

/-- A coordinate of a vector of norm `≤ B` has bit length `≤ lg B`, its square `≤ 2 lg B`. -/
theorem ilg_coord_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) :
    ilg w.1 ≤ lg B ∧ ilg w.2 ≤ lg B ∧ ilg (w.1 * w.1) ≤ 2 * lg B ∧
      ilg (w.2 * w.2) ≤ 2 * lg B := by
  obtain ⟨h1, h2⟩ := natAbs_coord_le h
  have hsq : ∀ a : ℤ, a.natAbs ≤ B → ilg (a * a) ≤ 2 * lg B := fun a ha => by
    unfold ilg
    rw [Int.natAbs_mul]
    exact (lg_mono (show a.natAbs * a.natAbs ≤ B ^ 2 by rw [sq]; exact Nat.mul_le_mul ha ha)).trans
      (lg_sq_le B)
  exact ⟨lg_mono h1, lg_mono h2, hsq _ h1, hsq _ h2⟩

/-- A squared norm `≤ B²` is stored in `≤ 2 lg B + 1` bits. -/
theorem bits_nsq_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) :
    Sized.bits (nsq w) ≤ 2 * lg B + 1 := by
  have h0 := nsq_nonneg w
  have hle : (nsq w).natAbs ≤ B ^ 2 := by
    have : ((nsq w).natAbs : ℤ) ≤ ((B ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg h0]; push_cast; exact h
    exact_mod_cast this
  have hs : (nsq w).natAbs.size ≤ lg (nsq w).natAbs := le_max_right _ _
  have := (lg_mono hle).trans (lg_sq_le B)
  show (nsq w).natAbs.size + 1 ≤ _
  omega

/-- **The squared norm `‖w‖₂²`** (`nsqC`, two `mul` and one `add`) of a vector of norm `≤ B`: time
`≤ 6C (lg B)²`. -/
theorem time_nsqC_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.nsqC w).time ω ≤ ((6 * (prim.C * lg B ^ 2) : ℕ) : ℕ∞) := by
  obtain ⟨l1, l2, l3, l4⟩ := ilg_coord_le h
  have t1 : prim.C * max (ilg w.1) (ilg w.1) ^ 2 ≤ prim.C * lg B ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l1 l1) 2)
  have t2 : prim.C * max (ilg w.2) (ilg w.2) ^ 2 ≤ prim.C * lg B ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l2 l2) 2)
  have t3 : prim.C * max (ilg (w.1 * w.1)) (ilg (w.2 * w.2)) ^ 2 ≤ 4 * (prim.C * lg B ^ 2) :=
    calc _ ≤ prim.C * (2 * lg B) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l3 l4) 2)
      _ = 4 * (prim.C * lg B ^ 2) := by ring
  unfold nsqC
  refine (Comp.time_bind_le (t₂ := ((5 * (prim.C * lg B ^ 2) : ℕ) : ℕ∞))
    (fun ω => (prim.mulSq w.1 w.1).time_run ω) (fun _ a ha ω' => ?_) ω).trans ?_
  · rw [DetCost.out_run, Option.some.injEq] at ha
    subst ha
    refine (Comp.time_bind_le (t₂ := ((4 * (prim.C * lg B ^ 2) : ℕ) : ℕ∞))
      (fun ω => (prim.mulSq w.2 w.2).time_run ω) (fun _ b hb ω'' => ?_) ω').trans ?_
    · rw [DetCost.out_run, Option.some.injEq] at hb
      subst hb
      exact ((prim.addSq _ _).time_run ω'').trans (by exact_mod_cast t3)
    · exact_mod_cast (by omega : prim.C * max (ilg w.2) (ilg w.2) ^ 2 + 4 * (prim.C * lg B ^ 2) ≤
        5 * (prim.C * lg B ^ 2))
  · exact_mod_cast (by omega : prim.C * max (ilg w.1) (ilg w.1) ^ 2 + 5 * (prim.C * lg B ^ 2) ≤
      6 * (prim.C * lg B ^ 2))

/-- The squared norm `‖w‖₂²` of a vector of norm `≤ B`: space `≤ (2C + 4) lg B + 2` (the two
squares held, the `add` on them). -/
theorem space_nsqC_le {w : ℤ × ℤ} {B : ℕ} (h : nsq w ≤ (B : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.nsqC w).space ω ≤ (((2 * prim.C + 4) * lg B + 2 : ℕ) : ℕ∞) := by
  obtain ⟨l1, l2, l3, l4⟩ := ilg_coord_le h
  have hl := one_le_lg B
  have bsq : ∀ a : ℤ, ilg (a * a) ≤ 2 * lg B → Sized.bits (a * a) ≤ 2 * lg B + 1 := fun a ha => by
    have hs : (a * a).natAbs.size ≤ ilg (a * a) := le_max_right _ _
    show (a * a).natAbs.size + 1 ≤ _
    omega
  have s1 : prim.C * max (ilg w.1) (ilg w.1) ≤ prim.C * lg B :=
    Nat.mul_le_mul_left _ (max_le l1 l1)
  have s2 : prim.C * max (ilg w.2) (ilg w.2) ≤ prim.C * lg B :=
    Nat.mul_le_mul_left _ (max_le l2 l2)
  have s3 : prim.C * max (ilg (w.1 * w.1)) (ilg (w.2 * w.2)) ≤ 2 * (prim.C * lg B) :=
    calc _ ≤ prim.C * (2 * lg B) := Nat.mul_le_mul_left _ (max_le l3 l4)
      _ = 2 * (prim.C * lg B) := by ring
  have hC : prim.C * lg B ≤ 2 * (prim.C * lg B) := by omega
  have e : (2 * prim.C + 4) * lg B + 2 = 2 * (prim.C * lg B) + 4 * lg B + 2 := by ring
  unfold nsqC
  refine Comp.space_bind_le (fun ω => ((prim.mulSq w.1 w.1).space_run ω).trans
    (by exact_mod_cast (by omega : prim.C * max (ilg w.1) (ilg w.1) ≤ (2 * prim.C + 4) * lg B + 2)))
    (fun _ a ha ω' => ?_) ω
  rw [DetCost.out_run, Option.some.injEq] at ha
  subst ha
  have ba := bsq w.1 l3
  have hin : ((prim.mul w.2 w.2).run >>=ᶜ fun b => (prim.add (w.1 * w.1) b).run).space ω' ≤
      ((2 * (prim.C * lg B) + (2 * lg B + 1) : ℕ) : ℕ∞) := by
    refine Comp.space_bind_le (fun ω => ((prim.mulSq w.2 w.2).space_run ω).trans
      (by exact_mod_cast (by omega : prim.C * max (ilg w.2) (ilg w.2) ≤
        2 * (prim.C * lg B) + (2 * lg B + 1)))) (fun _ b hb ω'' => ?_) ω'
    rw [DetCost.out_run, Option.some.injEq] at hb
    subst hb
    have bb := bsq w.2 l4
    calc (Sized.bits (w.2 * w.2) : ℕ∞) + ((prim.add (w.1 * w.1) (w.2 * w.2)).run).space ω''
        ≤ ((2 * lg B + 1 : ℕ) : ℕ∞) + ((2 * (prim.C * lg B) : ℕ) : ℕ∞) :=
          add_le_add (by exact_mod_cast bb) (((prim.add _ _).space_run ω'').trans
            (by exact_mod_cast s3))
      _ = ((2 * (prim.C * lg B) + (2 * lg B + 1) : ℕ) : ℕ∞) := by push_cast; ring
  calc (Sized.bits (w.1 * w.1) : ℕ∞) + _ ≤ ((2 * lg B + 1 : ℕ) : ℕ∞) +
        ((2 * (prim.C * lg B) + (2 * lg B + 1) : ℕ) : ℕ∞) := add_le_add (by exact_mod_cast ba) hin
    _ = (((2 * prim.C + 4) * lg B + 2 : ℕ) : ℕ∞) := by rw [e]; push_cast; ring

/-! #### One step: `O((ln B₀)²)` bit operations and `O(ln B₀)` space -/

/-- **One §2.1 operation on operands below `8B³`** (§2.1, PDF p. 7: "`O(n²)` bit operations and
`O(n)` space"): time `≤ 16C (lg B)²`, space `≤ 4C lg B`. -/
theorem detB_prim_cube {α : Type} [Sized α] {v : α} {a b : ℤ} {B : ℕ}
    (ha : a.natAbs ≤ 8 * B ^ 3) (hb : b.natAbs ≤ 8 * B ^ 3)
    (k : DetCost v (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b))) :
    Comp.DetB k.run v (16 * (prim.C * lg B ^ 2)) (4 * (prim.C * lg B)) := by
  have hm : max (ilg a) (ilg b) ≤ 4 * lg B :=
    max_le (ilg_le_of_le_cube ha) (ilg_le_of_le_cube hb)
  refine k.detB.mono ?_ ?_
  · calc prim.C * max (ilg a) (ilg b) ^ 2 ≤ prim.C * (4 * lg B) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
      _ = 16 * (prim.C * lg B ^ 2) := by ring
  · calc prim.C * max (ilg a) (ilg b) ≤ prim.C * (4 * lg B) := Nat.mul_le_mul_left _ hm
      _ = 4 * (prim.C * lg B) := by ring

/-- A subtraction (`subC`) on operands below `8B³`. -/
theorem detB_subC_cube {a b : ℤ} {B : ℕ} (ha : a.natAbs ≤ 8 * B ^ 3)
    (hb : b.natAbs ≤ 8 * B ^ 3) :
    Comp.DetB (prim.subC a b) (a - b) (16 * (prim.C * lg B ^ 2)) (4 * (prim.C * lg B)) := by
  unfold subC
  exact (prim.detB_prim_cube ha (by rwa [Int.natAbs_neg]) (prim.addSq a (-b))).of_out
    (prim.out_subC a b)

/-- Division with remainder (`divC`) on operands below `8B³` (the zero test is free). -/
theorem detB_divC_cube {s d : ℤ} {B : ℕ} (hs : s.natAbs ≤ 8 * B ^ 3)
    (hd : d.natAbs ≤ 8 * B ^ 3) :
    Comp.DetB (prim.divC s d) (s / d, s % d) (16 * (prim.C * lg B ^ 2))
      (4 * (prim.C * lg B)) := by
  unfold divC
  split
  · next h =>
    subst h
    rw [Int.ediv_zero, Int.emod_zero]
    exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · exact prim.detB_prim_cube hs hd (prim.divmod s d _)

/-- The inner product `⟨v, w⟩` (`ipC`) of vectors with coordinates `≤ B`: time `≤ 48C (lg B)²`,
space `≤ 4C lg B + 2(4 lg B + 1)`. -/
theorem detB_ipC {v w : ℤ × ℤ} {B : ℕ} (hv : v.1.natAbs ≤ B ∧ v.2.natAbs ≤ B)
    (hw : w.1.natAbs ≤ B ∧ w.2.natAbs ≤ B) :
    Comp.DetB (prim.ipC v w) (ip v w) (48 * (prim.C * lg B ^ 2))
      (4 * (prim.C * lg B) + 2 * (4 * lg B + 1)) := by
  obtain ⟨c2, c3⟩ := le_sq_le_cube B
  have p1 : (v.1 * w.1).natAbs ≤ B ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hv.1 hw.1
  have p2 : (v.2 * w.2).natAbs ≤ B ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hv.2 hw.2
  have b1 := bits_le_of_le_cube (show (v.1 * w.1).natAbs ≤ 8 * B ^ 3 by omega)
  have b2 := bits_le_of_le_cube (show (v.2 * w.2).natAbs ≤ 8 * B ^ 3 by omega)
  unfold ipC
  exact (prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq v.1 w.1)).bind_le
    (t₂ := 32 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + (4 * lg B + 1))
    ((prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq v.2 w.2)).bind_le
      (t₂ := 16 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B))
      (prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.addSq (v.1 * w.1) (v.2 * w.2)))
      (by omega) (by omega)) (by omega) (by omega)

/-- The squared norm (`nsqC`) of a vector of norm `≤ B`: time `≤ 6C (lg B)²`, space
`≤ (2C + 4) lg B + 2` (`time_nsqC_le`, `space_nsqC_le` below). -/
theorem detB_nsqC_of_time_space {w : ℤ × ℤ} {t s : ℕ}
    (ht : ∀ ω, (prim.nsqC w).time ω ≤ t) (hs : ∀ ω, (prim.nsqC w).space ω ≤ s) :
    Comp.DetB (prim.nsqC w) (nsq w) t s :=
  ⟨prim.out_nsqC w, ht, hs⟩

/-- The rounding `k = ⌊(2p + q)/(2q)⌋` (`roundDivC`) for `|p| ≤ 2B²`, `|q| ≤ B²`, `B ≥ 1`: time
`≤ 64C (lg B)²`, space `≤ 4C lg B + 5(4 lg B + 1)`. -/
theorem detB_roundDivC {p q : ℤ} {B : ℕ} (hB : 1 ≤ B) (hp : p.natAbs ≤ 2 * B ^ 2)
    (hq : q.natAbs ≤ B ^ 2) :
    Comp.DetB (prim.roundDivC p q) (roundDiv p q) (64 * (prim.C * lg B ^ 2))
      (4 * (prim.C * lg B) + 5 * (4 * lg B + 1)) := by
  obtain ⟨c2, c3⟩ := le_sq_le_cube B
  have c1 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hB
  have hs' : (2 * p + q).natAbs ≤ 5 * B ^ 2 := by omega
  have hd' : (2 * q).natAbs ≤ 2 * B ^ 2 := by omega
  have hq1 := Int.natAbs_ediv_le_natAbs (2 * p + q) (2 * q)
  have hr1 := natAbs_emod_le (2 * p + q) (2 * q)
  have ba := bits_le_of_le_cube (show (2 * p).natAbs ≤ 8 * B ^ 3 by omega)
  have bs := bits_le_of_le_cube (show (2 * p + q).natAbs ≤ 8 * B ^ 3 by omega)
  have bd := bits_le_of_le_cube (show (2 * q).natAbs ≤ 8 * B ^ 3 by omega)
  have bq := bits_le_of_le_cube (show ((2 * p + q) / (2 * q)).natAbs ≤ 8 * B ^ 3 by omega)
  have br := bits_le_of_le_cube (show ((2 * p + q) % (2 * q)).natAbs ≤ 8 * B ^ 3 by omega)
  have bqr : Sized.bits ((2 * p + q) / (2 * q), (2 * p + q) % (2 * q)) ≤ 2 * (4 * lg B + 1) := by
    show Sized.bits ((2 * p + q) / (2 * q)) + Sized.bits ((2 * p + q) % (2 * q)) ≤ _; omega
  unfold roundDivC
  exact (prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq 2 p)).bind_le
    (t₂ := 48 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + 4 * (4 * lg B + 1))
    ((prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.addSq (2 * p) q)).bind_le
      (t₂ := 32 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + 3 * (4 * lg B + 1))
      ((prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq 2 q)).bind_le
        (t₂ := 16 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + 2 * (4 * lg B + 1))
        ((prim.detB_divC_cube (B := B) (by omega) (by omega)).bind_le (t₂ := 0) (s₂ := 0)
          (Comp.detB_pure ((2 * p + q) / (2 * q))) (by omega) (by omega))
        (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)

/-- `w₂ − k w₁` (`subSmulC`) for `|k| ≤ 5B²` and coordinates `≤ B`, `B ≥ 1`: time
`≤ 64C (lg B)²`, space `≤ 4C lg B + 4(4 lg B + 1)`. -/
theorem detB_subSmulC {k : ℤ} {w₁ w₂ : ℤ × ℤ} {B : ℕ} (hB : 1 ≤ B) (hk : k.natAbs ≤ 5 * B ^ 2)
    (h₁ : w₁.1.natAbs ≤ B ∧ w₁.2.natAbs ≤ B) (h₂ : w₂.1.natAbs ≤ B ∧ w₂.2.natAbs ≤ B) :
    Comp.DetB (prim.subSmulC k w₁ w₂) (w₂ - k • w₁) (64 * (prim.C * lg B ^ 2))
      (4 * (prim.C * lg B) + 4 * (4 * lg B + 1)) := by
  obtain ⟨c2, c3⟩ := le_sq_le_cube B
  have hk3 : ∀ x : ℤ, x.natAbs ≤ B → (k * x).natAbs ≤ 5 * B ^ 3 := fun x hx => by
    rw [Int.natAbs_mul]
    calc k.natAbs * x.natAbs ≤ 5 * B ^ 2 * B := Nat.mul_le_mul hk hx
      _ = 5 * B ^ 3 := by ring
  have m1 := hk3 _ h₁.1
  have m2 := hk3 _ h₁.2
  have ba := bits_le_of_le_cube (show (k * w₁.1).natAbs ≤ 8 * B ^ 3 by omega)
  have bb := bits_le_of_le_cube (show (k * w₁.2).natAbs ≤ 8 * B ^ 3 by omega)
  have bx := bits_le_of_le_cube (show (w₂.1 - k * w₁.1).natAbs ≤ 8 * B ^ 3 by omega)
  have by' := bits_le_of_le_cube (show (w₂.2 - k * w₁.2).natAbs ≤ 8 * B ^ 3 by omega)
  have h : Comp.DetB (prim.subSmulC k w₁ w₂) (w₂.1 - k * w₁.1, w₂.2 - k * w₁.2)
      (64 * (prim.C * lg B ^ 2)) (4 * (prim.C * lg B) + 4 * (4 * lg B + 1)) := by
    unfold subSmulC
    exact (prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq k w₁.1)).bind_le
      (t₂ := 48 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + 3 * (4 * lg B + 1))
      ((prim.detB_prim_cube (B := B) (by omega) (by omega) (prim.mulSq k w₁.2)).bind_le
        (t₂ := 32 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + 2 * (4 * lg B + 1))
        ((prim.detB_subC_cube (B := B) (by omega) (by omega)).bind_le
          (t₂ := 16 * (prim.C * lg B ^ 2)) (s₂ := 4 * (prim.C * lg B) + (4 * lg B + 1))
          ((prim.detB_subC_cube (B := B) (by omega) (by omega)).bind_le (t₂ := 0) (s₂ := 0)
            (Comp.detB_pure _) (by omega) (by omega))
          (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  exact h.of_out (prim.out_subSmulC k w₁ w₂)

/-- **One Lagrange–Gauss step takes `O((ln B₀)²)` bit operations and `O(ln B₀)` space** (proof of
Proposition 2.3(1), PDF p. 50: "All vectors remain bounded in norm by `B₀`, so each step takes
`O((ln B₀)²)` bit operations and `O(ln B₀)` space"): from vectors of norm `≤ B`, `B ≥ 1`, the
step returns `(w₂′, ‖w₁‖², ‖w₂′‖²)` in time `≤ 188C (lg B)²` and space
`≤ 4C lg B + 7(4 lg B + 1)`: every operand is below `8B³` (`|⟨w₁, w₂⟩| ≤ 2B²`, `|k| ≤ 5B²`,
`|k w₁ᵢ| ≤ 5B³`, `‖w₂′‖ ≤ ‖w₂‖`, `nsq_sizeReduce_le`). -/
theorem detB_lgStepC {w₁ w₂ : ℤ × ℤ} {B : ℕ} (hB : 1 ≤ B) (h₁ : nsq w₁ ≤ (B : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B : ℤ) ^ 2) :
    Comp.DetB (prim.lgStepC w₁ w₂) (sizeReduce w₁ w₂, nsq w₁, nsq (sizeReduce w₁ w₂))
      (188 * (prim.C * lg B ^ 2)) (4 * (prim.C * lg B) + 7 * (4 * lg B + 1)) := by
  obtain ⟨c2, c3⟩ := le_sq_le_cube B
  set w := sizeReduce w₁ w₂ with hwdef
  have hw : nsq w ≤ (B : ℤ) ^ 2 := (nsq_sizeReduce_le _ _).trans h₂
  have a1 := natAbs_coord_le h₁
  have a2 := natAbs_coord_le h₂
  have a3 := natAbs_coord_le hw
  have hB2 : ((B : ℤ) ^ 2) = ((B ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have n1 : (nsq w₁).natAbs ≤ B ^ 2 := by have := nsq_nonneg w₁; omega
  have n2 : (nsq w).natAbs ≤ B ^ 2 := by have := nsq_nonneg w; omega
  have hp : (ip w₁ w₂).natAbs ≤ 2 * B ^ 2 := by
    have p1 : (w₁.1 * w₂.1).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul a1.1 a2.1
    have p2 : (w₁.2 * w₂.2).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul a1.2 a2.2
    unfold ip; omega
  have hk := natAbs_roundDiv_le (ip w₁ w₂) (nsq w₁)
  have bn1 := bits_le_of_le_cube (show (nsq w₁).natAbs ≤ 8 * B ^ 3 by omega)
  have bn2 := bits_le_of_le_cube (show (nsq w).natAbs ≤ 8 * B ^ 3 by omega)
  have bp := bits_le_of_le_cube (show (ip w₁ w₂).natAbs ≤ 8 * B ^ 3 by omega)
  have bk := bits_le_of_le_cube
    (show (roundDiv (ip w₁ w₂) (nsq w₁)).natAbs ≤ 8 * B ^ 3 by omega)
  have bw : Sized.bits w ≤ 2 * (4 * lg B + 1) := by
    have := bits_le_of_le_cube (show w.1.natAbs ≤ 8 * B ^ 3 by omega)
    have := bits_le_of_le_cube (show w.2.natAbs ≤ 8 * B ^ 3 by omega)
    show Sized.bits w.1 + Sized.bits w.2 ≤ _; omega
  have e : (2 * prim.C + 4) * lg B + 2 = 2 * (prim.C * lg B) + 4 * lg B + 2 := by ring
  have dn1 := prim.detB_nsqC_of_time_space (w := w₁) (fun ω => prim.time_nsqC_le h₁ ω)
    (fun ω => prim.space_nsqC_le h₁ ω)
  have dn2 := prim.detB_nsqC_of_time_space (w := w) (fun ω => prim.time_nsqC_le hw ω)
    (fun ω => prim.space_nsqC_le hw ω)
  have dk := prim.detB_roundDivC (q := nsq w₁) hB hp n1
  have ds : Comp.DetB (prim.subSmulC (roundDiv (ip w₁ w₂) (nsq w₁)) w₁ w₂) w
      (64 * (prim.C * lg B ^ 2)) (4 * (prim.C * lg B) + 4 * (4 * lg B + 1)) :=
    prim.detB_subSmulC hB (by omega) a1 a2
  unfold lgStepC
  exact dn1.bind_le (t₂ := 182 * (prim.C * lg B ^ 2))
    (s₂ := 4 * (prim.C * lg B) + 6 * (4 * lg B + 1))
    ((prim.detB_ipC a1 a2).bind_le (t₂ := 134 * (prim.C * lg B ^ 2))
      (s₂ := 4 * (prim.C * lg B) + 5 * (4 * lg B + 1))
      (dk.bind_le (t₂ := 70 * (prim.C * lg B ^ 2))
        (s₂ := 4 * (prim.C * lg B) + 4 * (4 * lg B + 1))
        (ds.bind_le (t₂ := 6 * (prim.C * lg B ^ 2))
          (s₂ := 4 * (prim.C * lg B) + 2 * (4 * lg B + 1))
          (dn2.bind_le (t₂ := 0) (s₂ := 0) (Comp.detB_pure _) (by omega) (by omega))
          (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
    (by omega) (by omega)

/-- **One pass from an unhalted pair with `w₁ ≠ 0` is one step** (vectors of norm `≤ B`): it
returns `lgNext w₁ w₂` in time `≤ 188C (lg B)²` and space `≤ 4C lg B + 7(4 lg B + 1)`. -/
theorem detB_lgPassC_go {w₁ w₂ : ℤ × ℤ} {B : ℕ} (hw : w₁ ≠ 0) (h₁ : nsq w₁ ≤ (B : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B : ℤ) ^ 2) :
    Comp.DetB (prim.lgPassC () (w₁, w₂, false)) (lgNext w₁ w₂) (188 * (prim.C * lg B ^ 2))
      (4 * (prim.C * lg B) + 7 * (4 * lg B + 1)) := by
  have hB : 1 ≤ B := by
    have h0 : 0 < nsq w₁ := lt_of_le_of_ne (nsq_nonneg _) (fun h => hw (nsq_eq_zero.1 h.symm))
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp at h₁; omega
    · exact hB
  obtain ⟨c2, c3⟩ := le_sq_le_cube B
  have hw' : nsq (sizeReduce w₁ w₂) ≤ (B : ℤ) ^ 2 := (nsq_sizeReduce_le _ _).trans h₂
  have a3 := natAbs_coord_le hw'
  have hB2 : ((B : ℤ) ^ 2) = ((B ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have n1 : (nsq w₁).natAbs ≤ B ^ 2 := by have := nsq_nonneg w₁; omega
  have n2 : (nsq (sizeReduce w₁ w₂)).natAbs ≤ B ^ 2 := by
    have := nsq_nonneg (sizeReduce w₁ w₂); omega
  have bn1 := bits_le_of_le_cube (show (nsq w₁).natAbs ≤ 8 * B ^ 3 by omega)
  have bn2 := bits_le_of_le_cube (show (nsq (sizeReduce w₁ w₂)).natAbs ≤ 8 * B ^ 3 by omega)
  have bw1 := bits_le_of_le_cube (show (sizeReduce w₁ w₂).1.natAbs ≤ 8 * B ^ 3 by omega)
  have bw2 := bits_le_of_le_cube (show (sizeReduce w₁ w₂).2.natAbs ≤ 8 * B ^ 3 by omega)
  have hr : Sized.bits (sizeReduce w₁ w₂, nsq w₁, nsq (sizeReduce w₁ w₂)) ≤
      4 * (4 * lg B + 1) := by
    show (Sized.bits (sizeReduce w₁ w₂).1 + Sized.bits (sizeReduce w₁ w₂).2) +
      (Sized.bits (nsq w₁) + Sized.bits (nsq (sizeReduce w₁ w₂))) ≤ _
    omega
  unfold lgPassC
  simp only [Bool.false_eq_true, ite_false, hw]
  refine (prim.detB_lgStepC hB h₁ h₂).bind_le (t₂ := 0) (s₂ := 0) ?_ (by omega) (by omega)
  show Comp.DetB (if nsq w₁ ≤ nsq (sizeReduce w₁ w₂) then _ else _) _ 0 0
  unfold lgNext
  split_ifs <;> exact Comp.detB_pure _

/-! #### The loop -/

/-- From a halted state the remaining passes take no time. -/
theorem time_iterate_lgPassC_done {s : LgState} (hs : s.2.2 = true) :
    ∀ (fuel : ℕ) (ω : ℕ → Bool),
      (Comp.iterate prim.lgPassC (List.replicate fuel ()) s).time ω = 0
  | 0, _ => rfl
  | fuel + 1, ω => by
    rw [List.replicate_succ, Comp.time_iterate_cons, prim.lgPassC_stop (Or.inl hs)]
    simp only [Option.elim_some, zero_add, lgPassV, hs, ite_true]
    exact time_iterate_lgPassC_done hs fuel (odds ω)

/-- The state after a step that does not halt is halted or not, as `lgNext` says. -/
theorem lgNext_halted {w₁ w₂ : ℤ × ℤ} (h : ¬ LgGo w₁ w₂) : (lgNext w₁ w₂).2.2 = true := by
  unfold lgNext; split_ifs with hh hz
  · rfl
  · rfl
  · exact absurd ⟨hh, hz⟩ h

/-- **The iteration cap times the per-step time** (PDF p. 50): from `(w₁, w₂)` with
`‖w₁‖² ≤ M` and both norms `≤ B₀`, the loop takes at most `2 + log₃ M` steps, each in time
`≤ 188C (lg B₀)²`. -/
theorem time_iterate_lgPassC_le (B₀ : ℕ) : ∀ (fuel : ℕ) (ω : ℕ → Bool) (w₁ w₂ : ℤ × ℤ) (M : ℕ),
    nsq w₁ ≤ M → nsq w₁ ≤ (B₀ : ℤ) ^ 2 → nsq w₂ ≤ (B₀ : ℤ) ^ 2 →
    (Comp.iterate prim.lgPassC (List.replicate fuel ()) (w₁, w₂, false)).time ω ≤
      ((2 + Nat.log 3 M) * (188 * (prim.C * lg B₀ ^ 2)) : ℕ)
  | 0, ω, _, _, _, _, _, _ => by simp [Comp.iterate_nil, Comp.time, Comp.pure]
  | fuel + 1, ω, w₁, w₂, M, hM, h₁, h₂ => by
    rw [List.replicate_succ, Comp.time_iterate_cons]
    by_cases hw : w₁ = 0
    · rw [prim.lgPassC_stop (Or.inr hw)]
      simp only [Option.elim_some, zero_add]
      rw [prim.time_iterate_lgPassC_done (by simp [lgPassV, hw]) fuel]
      exact bot_le
    obtain ⟨q, hq, hqt, -⟩ := (prim.detB_lgPassC_go hw h₁ h₂).eq_some (evens ω)
    rw [hq, Option.elim_some]
    have hv₂ : nsq (sizeReduce w₁ w₂) ≤ (B₀ : ℤ) ^ 2 := (nsq_sizeReduce_le _ _).trans h₂
    by_cases g₁ : LgGo w₁ w₂
    · have hn : lgNext w₁ w₂ = (sizeReduce w₁ w₂, w₁, false) := by
        simp [lgNext, g₁.1, g₁.2]
      rw [hn]
      -- the rest of the loop, from `(w₂′, w₁)`
      have hrest : (Comp.iterate prim.lgPassC (List.replicate fuel ())
          (sizeReduce w₁ w₂, w₁, false)).time (odds ω) ≤
          ((1 + Nat.log 3 M) * (188 * (prim.C * lg B₀ ^ 2)) : ℕ) := by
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
          refine (time_iterate_lgPassC_le B₀ (fuel + 1) (odds ω) _ w₁ (M / 3) hM3 hv₂
            h₁).trans ?_
          rw [← hlog]
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        · obtain ⟨q', hq', hqt', -⟩ :=
            (prim.detB_lgPassC_go g₁.2 hv₂ h₁).eq_some (evens (odds ω))
          rw [List.replicate_succ, Comp.time_iterate_cons, hq', Option.elim_some,
            prim.time_iterate_lgPassC_done (lgNext_halted g₂) fuel, add_zero]
          exact hqt'.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))
      calc q.time + (Comp.iterate prim.lgPassC (List.replicate fuel ())
              (sizeReduce w₁ w₂, w₁, false)).time (odds ω)
          ≤ ((188 * (prim.C * lg B₀ ^ 2) : ℕ) : ℕ∞) +
              ((1 + Nat.log 3 M) * (188 * (prim.C * lg B₀ ^ 2)) : ℕ) := add_le_add hqt hrest
        _ = ((2 + Nat.log 3 M) * (188 * (prim.C * lg B₀ ^ 2)) : ℕ) := by push_cast; ring
    · rw [prim.time_iterate_lgPassC_done (lgNext_halted g₁) fuel, add_zero]
      exact hqt.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega))

/-- The loop's time is the passes' time (reading off the final pair is free). -/
theorem time_lgAuxC_le (B₀ : ℕ) (fuel : ℕ) (ω : ℕ → Bool) (w₁ w₂ : ℤ × ℤ) (M : ℕ)
    (hM : nsq w₁ ≤ M) (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2) (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) :
    (prim.lgAuxC fuel w₁ w₂).time ω ≤
      ((2 + Nat.log 3 M) * (188 * (prim.C * lg B₀ ^ 2)) : ℕ) := by
  have := Comp.time_bind_le (t₂ := 0)
    (fun ω' => prim.time_iterate_lgPassC_le B₀ fuel ω' w₁ w₂ M hM h₁ h₂)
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
`752C (lg B₀)³` for the loop and `12C (lg B₀)²` for the two squared norms of the ordering, on
every coin sequence, `B₀ = lgB0 w₁ w₂` the bound on the input norms. -/
theorem time_lgC_le (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).time ω ≤
      ((752 * prim.C) * lg (lgB0 w₁ w₂) ^ 3 + 12 * (prim.C * lg (lgB0 w₁ w₂) ^ 2) : ℕ) := by
  have hB : 2 ≤ lgB0 w₁ w₂ := le_max_left _ _
  have hb := nsq_le_lgB0 w₁ w₂
  have hb' := hb
  push_cast at hb'
  have hlog := log3_sq_le (lgB0 w₁ w₂) hB
  set ℓ := lg (lgB0 w₁ w₂)
  have hfin : (2 + Nat.log 3 (lgB0 w₁ w₂ ^ 2)) * (188 * (prim.C * ℓ ^ 2)) ≤
      (752 * prim.C) * ℓ ^ 3 := by
    calc (2 + Nat.log 3 (lgB0 w₁ w₂ ^ 2)) * (188 * (prim.C * ℓ ^ 2))
        ≤ (4 * ℓ) * (188 * (prim.C * ℓ ^ 2)) := Nat.mul_le_mul_right _ hlog
      _ = (752 * prim.C) * ℓ ^ 3 := by ring
  unfold lgC
  refine (Comp.time_bind_le (t₁ := ((6 * (prim.C * ℓ ^ 2) : ℕ) : ℕ∞))
    (t₂ := ((6 * (prim.C * ℓ ^ 2) + (752 * prim.C) * ℓ ^ 3 : ℕ) : ℕ∞))
    (fun ω => prim.time_nsqC_le hb'.1 ω) (fun _ n₁ _ ω' => ?_) ω).trans ?_
  · refine (Comp.time_bind_le (t₁ := ((6 * (prim.C * ℓ ^ 2) : ℕ) : ℕ∞))
      (t₂ := (((752 * prim.C) * ℓ ^ 3 : ℕ) : ℕ∞))
      (fun ω => prim.time_nsqC_le hb'.2 ω) (fun _ n₂ _ ω'' => ?_) ω').trans ?_
    · split_ifs
      · exact (prim.time_lgAuxC_le _ _ ω'' w₁ w₂ _ hb.1 hb'.1 hb'.2).trans
          (by exact_mod_cast hfin)
      · exact (prim.time_lgAuxC_le _ _ ω'' w₂ w₁ _ hb.2 hb'.2 hb'.1).trans
          (by exact_mod_cast hfin)
    · exact_mod_cast le_rfl
  · exact_mod_cast (by omega : 6 * (prim.C * ℓ ^ 2) + (6 * (prim.C * ℓ ^ 2) +
      (752 * prim.C) * ℓ ^ 3) ≤ (752 * prim.C) * ℓ ^ 3 + 12 * (prim.C * ℓ ^ 2))

end Primitives

/-! ### The derived class `O(ln B₀)` for space (proof of Proposition 2.3(1), PDF p. 50)

"All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations and
`O(ln B₀)` space, giving total time `O((ln B₀)³)` and space `O(ln B₀)`." The loop overwrites its
state (`Comp.iterate`), so its space is the largest pass's space plus the state it reads
(`Comp.space_iterate_le`). `bits_le_of_nsq_le` turns a norm bound `B` into `2 lg B + 2` stored
bits; `space_lgAuxC_le` is the loop: space `≤ (4C + 44) · lg B₀`; `space_lgC_le` adds the two
squared norms of the ordering (`nsqC`, held during the loop): space `≤ (4C + 50) · lg B₀`. -/

namespace Primitives

variable (prim : Primitives)

/-- One pass, with the state it reads, runs in space `≤ (4C + 44) lg B₀`. -/
theorem space_lgPassC_le (B₀ : ℕ) {s : LgState} (hs : LgInv B₀ s) (ω : ℕ → Bool) :
    (Sized.bits s : ℕ∞) + (prim.lgPassC () s).space ω ≤ ((4 * prim.C + 44) * lg B₀ : ℕ) := by
  obtain ⟨w₁, w₂, b⟩ := s
  have hl : 1 ≤ lg B₀ := le_max_left _ _
  have hb1 : Sized.bits w₁ ≤ 2 * lg B₀ + 2 := bits_le_of_nsq_le hs.1
  have hb2 : Sized.bits w₂ ≤ 2 * lg B₀ + 2 := bits_le_of_nsq_le hs.2
  have hbs : Sized.bits ((w₁, w₂, b) : LgState) = Sized.bits w₁ + (Sized.bits w₂ + 1) := rfl
  have hsplit : (4 * prim.C + 44) * lg B₀ = 4 * (prim.C * lg B₀) + 44 * lg B₀ := by ring
  rw [hbs, hsplit]
  by_cases hstop : b = true ∨ w₁ = 0
  · simp only [Comp.space, prim.lgPassC_stop (s := (w₁, w₂, b)) hstop ω, Option.elim_some,
      add_zero]
    exact_mod_cast (by omega : Sized.bits w₁ + (Sized.bits w₂ + 1) ≤
      4 * (prim.C * lg B₀) + 44 * lg B₀)
  · push Not at hstop
    obtain ⟨hb, hw⟩ := hstop
    simp only [Bool.not_eq_true] at hb
    subst hb
    have hsp := (prim.detB_lgPassC_go hw hs.1 hs.2).space ω
    calc ((Sized.bits w₁ + (Sized.bits w₂ + 1) : ℕ) : ℕ∞) +
          (prim.lgPassC () (w₁, w₂, false)).space ω
        ≤ ((Sized.bits w₁ + (Sized.bits w₂ + 1) : ℕ) : ℕ∞) +
            ((4 * (prim.C * lg B₀) + 7 * (4 * lg B₀ + 1) : ℕ) : ℕ∞) := add_le_add le_rfl hsp
      _ ≤ ((4 * (prim.C * lg B₀) + 44 * lg B₀ : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : Sized.bits w₁ + (Sized.bits w₂ + 1) +
            (4 * (prim.C * lg B₀) + 7 * (4 * lg B₀ + 1)) ≤ 4 * (prim.C * lg B₀) + 44 * lg B₀)

/-- The loop's results satisfy the invariant. -/
theorem out_lgAuxC_inv (B₀ fuel : ℕ) {w₁ w₂ : ℤ × ℤ} (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) (x : (ℤ × ℤ) × (ℤ × ℤ))
    (hx : (prim.lgAuxC fuel w₁ w₂).out ω = some x) :
    nsq x.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq x.2 ≤ (B₀ : ℤ) ^ 2 := by
  rw [lgAuxC, Comp.out_bind] at hx
  obtain ⟨s, hs, hx⟩ := Option.bind_eq_some_iff.1 hx
  have hI := Comp.out_iterate_inv prim.lgPassC (LgInv B₀)
    (fun _ s hs ω s' h => by
      rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs) _ _ ⟨h₁, h₂⟩ _ s hs
  cases hx
  exact hI

/-- **The Lagrange–Gauss loop runs in space `O(ln B₀)`** (PDF p. 50): `≤ (4C + 44) lg B₀` when
both input vectors have norm `≤ B₀`. -/
theorem space_lgAuxC_le (B₀ fuel : ℕ) {w₁ w₂ : ℤ × ℤ} (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.lgAuxC fuel w₁ w₂).space ω ≤ ((4 * prim.C + 44) * lg B₀ : ℕ) := by
  have hl : 1 ≤ lg B₀ := le_max_left _ _
  refine Comp.space_bind_le (fun ω' => Comp.space_iterate_le prim.lgPassC (LgInv B₀) _
    (fun _ s hs ω s' h => by rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs)
    (fun _ s hs ω => prim.space_lgPassC_le B₀ hs ω) _ _ ⟨h₁, h₂⟩ ω') (fun ω' x hx ω'' => ?_) ω
  have hI := Comp.out_iterate_inv prim.lgPassC (LgInv B₀)
    (fun _ s hs ω s' h => by
      rw [prim.out_lgPassC] at h; cases h; exact lgPassV_inv hs) _ _ ⟨h₁, h₂⟩ _ x hx
  have hb1 := bits_le_of_nsq_le hI.1
  have hb2 := bits_le_of_nsq_le hI.2
  have hbs : Sized.bits x = Sized.bits x.1 + (Sized.bits x.2.1 + 1) := rfl
  have hsplit : (4 * prim.C + 44) * lg B₀ = 4 * (prim.C * lg B₀) + 44 * lg B₀ := by ring
  simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
  rw [hbs, hsplit]
  exact_mod_cast (by omega : Sized.bits x.1 + (Sized.bits x.2.1 + 1) ≤
    4 * (prim.C * lg B₀) + 44 * lg B₀)

/-- The results of `lgC` satisfy the invariant: both vectors have norm `≤ B₀` when both inputs
do. -/
theorem out_lgC_inv {B₀ : ℕ} {w₁ w₂ : ℤ × ℤ}
    (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2) (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool)
    (x : (ℤ × ℤ) × (ℤ × ℤ)) (hx : (prim.lgC w₁ w₂).out ω = some x) :
    nsq x.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq x.2 ≤ (B₀ : ℤ) ^ 2 := by
  rw [prim.out_lgC, Option.some.injEq] at hx
  subst hx
  have h0 := nsq_nonneg w₁
  have h0' := nsq_nonneg w₂
  unfold lagrangeGauss
  split_ifs
  · exact prim.out_lgAuxC_inv B₀ ((nsq w₁).toNat + 1) h₁ h₂ ω _
      (prim.out_lgAuxC _ _ _ (by omega) ω)
  · exact prim.out_lgAuxC_inv B₀ ((nsq w₂).toNat + 1) h₂ h₁ ω _
      (prim.out_lgAuxC _ _ _ (by omega) ω)

/-- **Lagrange–Gauss runs in space `O(ln B₀)`** (Proposition 2.3(1), PDF pp. 9, 50): at most
`(4C + 50) lg B₀` on every coin sequence, `B₀ = lgB0 w₁ w₂` the bound on the input norms: the
loop's `(4C + 44) lg B₀` with the two squared norms held, or one squared norm held while the other
is computed. -/
theorem space_lgC_le (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).space ω ≤ ((4 * prim.C + 50) * lg (lgB0 w₁ w₂) : ℕ) := by
  have hb := nsq_le_lgB0 w₁ w₂
  push_cast at hb
  set ℓ := lg (lgB0 w₁ w₂)
  have hl : 1 ≤ ℓ := one_le_lg _
  have e1 : (2 * prim.C + 4) * ℓ + 2 = 2 * (prim.C * ℓ) + 4 * ℓ + 2 := by ring
  have e2 : (4 * prim.C + 50) * ℓ = 4 * (prim.C * ℓ) + 50 * ℓ := by ring
  have e3 : (4 * prim.C + 44) * ℓ = 4 * (prim.C * ℓ) + 44 * ℓ := by ring
  unfold lgC
  refine Comp.space_bind_le (fun ω => (prim.space_nsqC_le hb.1 ω).trans
    (by exact_mod_cast (by omega : (2 * prim.C + 4) * ℓ + 2 ≤ (4 * prim.C + 50) * ℓ)))
    (fun _ n₁ hn₁ ω' => ?_) ω
  rw [prim.out_nsqC, Option.some.injEq] at hn₁
  subst hn₁
  have b1 := bits_nsq_le hb.1
  have hin : (prim.nsqC w₂ >>=ᶜ fun n₂ =>
      if nsq w₁ ≤ n₂ then prim.lgAuxC ((nsq w₁).toNat + n₂.toNat + 1) w₁ w₂
      else prim.lgAuxC ((nsq w₁).toNat + n₂.toNat + 1) w₂ w₁).space ω' ≤
      ((4 * (prim.C * ℓ) + 48 * ℓ - 1 : ℕ) : ℕ∞) := by
    refine Comp.space_bind_le (fun ω => (prim.space_nsqC_le hb.2 ω).trans
      (by exact_mod_cast (by omega : (2 * prim.C + 4) * ℓ + 2 ≤ 4 * (prim.C * ℓ) + 48 * ℓ - 1)))
      (fun _ n₂ hn₂ ω'' => ?_) ω'
    rw [prim.out_nsqC, Option.some.injEq] at hn₂
    subst hn₂
    have b2 := bits_nsq_le hb.2
    have hloop : (if nsq w₁ ≤ nsq w₂ then
        prim.lgAuxC ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₁ w₂
        else prim.lgAuxC ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₂ w₁).space ω'' ≤
        ((4 * prim.C + 44) * ℓ : ℕ) := by
      split_ifs
      · exact prim.space_lgAuxC_le _ _ hb.1 hb.2 ω''
      · exact prim.space_lgAuxC_le _ _ hb.2 hb.1 ω''
    calc (Sized.bits (nsq w₂) : ℕ∞) + _ ≤ ((2 * ℓ + 1 : ℕ) : ℕ∞) +
          (((4 * prim.C + 44) * ℓ : ℕ) : ℕ∞) := add_le_add (by exact_mod_cast b2) hloop
      _ ≤ ((4 * (prim.C * ℓ) + 48 * ℓ - 1 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : 2 * ℓ + 1 + (4 * prim.C + 44) * ℓ ≤
            4 * (prim.C * ℓ) + 48 * ℓ - 1)
  calc (Sized.bits (nsq w₁) : ℕ∞) + _ ≤ ((2 * ℓ + 1 : ℕ) : ℕ∞) +
        ((4 * (prim.C * ℓ) + 48 * ℓ - 1 : ℕ) : ℕ∞) := add_le_add (by exact_mod_cast b1) hin
    _ ≤ ((4 * prim.C + 50) * ℓ : ℕ) := by
        exact_mod_cast (by omega : 2 * ℓ + 1 + (4 * (prim.C * ℓ) + 48 * ℓ - 1) ≤
          (4 * prim.C + 50) * ℓ)

end Primitives


/-! ### Proposition 2.3(1) in the paper's form -/

/-- `‖v‖₂` for `v ∈ ℤ²`. -/
noncomputable def norm2 (v : ℤ × ℤ) : ℝ := Real.sqrt (nsq v)

/-- `B₀` of the Lagrange–Gauss program is at most `B₀ + 1` for any bound `B₀ ≥ 2` on the input
norms. -/
theorem lgB0_le {w₁ w₂ : ℤ × ℤ} {B₀ : ℕ} (hB₀ : 2 ≤ B₀) (h₁ : nsq w₁ ≤ (B₀ : ℤ) ^ 2)
    (h₂ : nsq w₂ ≤ (B₀ : ℤ) ^ 2) : lgB0 w₁ w₂ ≤ B₀ + 1 := by
  have hm : max (nsq w₁).toNat (nsq w₂).toNat ≤ B₀ ^ 2 := by
    refine max_le ?_ ?_
    · have := Int.toNat_le_toNat h₁; simpa using this
    · have := Int.toNat_le_toNat h₂; simpa using this
  have hs : Nat.sqrt (max (nsq w₁).toNat (nsq w₂).toNat) ≤ B₀ :=
    (Nat.sqrt_le_sqrt hm).trans (by rw [Nat.sqrt_eq'])
  unfold lgB0
  omega

/-- `det(x a + y b, x' a + y' b) = (x y' − y x') det(a, b)`. -/
theorem det2_comb (a b : ℤ × ℤ) (x y x' y' : ℤ) :
    det2 (x • a + y • b) (x' • a + y' • b) = (x * y' - y * x') * det2 a b := by
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Two bases of the same rank-2 lattice have the same `|det|`. -/
theorem det2_sq_eq_of_span {v₁ v₂ w₁ w₂ : ℤ × ℤ} (hind : det2 w₁ w₂ ≠ 0)
    (hspan : ∀ v, InSpan v₁ v₂ v ↔ InSpan w₁ w₂ v) : det2 v₁ v₂ ^ 2 = det2 w₁ w₂ ^ 2 := by
  obtain ⟨a₁, b₁, h₁⟩ := (hspan w₁).2 ⟨1, 0, by simp⟩
  obtain ⟨a₂, b₂, h₂⟩ := (hspan w₂).2 ⟨0, 1, by simp⟩
  obtain ⟨c₁, d₁, h₃⟩ := (hspan v₁).1 ⟨1, 0, by simp⟩
  obtain ⟨c₂, d₂, h₄⟩ := (hspan v₂).1 ⟨0, 1, by simp⟩
  have e1 : det2 w₁ w₂ = (a₁ * b₂ - b₁ * a₂) * det2 v₁ v₂ := by rw [h₁, h₂, det2_comb]
  have e2 : det2 v₁ v₂ = (c₁ * d₂ - d₁ * c₂) * det2 w₁ w₂ := by
    conv_lhs => rw [h₃, h₄]
    rw [det2_comb]
  have hk : (a₁ * b₂ - b₁ * a₂) * (c₁ * d₂ - d₁ * c₂) = 1 := by
    have : det2 w₁ w₂ * 1 = det2 w₁ w₂ * ((a₁ * b₂ - b₁ * a₂) * (c₁ * d₂ - d₁ * c₂)) := by
      conv_lhs => rw [e1, e2]
      ring
    exact (mul_left_cancel₀ hind this).symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with h | h <;> rw [e1, h] <;> ring

/-- **Proposition 2.3(1)** (PDF p. 9). Let `Λ = ℤw₁ + ℤw₂ ⊂ ℤ²` have rank 2 and
`max(‖w₁‖₂, ‖w₂‖₂) ≤ B₀` (`B₀ ≥ 2`). Lagrange–Gauss reduction (`lagrangeGauss`) computes a basis
`(v₁, v₂)` of `Λ` with `‖v₁‖₂ ≤ ‖v₂‖₂` and `|⟨v₁, v₂⟩| ≤ ½‖v₁‖₂²` (`LGReduced`), and the program
`Primitives.lgC` does so deterministically (the same output on every coin sequence) in time
`≤ 752C lg(B₀+1)³ + 12C lg(B₀+1)² = O((ln B₀)³)` and space `≤ (4C + 50) lg(B₀+1) = O(ln B₀)`, for
every `Primitives` with constant `C`. Every such basis obeys
`‖x₁v₁ + x₂v₂‖₂² ≥ ½(x₁²‖v₁‖₂² + x₂²‖v₂‖₂²)` for real `x₁, x₂`; `‖v₁‖₂ = λ₁(Λ)` (`v₁ ≠ 0` lies in
`Λ`, and no nonzero vector of `Λ` is shorter); `‖v₂‖₂ = λ₂(Λ)` (`v₁, v₂` are independent, and
every pair of independent vectors of `Λ` has one of norm `≥ ‖v₂‖₂`); and
`det(Λ) ≤ ‖v₁‖₂‖v₂‖₂ ≤ (2/√3) det(Λ)`, `det(Λ) = |det(w₁, w₂)|`. -/
theorem prop_2_3_1 (w₁ w₂ : ℤ × ℤ) (hind : det2 w₁ w₂ ≠ 0) (B₀ : ℕ) (hB₀ : 2 ≤ B₀)
    (hw : nsq w₁ ≤ (B₀ : ℤ) ^ 2 ∧ nsq w₂ ≤ (B₀ : ℤ) ^ 2) :
    (LGReduced (lagrangeGauss w₁ w₂).1 (lagrangeGauss w₁ w₂).2 ∧
      ∀ v, InSpan (lagrangeGauss w₁ w₂).1 (lagrangeGauss w₁ w₂).2 v ↔ InSpan w₁ w₂ v) ∧
    (∀ (prim : Primitives) (ω : ℕ → Bool),
      (prim.lgC w₁ w₂).out ω = some (lagrangeGauss w₁ w₂) ∧
      (prim.lgC w₁ w₂).time ω ≤
        ((752 * prim.C) * lg (B₀ + 1) ^ 3 + 12 * (prim.C * lg (B₀ + 1) ^ 2) : ℕ) ∧
      (prim.lgC w₁ w₂).space ω ≤ ((4 * prim.C + 50) * lg (B₀ + 1) : ℕ)) ∧
    ∀ v₁ v₂ : ℤ × ℤ, LGReduced v₁ v₂ → (∀ v, InSpan v₁ v₂ v ↔ InSpan w₁ w₂ v) →
      (∀ x₁ x₂ : ℝ, (x₁ ^ 2 * norm2 v₁ ^ 2 + x₂ ^ 2 * norm2 v₂ ^ 2) / 2 ≤
        (x₁ * v₁.1 + x₂ * v₂.1) ^ 2 + (x₁ * v₁.2 + x₂ * v₂.2) ^ 2) ∧
      (InSpan w₁ w₂ v₁ ∧ v₁ ≠ 0 ∧ ∀ v, InSpan w₁ w₂ v → v ≠ 0 → norm2 v₁ ≤ norm2 v) ∧
      (InSpan w₁ w₂ v₂ ∧ det2 v₁ v₂ ≠ 0 ∧ ∀ u₁ u₂, InSpan w₁ w₂ u₁ → InSpan w₁ w₂ u₂ →
        det2 u₁ u₂ ≠ 0 → norm2 v₂ ≤ max (norm2 u₁) (norm2 u₂)) ∧
      |(det2 w₁ w₂ : ℝ)| ≤ norm2 v₁ * norm2 v₂ ∧
      norm2 v₁ * norm2 v₂ ≤ 2 / Real.sqrt 3 * |(det2 w₁ w₂ : ℝ)| := by
  obtain ⟨hred, hspan, -⟩ := lagrangeGauss_spec w₁ w₂ hind
  have hlg : lg (lgB0 w₁ w₂) ≤ lg (B₀ + 1) := lg_mono (lgB0_le hB₀ hw.1 hw.2)
  refine ⟨⟨hred, hspan⟩, fun prim ω => ⟨prim.out_lgC w₁ w₂ ω, ?_, ?_⟩, ?_⟩
  · refine (prim.time_lgC_le w₁ w₂ ω).trans ?_
    have h3 := Nat.mul_le_mul_left (752 * prim.C) (Nat.pow_le_pow_left hlg 3)
    have h2 := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left prim.C (Nat.pow_le_pow_left hlg 2))
    exact_mod_cast Nat.add_le_add h3 h2
  · refine (prim.space_lgC_le w₁ w₂ ω).trans ?_
    exact_mod_cast Nat.mul_le_mul_left _ hlg
  intro v₁ v₂ hr hsp
  have hdet := det2_sq_eq_of_span hind hsp
  have hdv : det2 v₁ v₂ ≠ 0 := fun h => hind (by
    have : det2 w₁ w₂ ^ 2 = 0 := by rw [← hdet, h]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this)
  have hn : ∀ v : ℤ × ℤ, norm2 v ^ 2 = (nsq v : ℝ) := fun v =>
    Real.sq_sqrt (by exact_mod_cast nsq_nonneg v)
  have hle : ∀ u v : ℤ × ℤ, nsq u ≤ nsq v → norm2 u ≤ norm2 v := fun u v h =>
    Real.sqrt_le_sqrt (by exact_mod_cast h)
  have hv₁ : InSpan w₁ w₂ v₁ := (hsp v₁).1 ⟨1, 0, by simp⟩
  have hv₂ : InSpan w₁ w₂ v₂ := (hsp v₂).1 ⟨0, 1, by simp⟩
  have hv₁0 : v₁ ≠ 0 := by rintro rfl; exact hdv (by simp [det2])
  refine ⟨fun x₁ x₂ => ?_, ⟨hv₁, hv₁0, fun v hv hv0 => ?_⟩,
    ⟨hv₂, hdv, fun u₁ u₂ hu₁ hu₂ hu => ?_⟩, ?_, ?_⟩
  · have hb := lagrangeGauss_form_bound (nsq v₁ : ℝ) (nsq v₂) (ip v₁ v₂) x₁ x₂
      (by exact_mod_cast nsq_nonneg v₁) (by exact_mod_cast hr.le)
      (by
        have := hr.ip_le
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
        exact_mod_cast this)
    rw [hn, hn]
    refine hb.trans (le_of_eq ?_)
    simp only [nsq, ip]; push_cast; ring
  · obtain ⟨a, b, rfl⟩ := (hsp v).2 hv
    have hab : (a, b) ≠ (0, 0) := by
      rintro h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2] at hv0
      simp at hv0
    exact hle _ _ (hr.norm_ge_v1 a b hab)
  · obtain ⟨a₁, b₁, rfl⟩ := (hsp u₁).2 hu₁
    obtain ⟨a₂, b₂, rfl⟩ := (hsp u₂).2 hu₂
    by_cases hb₁ : b₁ = 0
    · have hb₂ : b₂ ≠ 0 := by
        rintro rfl; apply hu; rw [hb₁, det2_comb]; ring
      exact (hle _ _ (hr.norm_ge_v2 a₂ b₂ hb₂)).trans (le_max_right _ _)
    · exact (hle _ _ (hr.norm_ge_v2 a₁ b₁ hb₁)).trans (le_max_left _ _)
  · obtain ⟨-, h2⟩ := hr.det_sq_bounds
    rw [norm2, norm2, ← Real.sqrt_mul (by exact_mod_cast nsq_nonneg v₁),
      ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : ((det2 w₁ w₂ : ℤ) : ℝ) ^ 2 = ((det2 v₁ v₂ ^ 2 : ℤ) : ℝ) := by rw [hdet]; push_cast; ring
    rw [this]; exact_mod_cast h2
  · obtain ⟨h1, -⟩ := hr.det_sq_bounds
    rw [norm2, norm2, ← Real.sqrt_mul (by exact_mod_cast nsq_nonneg v₁)]
    rw [Real.sqrt_le_left (by positivity)]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : 0 < Real.sqrt 3 := by positivity
    have hd : ((det2 v₁ v₂ ^ 2 : ℤ) : ℝ) = ((det2 w₁ w₂ : ℤ) : ℝ) ^ 2 := by
      rw [hdet]; push_cast; ring
    have h1' : 3 * ((nsq v₁ : ℝ) * nsq v₂) ≤ 4 * ((det2 w₁ w₂ : ℤ) : ℝ) ^ 2 := by
      rw [← hd]; exact_mod_cast h1
    rw [mul_pow, div_pow, h3, sq_abs]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith

namespace Primitives

variable (prim : Primitives)

/-- **Step 3(b)'s Lagrange–Gauss runs in time `O((ln B₀)³)`** (Proposition 2.3(1),
`prop_2_3_1`), `B₀ ≥ 2` a bound on `‖(N, 0)‖₂`, `‖(z, 1)‖₂`, `N ≠ 0` (the sign normalisation is
free). -/
theorem time_lgOutC_le {N z : ℤ} (hN : N ≠ 0) {B₀ : ℕ} (hB₀ : 2 ≤ B₀)
    (hw : nsq (N, 0) ≤ (B₀ : ℤ) ^ 2 ∧ nsq (z, 1) ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.lgOutC N z).time ω ≤
      ((752 * prim.C) * lg (B₀ + 1) ^ 3 + 12 * (prim.C * lg (B₀ + 1) ^ 2) : ℕ) := by
  have h := ((prop_2_3_1 (N, 0) (z, 1) (by simp [det2, hN]) B₀ hB₀ hw).2.1 prim (evens ω)).2.1
  simp only [lgOutC, Comp.time, Comp.bind_eq, Comp.bindRest] at h ⊢
  rcases hc : prim.lgC (N, 0) (z, 1) (evens ω) with _ | ⟨x, k⟩
  · rw [hc] at h
    simp only [Option.elim_none, top_le_iff] at h
    exact absurd h (by exact_mod_cast ENat.natCast_ne_top _)
  · rw [hc] at h; simpa [Comp.pure] using h

/-- **Step 3(b)'s Lagrange–Gauss runs in space `O(ln B₀)`** (Proposition 2.3(1), `prop_2_3_1`):
`≤ (4C + 50) lg(B₀ + 1)`, `B₀ ≥ 2` a bound on `‖(N, 0)‖₂`, `‖(z, 1)‖₂`, `N ≠ 0`; the output
pair, held at the end, has norms `≤ B₀` too (the sign normalisation is free). -/
theorem space_lgOutC_le {N z : ℤ} (hN : N ≠ 0) {B₀ : ℕ} (hB₀ : 2 ≤ B₀)
    (hw : nsq (N, 0) ≤ (B₀ : ℤ) ^ 2 ∧ nsq (z, 1) ≤ (B₀ : ℤ) ^ 2) (ω : ℕ → Bool) :
    (prim.lgOutC N z).space ω ≤ ((4 * prim.C + 50) * lg (B₀ + 1) : ℕ) := by
  set ℓ := lg (B₀ + 1)
  have hl : 1 ≤ ℓ := le_max_left _ _
  have hspc := fun ω' =>
    ((prop_2_3_1 (N, 0) (z, 1) (by simp [det2, hN]) B₀ hB₀ hw).2.1 prim ω').2.2
  refine Comp.space_bind_le hspc (fun ω' x hx ω'' => ?_) ω
  have hI : nsq x.1 ≤ ((B₀ + 1 : ℕ) : ℤ) ^ 2 ∧ nsq x.2 ≤ ((B₀ + 1 : ℕ) : ℤ) ^ 2 := by
    have h1 : (B₀ : ℤ) ^ 2 ≤ ((B₀ + 1 : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    exact prim.out_lgC_inv (hw.1.trans h1) (hw.2.trans h1) ω' x hx
  have hb1 := bits_le_of_nsq_le hI.1
  have hb2 := bits_le_of_nsq_le hI.2
  have hbs : Sized.bits x = Sized.bits x.1 + Sized.bits x.2 := rfl
  have hsplit : (4 * prim.C + 50) * ℓ = 4 * (prim.C * ℓ) + 50 * ℓ := by ring
  simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
  rw [hbs, hsplit]
  exact_mod_cast (by omega : Sized.bits x.1 + Sized.bits x.2 ≤ 4 * (prim.C * ℓ) + 50 * ℓ)

end Primitives

/-! ### The non-skewness reduction of Lemma 3.6(2) (proof, PDF p. 25)

"Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` to obtain a reduced basis
`(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space": for `r < q ≤ N` the input
norms are `≤ q + 1` (`lgB0_basis_le`), so Proposition 2.3(1)'s `O((ln B₀)³)` and `O(ln B₀)`
(`time_lgC_le`, `space_lgC_le`) give `≤ 6064 C (lg N)³` time and `≤ 2(4C + 50) lg N` space. -/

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

/-- `lg (n + 1) ≤ lg n + 1`. -/
theorem lg_succ_le (n : ℕ) : lg (n + 1) ≤ lg n + 1 := by
  have h : (n + 1).size ≤ n.size + 1 :=
    Nat.size_le.2 (by have := Nat.lt_size_self n; rw [pow_succ]; omega)
  unfold lg
  omega

/-- `lg B₀ ≤ 2 lg N` for that basis, `r < q ≤ N`. -/
theorem lg_lgB0_basis_le {q r N : ℕ} (hr : r < q) (hq : q ≤ N) :
    lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ≤ 2 * lg N := by
  have h1 := lg_mono (lgB0_basis_le hr)
  have h2 := lg_succ_le q
  have h3 := lg_mono hq
  have h4 := one_le_lg q
  omega

namespace Primitives

variable (prim : Primitives)

/-- **The reduced basis of Lemma 3.6(2) in `O((ln N)³)` time** (proof, PDF p. 25):
`≤ 6064 C (lg N)³` for `r < q ≤ N`. -/
theorem time_lgC_basis_le {q r N : ℕ} (hr : r < q) (hq : q ≤ N)
    (ω : ℕ → Bool) :
    (prim.lgC ((q : ℤ), 0) ((r : ℤ), 1)).time ω ≤ ((6064 * prim.C) * lg N ^ 3 : ℕ) := by
  refine (prim.time_lgC_le _ _ ω).trans ?_
  have h := lg_lgB0_basis_le hr hq
  set ℓ := lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1))
  have hl := one_le_lg N
  have h3 : prim.C * ℓ ^ 3 ≤ prim.C * (2 * lg N) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
  have h2 : prim.C * ℓ ^ 2 ≤ prim.C * (2 * lg N) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  have h23 : prim.C * lg N ^ 2 ≤ prim.C * lg N ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by norm_num))
  have e3 : prim.C * (2 * lg N) ^ 3 = 8 * (prim.C * lg N ^ 3) := by ring
  have e2 : prim.C * (2 * lg N) ^ 2 = 4 * (prim.C * lg N ^ 2) := by ring
  have e4 : (752 * prim.C) * ℓ ^ 3 = 752 * (prim.C * ℓ ^ 3) := by ring
  have e80 : (6064 * prim.C) * lg N ^ 3 = 6064 * (prim.C * lg N ^ 3) := by ring
  exact_mod_cast (show (752 * prim.C) * ℓ ^ 3 + 12 * (prim.C * ℓ ^ 2) ≤
    (6064 * prim.C) * lg N ^ 3 by omega)

/-- **The reduced basis of Lemma 3.6(2) in `O(ln N)` space** (proof, PDF p. 25):
`≤ 2(4C + 50) lg N` for `r < q ≤ N`. -/
theorem space_lgC_basis_le {q r N : ℕ} (hr : r < q) (hq : q ≤ N)
    (ω : ℕ → Bool) :
    (prim.lgC ((q : ℤ), 0) ((r : ℤ), 1)).space ω ≤ ((2 * (4 * prim.C + 50)) * lg N : ℕ) := by
  refine (prim.space_lgC_le _ _ ω).trans ?_
  have h := lg_lgB0_basis_le hr hq
  have : (4 * prim.C + 50) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1)) ≤ (2 * (4 * prim.C + 50)) * lg N :=
    calc (4 * prim.C + 50) * lg (lgB0 ((q : ℤ), 0) ((r : ℤ), 1))
        ≤ (4 * prim.C + 50) * (2 * lg N) := Nat.mul_le_mul_left _ h
      _ = (2 * (4 * prim.C + 50)) * lg N := by ring
  exact_mod_cast this

end Primitives

end IntegerFactorization
