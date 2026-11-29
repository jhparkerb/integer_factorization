import IntegerFactorization.Prop23
import IntegerFactorization.CostModel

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

The recursion carries a natural-number bound `fuel` only so that Lean accepts it as terminating
(the loop's own termination is the strict decrease of `‖w₁‖²` at every swap); the bound used
always exceeds the number of iterations (`out_lgAuxC`), so it is never reached and is not part of
the algorithm.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-- `B₀`: an integer `≥ 2` bounding the norms of both input vectors (Proposition 2.3(1), PDF
p. 9: "`max(‖w₁‖₂, ‖w₂‖₂) ≤ B₀` (`B₀ ≥ 2`)"). -/
def lgB0 (w₁ w₂ : ℤ × ℤ) : ℕ := max 2 (Nat.sqrt (max (nsq w₁).toNat (nsq w₂).toNat) + 1)

namespace Primitives

variable (prim : Primitives)

/-- One Lagrange–Gauss step, at its stated cost (PDF p. 50: "each step takes `O((ln B₀)²)` bit
operations and `O(ln B₀)` space"): it returns the size-reduced vector `w₂′ = w₂ − k w₁`. -/
noncomputable def lgStepC (B₀ : ℕ) (w₁ w₂ : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  Comp.charge (prim.C * lg B₀ ^ 2 : ℕ) (prim.C * lg B₀ : ℕ) (sizeReduce w₁ w₂)

/-- The Lagrange–Gauss loop from an ordered pair `(w₁, w₂)` (PDF p. 50). -/
noncomputable def lgAuxC (B₀ : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ → Comp ((ℤ × ℤ) × (ℤ × ℤ))
  | 0, w₁, w₂ => Comp.pure (w₁, w₂)
  | fuel + 1, w₁, w₂ =>
    if w₁ = 0 then Comp.pure (w₁, w₂) else
    prim.lgStepC B₀ w₁ w₂ >>=ᶜ fun w₂' =>
      if nsq w₁ ≤ nsq w₂' then Comp.pure (w₁, w₂') else
      if w₂' = 0 then Comp.pure (w₁, w₂') else lgAuxC B₀ fuel w₂' w₁

/-- Lagrange–Gauss on a basis `(w₁, w₂)`: order the input so `‖w₁‖ ≤ ‖w₂‖`, then loop. -/
noncomputable def lgC (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  if nsq w₁ ≤ nsq w₂ then prim.lgAuxC (lgB0 w₁ w₂) ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₁ w₂
  else prim.lgAuxC (lgB0 w₁ w₂) ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₂ w₁

/-- Step 3(b)'s blind smoothing: a shortest nonzero vector of `L_z = {(x, y) : x ≡ z y (mod N)}`
from the basis `(N, 0), (z, 1)`, with sign flipped if its first coordinate is negative. -/
noncomputable def lgOutC (N z : ℤ) : Comp (ℤ × ℤ) :=
  prim.lgC (N, 0) (z, 1) >>=ᶜ fun r => Comp.pure (if r.1.1 < 0 then -r.1 else r.1)

/-! ### Values -/

theorem out_pure {α : Type} (a : α) (ω : ℕ → Bool) : (Comp.pure a).out ω = some a := rfl

theorem out_lgStepC (B₀ : ℕ) (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgStepC B₀ w₁ w₂).out ω = some (sizeReduce w₁ w₂) := rfl

/-- The loop computes `lagrangeGaussAux` when the bound exceeds `‖w₁‖²`. -/
theorem out_lgAuxC (B₀ : ℕ) : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (nsq w₁).toNat < fuel →
    ∀ ω, (prim.lgAuxC B₀ fuel w₁ w₂).out ω = some (lagrangeGaussAux w₁ w₂)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, w₁, w₂, h, ω => by
    rw [lagrangeGaussAux.eq_1]
    by_cases hw : w₁ = 0
    · simp [lgAuxC, hw, out_pure]
    · simp only [lgAuxC, hw, ite_false, dite_false, Comp.out_bind, out_lgStepC,
        Option.bind_some]
      by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
      · simp [h1, out_pure]
      · by_cases h2 : sizeReduce w₁ w₂ = 0
        · simp [h2, out_pure]
        · simp only [h1, h2, ite_false, dite_false]
          apply out_lgAuxC B₀ fuel
          have := nsq_nonneg (sizeReduce w₁ w₂)
          omega

theorem out_lgC (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).out ω = some (lagrangeGauss w₁ w₂) := by
  unfold lgC lagrangeGauss
  by_cases h : nsq w₁ ≤ nsq w₂
  · simp only [h, ite_true]
    exact prim.out_lgAuxC _ _ _ _ (by omega) _
  · simp only [h, ite_false]
    exact prim.out_lgAuxC _ _ _ _ (by omega) _

/-- **Step 3(b)'s Lagrange–Gauss returns `lgOut N z`** (Proposition 2.3(1)). -/
theorem out_lgOutC (N z : ℤ) (ω : ℕ → Bool) : (prim.lgOutC N z).out ω = some (lgOut N z) := by
  simp only [lgOutC, Comp.out_bind, out_lgC, Option.bind_some, lgOut]
  rfl

/-! ### Measurability and halting (no coins are read) -/

theorem meas_lgAuxC (B₀ : ℕ) : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (prim.lgAuxC B₀ fuel w₁ w₂).Meas
  | 0, _, _ => Comp.meas_pure _
  | fuel + 1, w₁, w₂ => by
    unfold lgAuxC
    split_ifs
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (Comp.meas_charge _ _ _) fun w₂' => ?_
      split_ifs
      · exact Comp.meas_pure _
      · exact Comp.meas_pure _
      · exact meas_lgAuxC B₀ fuel _ _

theorem meas_lgC (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).Meas := by
  unfold lgC
  split_ifs
  · exact prim.meas_lgAuxC _ _ _ _
  · exact prim.meas_lgAuxC _ _ _ _

theorem meas_lgOutC (N z : ℤ) : (prim.lgOutC N z).Meas :=
  Comp.meas_bind (prim.meas_lgC _ _) fun _ => Comp.meas_pure _

theorem halts_lgOutC (N z : ℤ) : (prim.lgOutC N z).Halts := by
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

The paper's space bound `O(ln B₀)` is not derived here: in the cost model each pass's vector is
held (`Comp.bind` charges `bits x` for the whole continuation), so the space of the loop as
written is the sum over the passes (see `docs/plans/costs.md`, section D). -/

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

/-- One step, then the rest: the time of a bind after a charge. -/
theorem time_charge_bind {α β : Type} [Sized α] (t s : ℕ∞) (v : α) (f : α → Comp β)
    (ω : ℕ → Bool) : (Comp.charge t s v >>=ᶜ f).time ω = t + (f v).time (odds ω) := by
  simp only [Comp.time, Comp.bind_eq, Comp.bindRest, Comp.charge, Option.bind_some]
  rcases f v (odds ω) with _ | ⟨x, k⟩ <;> simp

namespace Primitives

variable (prim : Primitives)

/-- **The iteration cap times the per-step charge** (PDF p. 50): from `(w₁, w₂)` with
`‖w₁‖² ≤ M`, the loop takes at most `2 + log₃ M` steps, each charged `C (lg B₀)²`. -/
theorem time_lgAuxC_le (B₀ : ℕ) : ∀ (fuel : ℕ) (ω : ℕ → Bool) (w₁ w₂ : ℤ × ℤ) (M : ℕ),
    nsq w₁ ≤ M → (prim.lgAuxC B₀ fuel w₁ w₂).time ω ≤
      ((2 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ)
  | 0, ω, _, _, _, _ => by simp [lgAuxC, Comp.time, Comp.pure]
  | fuel + 1, ω, w₁, w₂, M, hM => by
    by_cases hw : w₁ = 0
    · simp [lgAuxC, hw, Comp.time, Comp.pure]
    rw [lgAuxC, ite_eq_right hw, lgStepC, time_charge_bind]
    by_cases g₁ : LgGo w₁ w₂
    · rw [ite_eq_right g₁.1, ite_eq_right g₁.2]
      -- the rest of the loop, from `(w₂′, w₁)`
      have hrest : (prim.lgAuxC B₀ fuel (sizeReduce w₁ w₂) w₁).time (odds ω) ≤
          ((1 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) := by
        rcases fuel with _ | fuel
        · simp [lgAuxC, Comp.time, Comp.pure]
        by_cases g₂ : LgGo (sizeReduce w₁ w₂) w₁
        · have h3 := lg_shrink hw g₁ g₂
          have hv0 : 0 < nsq (sizeReduce w₁ w₂) :=
            lt_of_le_of_ne (nsq_nonneg _) (fun h => g₁.2 (nsq_eq_zero.1 h.symm))
          have hM3 : nsq (sizeReduce w₁ w₂) ≤ ((M / 3 : ℕ) : ℤ) := by
            have : 3 * nsq (sizeReduce w₁ w₂) ≤ (M : ℤ) := h3.trans hM
            omega
          have hM3' : 3 ≤ M := by omega
          have hlog : Nat.log 3 (M / 3) + 1 = Nat.log 3 M := by
            rw [Nat.log_div_base]
            exact Nat.sub_add_cancel (Nat.log_pos (by norm_num) hM3')
          refine (time_lgAuxC_le B₀ (fuel + 1) (odds ω) _ w₁ (M / 3) hM3).trans ?_
          rw [← hlog]
          exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        · rw [lgAuxC, ite_eq_right g₁.2, lgStepC, time_charge_bind]
          by_cases hh : nsq (sizeReduce w₁ w₂) ≤ nsq (sizeReduce (sizeReduce w₁ w₂) w₁)
          · rw [ite_eq_left hh]
            simp only [Comp.time, Comp.pure, Option.elim_some, add_zero]
            exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
          · have hz : sizeReduce (sizeReduce w₁ w₂) w₁ = 0 := by
              by_contra hz; exact g₂ ⟨hh, hz⟩
            rw [ite_eq_right hh, ite_eq_left hz]
            simp only [Comp.time, Comp.pure, Option.elim_some, add_zero]
            exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
      calc (((prim.C * lg B₀ ^ 2 : ℕ) : ℕ∞)) +
            (prim.lgAuxC B₀ fuel (sizeReduce w₁ w₂) w₁).time (odds ω)
          ≤ ((prim.C * lg B₀ ^ 2 : ℕ) : ℕ∞) + ((1 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) :=
            add_le_add le_rfl hrest
        _ = ((2 + Nat.log 3 M) * (prim.C * lg B₀ ^ 2) : ℕ) := by push_cast; ring
    · by_cases hh : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
      · rw [ite_eq_left hh]
        simp only [Comp.time, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
      · have hz : sizeReduce w₁ w₂ = 0 := by by_contra hz; exact g₁ ⟨hh, hz⟩
        rw [ite_eq_right hh, ite_eq_left hz]
        simp only [Comp.time, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)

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
theorem time_lgC_le (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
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
theorem time_lgOutC_le (N z : ℤ) (ω : ℕ → Bool) :
    (prim.lgOutC N z).time ω ≤ ((4 * prim.C) * lg (lgB0 (N, 0) (z, 1)) ^ 3 : ℕ) := by
  have h := prim.time_lgC_le (N, 0) (z, 1) (evens ω)
  simp only [lgOutC, Comp.time, Comp.bind_eq, Comp.bindRest] at h ⊢
  rcases hc : prim.lgC (N, 0) (z, 1) (evens ω) with _ | ⟨x, k⟩
  · rw [hc] at h
    simp only [Option.elim_none, top_le_iff] at h
    exact absurd h (by exact_mod_cast ENat.natCast_ne_top _)
  · rw [hc] at h; simpa [Comp.pure] using h

end Primitives

end IntegerFactorization
