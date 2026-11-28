import IntegerFactorization.Prop23
import IntegerFactorization.CostModel

/-!
# Lagrange–Gauss reduction as a computation (Proposition 2.3(1), PDF pp. 8, 50)

Definition 6.1, Step 3(b) (PDF p. 45): "Run Lagrange–Gauss reduction (Proposition 2.3(1)) on
`L_{w_m}` … to find a shortest nonzero vector `(x₁, y₁)` with `x₁ > 0`."

The paper derives the cost from the loop (Proof of Prop. 2.3(1), PDF p. 50): "repeat: set
`k := ⌊⟨w₁, w₂⟩/‖w₁‖₂² + ½⌋` and `w₂′ := w₂ − k w₁` … If `‖w₂′‖₂ ≥ ‖w₁‖₂`, halt and return
`(w₁, w₂′)`; otherwise swap … each step takes `O((ln B₀)²)` bit operations … giving total time
`O((ln B₀)³)`". So it is written as that loop over the charged §2.1 arithmetic primitives
(`mul`, `add`, `divmod`), and the costs add up (charging rule: a derived cost is a loop of
primitives). Comparisons and negations are control flow and data movement (free).

The loop's values are the repository's `lagrangeGauss` (`Lattice2.lean`), whose correctness is
Proposition 2.3(1) (`lagrangeGauss_spec`): `out_lgAuxC`, `out_lgOutC`.

The recursion carries a natural-number bound `fuel` only so that Lean accepts it as terminating
(the loop's own termination is the strict decrease of `‖w₁‖²` at every swap); the bound used
always exceeds the number of iterations (`out_lgAuxC`), so it is never reached and is not part of
the algorithm.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- `⟨v, w⟩ = v₁w₁ + v₂w₂`: two multiplications and an addition. -/
noncomputable def ipC (v w : ℤ × ℤ) : Comp ℤ :=
  (prim.mul v.1 w.1).run >>=ᶜ fun a => (prim.mul v.2 w.2).run >>=ᶜ fun b => (prim.add a b).run

/-- `‖v‖² = ⟨v, v⟩`. -/
noncomputable def nsqC (v : ℤ × ℤ) : Comp ℤ := prim.ipC v v

/-- `⌊p/q + ½⌋ = (2p + q) div 2q` (`roundDiv`; `0` when `q = 0`, as `Int` division). -/
noncomputable def roundDivC (p q : ℤ) : Comp ℤ :=
  (prim.mul 2 p).run >>=ᶜ fun a => (prim.add a q).run >>=ᶜ fun b =>
  (prim.mul 2 q).run >>=ᶜ fun c =>
    if h : c = 0 then Comp.pure 0 else (prim.divmod b c h).run >>=ᶜ fun r => Comp.pure r.1

/-- `w₂ − k w₁`: two multiplications and two additions (of the negated products). -/
noncomputable def subMulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  (prim.mul k w₁.1).run >>=ᶜ fun a => (prim.mul k w₁.2).run >>=ᶜ fun b =>
  (prim.add w₂.1 (-a)).run >>=ᶜ fun x => (prim.add w₂.2 (-b)).run >>=ᶜ fun y => Comp.pure (x, y)

/-- The Lagrange–Gauss loop from an ordered pair `(w₁, w₂)` (PDF p. 50). -/
noncomputable def lgAuxC : ℕ → ℤ × ℤ → ℤ × ℤ → Comp ((ℤ × ℤ) × (ℤ × ℤ))
  | 0, w₁, w₂ => Comp.pure (w₁, w₂)
  | fuel + 1, w₁, w₂ =>
    if w₁ = 0 then Comp.pure (w₁, w₂) else
    prim.nsqC w₁ >>=ᶜ fun n₁ => prim.ipC w₁ w₂ >>=ᶜ fun i => prim.roundDivC i n₁ >>=ᶜ fun k =>
    prim.subMulC k w₁ w₂ >>=ᶜ fun w₂' => prim.nsqC w₂' >>=ᶜ fun n₂ =>
      if n₁ ≤ n₂ then Comp.pure (w₁, w₂')
      else if w₂' = 0 then Comp.pure (w₁, w₂')
      else lgAuxC fuel w₂' w₁

/-- Lagrange–Gauss on a basis `(w₁, w₂)`: order the input so `‖w₁‖ ≤ ‖w₂‖`, then loop. -/
noncomputable def lgC (w₁ w₂ : ℤ × ℤ) : Comp ((ℤ × ℤ) × (ℤ × ℤ)) :=
  prim.nsqC w₁ >>=ᶜ fun a => prim.nsqC w₂ >>=ᶜ fun b =>
    if a ≤ b then prim.lgAuxC ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₁ w₂
    else prim.lgAuxC ((nsq w₁).toNat + (nsq w₂).toNat + 1) w₂ w₁

/-- Step 3(b)'s blind smoothing: a shortest nonzero vector of `L_z = {(x, y) : x ≡ z y (mod N)}`
from the basis `(N, 0), (z, 1)`, with sign flipped if its first coordinate is negative. -/
noncomputable def lgOutC (N z : ℤ) : Comp (ℤ × ℤ) :=
  prim.lgC (N, 0) (z, 1) >>=ᶜ fun r => Comp.pure (if r.1.1 < 0 then -r.1 else r.1)

/-! ### Values -/

theorem out_pure {α : Type} (a : α) (ω : ℕ → Bool) : (Comp.pure a).out ω = some a := rfl

theorem out_ipC (v w : ℤ × ℤ) (ω : ℕ → Bool) : (prim.ipC v w).out ω = some (ip v w) := by
  simp [ipC, Comp.out_bind, DetCost.out_run, ip]

theorem out_nsqC (v : ℤ × ℤ) (ω : ℕ → Bool) : (prim.nsqC v).out ω = some (nsq v) := by
  rw [nsqC, out_ipC]; simp [ip, nsq, sq]

theorem out_roundDivC (p q : ℤ) (ω : ℕ → Bool) :
    (prim.roundDivC p q).out ω = some (roundDiv p q) := by
  simp only [roundDivC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  split_ifs with h
  · have hq : q = 0 := by omega
    simp [Comp.out, Comp.pure, roundDiv, hq]
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, out_pure, roundDiv]

theorem out_subMulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.subMulC k w₁ w₂).out ω = some (w₂ - k • w₁) := by
  simp only [subMulC, Comp.out_bind, DetCost.out_run, Option.bind_some, out_pure]
  congr 1

/-- The loop computes `lagrangeGaussAux` when the bound exceeds `‖w₁‖²`. -/
theorem out_lgAuxC : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (nsq w₁).toNat < fuel →
    ∀ ω, (prim.lgAuxC fuel w₁ w₂).out ω = some (lagrangeGaussAux w₁ w₂)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, w₁, w₂, h, ω => by
    rw [lagrangeGaussAux.eq_1]
    by_cases hw : w₁ = 0
    · simp [lgAuxC, hw, out_pure]
    · simp only [lgAuxC, hw, ite_false, dite_false, Comp.out_bind, out_nsqC, out_ipC,
        out_roundDivC, out_subMulC, Option.bind_some]
      have hs : w₂ - roundDiv (ip w₁ w₂) (nsq w₁) • w₁ = sizeReduce w₁ w₂ := rfl
      rw [hs]
      by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
      · simp [h1, out_pure]
      · by_cases h2 : sizeReduce w₁ w₂ = 0
        · simp [h2, out_pure]
        · simp only [h1, h2, ite_false, dite_false]
          apply out_lgAuxC fuel
          have := nsq_nonneg (sizeReduce w₁ w₂)
          omega

theorem out_lgC (w₁ w₂ : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.lgC w₁ w₂).out ω = some (lagrangeGauss w₁ w₂) := by
  simp only [lgC, Comp.out_bind, out_nsqC, Option.bind_some, lagrangeGauss]
  split_ifs
  · exact prim.out_lgAuxC _ _ _ (by omega) _
  · exact prim.out_lgAuxC _ _ _ (by omega) _

/-- **Step 3(b)'s Lagrange–Gauss returns `lgOut N z`** (Proposition 2.3(1)). -/
theorem out_lgOutC (N z : ℤ) (ω : ℕ → Bool) : (prim.lgOutC N z).out ω = some (lgOut N z) := by
  simp only [lgOutC, Comp.out_bind, out_lgC, Option.bind_some, out_pure, lgOut]

/-! ### Measurability and halting (no coins are read) -/

theorem meas_ipC (v w : ℤ × ℤ) : (prim.ipC v w).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    DetCost.meas_run _

theorem meas_roundDivC (p q : ℤ) : (prim.roundDivC p q).Meas := by
  refine Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun c => ?_
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem meas_subMulC (k : ℤ) (w₁ w₂ : ℤ × ℤ) : (prim.subMulC k w₁ w₂).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_pure _

theorem meas_lgAuxC : ∀ (fuel : ℕ) (w₁ w₂ : ℤ × ℤ), (prim.lgAuxC fuel w₁ w₂).Meas
  | 0, _, _ => Comp.meas_pure _
  | fuel + 1, w₁, w₂ => by
    unfold lgAuxC
    split_ifs
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (prim.meas_ipC _ _) fun _ => Comp.meas_bind (prim.meas_ipC _ _)
        fun _ => Comp.meas_bind (prim.meas_roundDivC _ _) fun _ =>
          Comp.meas_bind (prim.meas_subMulC _ _ _) fun _ =>
            Comp.meas_bind (prim.meas_ipC _ _) fun _ => ?_
      split_ifs
      · exact Comp.meas_pure _
      · exact Comp.meas_pure _
      · exact meas_lgAuxC fuel _ _

theorem meas_lgOutC (N z : ℤ) : (prim.lgOutC N z).Meas := by
  refine Comp.meas_bind ?_ fun _ => Comp.meas_pure _
  refine Comp.meas_bind (prim.meas_ipC _ _) fun _ => Comp.meas_bind (prim.meas_ipC _ _) fun _ => ?_
  split_ifs
  · exact prim.meas_lgAuxC _ _ _
  · exact prim.meas_lgAuxC _ _ _

theorem halts_lgOutC (N z : ℤ) : (prim.lgOutC N z).Halts := by
  intro ω
  have := prim.out_lgOutC N z ω
  simp only [Comp.out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

end Primitives

end IntegerFactorization
