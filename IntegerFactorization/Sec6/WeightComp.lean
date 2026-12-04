module

public import IntegerFactorization.Sec6.RadiusDraw
public import IntegerFactorization.Sec3.WeightMultinomial
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# `w̃_{y₁,u₀}(n)` from the prime factorization of `n`, by §2.1 arithmetic (Lemma 3.5(1))

Lemma 3.5(1) (PDF p. 18): "Given the complete prime factorization of `n ∈ [1, N]`, the exact
reduced fraction `w̃_{y₁,u₀}(n)` is deterministically computable in `(ln N)^{O(1)}` bit operations
and `(ln N)^{O(1)}` space". Its proof (PDF p. 19) gives the algorithm: "If `P⁺(n) > y₁`, then
`w_{y₁,u₀}(n) = 0`. Otherwise write `n = M_sm ∏_{q∈P(y₁)} q^{e_q}` with `P⁺(M_sm) ≤ y₁/2`, and set
`E := ∑_{q∈P(y₁)} e_q`. … if `M_sm = 1`, then … `w̃_{y₁,u₀}(n) = 1_{E=4u₀}/∏_{q∈P(y₁)} (e_q!)`; if
`M_sm > 1`, then … `w̃_{y₁,u₀}(n) = 1_{M_sm∈I(y₁)} 1_{E=4u₀−1}/(4u₀ ∏_{q∈P(y₁)} (e_q!))`."

`wtC` runs it over the list `(p, e)` of the factorization (the overwrite loop `Comp.iterate`,
`wtPass`), with every arithmetic operation a §2.1 primitive at its §2.1 cost: `p^e` by `powC`
(`e` `mul`) and `M_sm` by `mul` for `p ≤ y/2`; `E` by `add` and `e!` by `e` `mul` (`factC`), their
product by `mul`, for `y/2 < p ≤ y`; then `4u₀` by `mul`, `E + 1` by `add` and `4u₀ ∏ (e_q!)` by
`mul`. The comparisons `y < p`, `p ≤ y/2`, `y/2 < M_sm ≤ y`, `M_sm = 1`, `E = 4u₀`, `E + 1 = 4u₀`
are not charged (`docs/costs.md` §A: comparisons, and the halving `y/2` fed only to a comparison).
The fraction has numerator `1` or `0`, so it is reduced as computed: no gcd is needed.

## Statements
* `out_wtC`: `wtC` returns `wtFrac` on every coin sequence; `ok_wtC`.
* `foldl_wtStep`: the state after the passes is `(M_sm, E, ∏ e_q!, P⁺(n) ≤ y)` read off the list.
* `wtFrac` on the factorization of `n` is `w̃_{y,u₀}(n)` (`wtFrac_facList`,
  Sec6/DescentTreeChecks.lean, from `wt_eq_inv_prod_factorial`); its cost is `detB_wtC`
  (Sec6/WeightCost.lean).
-/

namespace IntegerFactorization

open Nat
open scoped _root_.IntegerFactorization.Comp

/-- The value of one pass of `wtC` on the entry `(p, e)` of the factorization, on the state
`(M_sm, E, ∏ e_q!, P⁺(n) ≤ y)` so far. -/
def wtStep (y : ℕ) (pe : ℕ × ℕ) (s : ℤ × ℤ × ℤ × Bool) : ℤ × ℤ × ℤ × Bool :=
  if (y : ℤ) < pe.1 then (s.1, s.2.1, s.2.2.1, false)
  else if (pe.1 : ℤ) ≤ (y : ℤ) / 2 then (s.1 * (pe.1 : ℤ) ^ pe.2, s.2.1, s.2.2.1, s.2.2.2)
  else (s.1, s.2.1 + pe.2, s.2.2.1 * (pe.2 ! : ℤ), s.2.2.2)

/-- The fraction `wtC` returns on the factorization list `fl`: `(numerator, denominator)`. -/
def wtFrac (y u : ℕ) (fl : List (ℕ × ℕ)) : ℕ × ℕ :=
  let s := fl.foldl (fun s pe => wtStep y pe s) (1, 0, 1, true)
  if s.2.2.2 then
    if s.1 = 1 then
      (if s.2.1 = 4 * (u : ℤ) then (1, s.2.2.1.toNat) else (0, 1))
    else if (y : ℤ) / 2 < s.1 ∧ s.1 ≤ y then
      (if s.2.1 + 1 = 4 * (u : ℤ) then (1, (4 * (u : ℤ) * s.2.2.1).toNat) else (0, 1))
    else (0, 1)
  else (0, 1)

/-- The fold of `wtStep` over a list: the product of the `p^e` with `p ≤ y/2`, the sum of the `e`
and the product of the `e!` with `y/2 < p ≤ y`, and whether every `p ≤ y`. -/
theorem foldl_wtStep (y : ℕ) : ∀ (fl : List (ℕ × ℕ)) (s : ℤ × ℤ × ℤ × Bool),
    fl.foldl (fun s x => wtStep y x s) s =
      (s.1 * (fl.map fun x => if (y : ℤ) < x.1 then 1
          else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then (x.1 : ℤ) ^ x.2 else 1).prod,
        s.2.1 + (fl.map fun x => if (y : ℤ) < x.1 then 0
          else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then 0 else (x.2 : ℤ)).sum,
        s.2.2.1 * (fl.map fun x => if (y : ℤ) < x.1 then 1
          else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then 1 else (x.2 ! : ℤ)).prod,
        s.2.2.2 && fl.all fun x => decide (x.1 ≤ y))
  | [], s => by simp
  | x :: xs, s => by
    rw [List.foldl_cons, foldl_wtStep y xs]
    obtain ⟨M, E, F, b⟩ := s
    unfold wtStep
    by_cases h1 : (y : ℤ) < x.1
    · have h1' : ¬ x.1 ≤ y := by omega
      simp only [h1, h1', ↓reduceIte, List.map_cons, List.prod_cons, List.sum_cons, List.all_cons,
        decide_false, Bool.false_and, Bool.and_false, one_mul, zero_add]
    · have h1' : x.1 ≤ y := by omega
      by_cases h2 : (x.1 : ℤ) ≤ (y : ℤ) / 2
      · simp only [h1, h2, h1', ↓reduceIte, List.map_cons, List.prod_cons, List.sum_cons,
          List.all_cons, decide_true, Bool.true_and, one_mul, zero_add, mul_assoc]
      · simp only [h1, h2, h1', ↓reduceIte, List.map_cons, List.prod_cons, List.sum_cons,
          List.all_cons, decide_true, Bool.true_and, one_mul, mul_assoc, add_assoc]

namespace Primitives

variable (prim : Primitives)

/-- One pass of `factC`: `f ↦ f · i` by `mul` (§2.1). -/
noncomputable def factPass (i : ℕ) (f : ℤ) : Comp ℤ := (prim.mul f i).run

/-- `e!` by the `e` multiplications `1 · 1 · 2 ⋯ e` (§2.1 `mul`), as an overwrite loop
(`Comp.iterate`) over `i = 1, …, e`; the loop index is not charged. -/
noncomputable def factC (e : ℕ) : Comp ℤ := Comp.iterate prim.factPass (List.range' 1 e) 1

/-- One pass of `wtC` on the entry `(p, e)` of the factorization (proof of Lemma 3.5(1), PDF
p. 19): `p > y` records `P⁺(n) > y`; `p ≤ y/2` multiplies `M_sm` by `p^e` (`powC`, `mul`);
`y/2 < p ≤ y` (`p ∈ P(y)`) adds `e` to `E` (`add`) and multiplies `∏ e_q!` by `e!` (`factC`,
`mul`). The comparisons are not charged. -/
@[glue_allow HDiv.hDiv@Int rLin]
noncomputable def wtPass (y : ℕ) (pe : ℕ × ℕ) (s : ℤ × ℤ × ℤ × Bool) :
    Comp (ℤ × ℤ × ℤ × Bool) :=
  if (y : ℤ) < pe.1 then Comp.pure (s.1, s.2.1, s.2.2.1, false)
  else if (pe.1 : ℤ) ≤ (y : ℤ) / 2 then
    prim.powC pe.1 pe.2 >>=ᶜ fun q => (prim.mul s.1 q).run >>=ᶜ fun m =>
      Comp.pure (m, s.2.1, s.2.2.1, s.2.2.2)
  else
    (prim.add s.2.1 pe.2).run >>=ᶜ fun e => prim.factC pe.2 >>=ᶜ fun f =>
      (prim.mul s.2.2.1 f).run >>=ᶜ fun F => Comp.pure (s.1, e, F, s.2.2.2)

/-- **`w̃_{y,u}(n)` from the prime factorization `fl` of `n`** (Lemma 3.5(1), PDF pp. 18–19), as
the reduced fraction `(numerator, denominator)`: one pass `wtPass` per entry of `fl`, then `4u` by
`mul`, `E + 1` by `add` and `4u ∏ e_q!` by `mul` (§2.1, once each), and the result `0` if
`P⁺(n) > y`; `1/∏ e_q!` if `M_sm = 1` and `E = 4u`; `1/(4u ∏ e_q!)` if `M_sm ≠ 1`,
`M_sm ∈ I(y)` and `E + 1 = 4u`; `0` otherwise. The tests are not charged. -/
@[glue_allow HDiv.hDiv@Int rLin]
noncomputable def wtC (y u : ℕ) (fl : List (ℕ × ℕ)) : Comp (ℕ × ℕ) :=
  Comp.iterate (prim.wtPass y) fl (1, 0, 1, true) >>=ᶜ fun s =>
  (prim.mul 4 u).run >>=ᶜ fun fu => (prim.add s.2.1 1).run >>=ᶜ fun e₁ =>
  (prim.mul fu s.2.2.1).run >>=ᶜ fun d =>
  Comp.pure (if s.2.2.2 then
    if s.1 = 1 then (if s.2.1 = fu then (1, s.2.2.1.toNat) else (0, 1))
    else if (y : ℤ) / 2 < s.1 ∧ s.1 ≤ y then (if e₁ = fu then (1, d.toNat) else (0, 1))
    else (0, 1)
  else (0, 1))

theorem foldl_factPass (s : ℤ) : ∀ e : ℕ,
    (List.range' 1 e).foldl (fun (f : ℤ) (i : ℕ) => f * (i : ℤ)) s = s * (e ! : ℤ)
  | 0 => by simp
  | e + 1 => by
    rw [List.range'_1_concat, List.foldl_append, foldl_factPass s e, Nat.factorial_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    push_cast; ring

theorem out_factC (e : ℕ) (ω : ℕ → Bool) : (prim.factC e).out ω = some (e ! : ℤ) := by
  rw [factC, Comp.out_iterate_foldl _ (fun (i : ℕ) (f : ℤ) => f * (i : ℤ)) (fun _ _ _ => rfl)]
  exact congrArg some ((foldl_factPass 1 e).trans (one_mul _))

theorem out_wtPass (y : ℕ) (pe : ℕ × ℕ) (s : ℤ × ℤ × ℤ × Bool) (ω : ℕ → Bool) :
    (prim.wtPass y pe s).out ω = some (wtStep y pe s) := by
  unfold wtPass wtStep
  split_ifs
  · rfl
  · simp only [Comp.out_bind, prim.out_powC, DetCost.out_run, Option.bind_some]; rfl
  · simp only [Comp.out_bind, prim.out_factC, DetCost.out_run, Option.bind_some]; rfl

/-- `wtC` returns `wtFrac` on every coin sequence. -/
theorem out_wtC (y u : ℕ) (fl : List (ℕ × ℕ)) (ω : ℕ → Bool) :
    (prim.wtC y u fl).out ω = some (wtFrac y u fl) := by
  unfold wtC
  simp only [Comp.out_bind, Comp.out_iterate_foldl _ (wtStep y) (prim.out_wtPass y),
    DetCost.out_run, Option.bind_some]
  rfl

theorem meas_factC (e : ℕ) : (prim.factC e).Meas :=
  Comp.meas_iterate _ (fun _ _ => DetCost.meas_run _) _ _

theorem meas_wtPass (y : ℕ) (pe : ℕ × ℕ) (s : ℤ × ℤ × ℤ × Bool) : (prim.wtPass y pe s).Meas := by
  unfold wtPass
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (prim.meas_powC _ _) fun _ =>
      Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (prim.meas_factC _) fun _ =>
      Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem meas_wtC (y u : ℕ) (fl : List (ℕ × ℕ)) : (prim.wtC y u fl).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ (prim.meas_wtPass y) _ _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem ok_wtC (y u : ℕ) (fl : List (ℕ × ℕ)) : (prim.wtC y u fl).Ok :=
  ⟨prim.meas_wtC y u fl, Comp.returns_of_out (prim.out_wtC y u fl)⟩

end Primitives

end IntegerFactorization
