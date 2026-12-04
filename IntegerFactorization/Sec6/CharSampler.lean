module

public import IntegerFactorization.Sec6.FlPolyComp
public import IntegerFactorization.Sec6.GboxDraw
public import IntegerFactorization.Sec6.LatticeDraw
public import IntegerFactorization.Sec5.SamplerAlgebra
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Cantor–Zassenhaus root finding in `𝔽_ℓ[X]` (Lemma 5.1(3), PDF pp. 41–42, 45)

Proof of Lemma 5.1(3) (PDF p. 42): "Compute `g(X) := gcd(X^ℓ − X, f̃_ι(X)) ∈ 𝔽_ℓ[X]`
(`r_ℓ := deg g ≤ d`) and factor `g(X) = ∏_{m=1}^{r_ℓ} (X − s_m)` (`0 ≤ s₁ < ⋯ < s_{r_ℓ} < ℓ`) by
Cantor–Zassenhaus (taking `gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))` for `u ∼ Unif(𝔽_ℓ)`, which splits
any factor of degree `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`, verified zero-error by
multiplication)." Lemma 5.1(3) (PDF p. 41) and Definition 6.1 Step 2 (PDF p. 45): the
Cantor–Zassenhaus splits are capped at `⌈20d(L̂₁+1)²⌉` ("restart on timeout"), and every
elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts (PDF p. 45).

* `czSplitC g₁ u`: one Cantor–Zassenhaus split of the factor `g₁` with `u`: `h = gcd(g₁,
  ((X + u)^m mod g₁) − 1)` (`m = (ℓ−1)/2`) and `g₁ / h`, by the routines of `FlPolyComp`.
* `czPass`: one pass of the overwrite loop. The state is the list of factors of degree `≥ 2`
  still to split and the list of linear factors found; a pass takes the first factor of degree
  `≥ 2`, draws `u ∼ Unif(𝔽_ℓ)` (the §2.1 capped uniform draw), splits, and keeps the split if it
  is proper (`0 < deg h < deg g₁`; the degree comparisons are not charged). A timed-out draw
  ends the loop with `none`. Once no factor of degree `≥ 2` is left, a pass does nothing.
* `czRootsC`: `⌈20d(L̂₁+1)²⌉` passes (the cap), then the roots `s = −a mod ℓ` of the linear
  factors `X + a`, sorted (the comparisons are not charged), and the check by multiplication
  `∏(X − s_m) = g` (`flProdLinC`, `flEqC`). Factors left of degree `≥ 2` after the cap, or a failed
  check, are a timeout (`none`).

The drawn `u` is used only when it lies in `{0, …, ℓ−1}` (the draw's range; the test is not
charged and fails with probability `0`, `Primitives.uniformCapped`).

Main facts: `detVal_czSplitC` (a split's value), `czRootsC_out` (on every coin sequence the
result is a timeout or the sorted roots of `g`), `returns_czRootsC`, `meas_czRootsC`.
-/

namespace IntegerFactorization

open Polynomial MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open FlPoly

/-- The loop state of `czPass`: factors of degree `≥ 2` still to split, linear factors found. -/
abbrev CZState := List (List ℤ) × List (List ℤ)

/-- Put the new factors `fs` into the state: those of degree `≥ 2` (length `> 2`) to the factors
still to split, the linear ones (length `2`) to the linear factors. -/
def czPlace (fs : List (List ℤ)) (st : CZState) : CZState :=
  (st.1 ++ fs.filter (fun f => 2 < f.length), st.2 ++ fs.filter (fun f => f.length = 2))

/-- The state after a split `(h, q)` of `g₁`: if the split is proper (`0 < deg h < deg g₁`, i.e.
`1 < |h| < |g₁|` as lengths) replace `g₁` by `h` and `q`, else keep the state. -/
def czNext (g₁ : List ℤ) (rest lin : List (List ℤ)) (hq : List ℤ × List ℤ) : CZState :=
  if 1 < hq.1.length ∧ hq.1.length < g₁.length then czPlace [hq.1, hq.2] (rest, lin)
  else (g₁ :: rest, lin)

/-- The potential of a state: `∑ (deg g₁ − 1)` over the factors still to split (the number of
proper splits still needed). -/
def czPot (st : CZState) : ℕ := (st.1.map fun f => f.length - 2).sum

namespace Primitives

variable (prim : Primitives) (p : ℕ) [Fact p.Prime]

/-- **One Cantor–Zassenhaus split** of `g₁` with `u` (PDF p. 42, "taking
`gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))`"): `w = (X + u)^m mod g₁` (`flPowModC`), `w − 1` (`flSubC`),
`h = gcd(g₁, w − 1)` (`flGcdC`), and the cofactor `g₁ / h` (`flDivModC`). -/
noncomputable def czSplitC (m : ℕ) (g₁ : List ℤ) (u : ℕ) : Comp (List ℤ × List ℤ) :=
  prim.flPowModC p [(u : ℤ), 1] m g₁ >>=ᶜ fun w =>
  prim.flSubC p w [1] >>=ᶜ fun w₁ =>
  prim.flGcdC p g₁ w₁ >>=ᶜ fun h =>
  prim.flDivModC p g₁ h >>=ᶜ fun qr => Comp.pure (h, qr.1)

/-- **One pass of the Cantor–Zassenhaus loop** (PDF p. 42), the draw `u ∼ Unif(𝔽_ℓ)` capped at
`T` attempts (PDF p. 45). A timed-out draw gives `none`; with no factor of degree `≥ 2` left the
pass does nothing (no cost). -/
@[glue_allow czNext rMove]
noncomputable def czPass (T m : ℕ) (_ : Unit) : Option CZState → Comp (Option CZState)
  | none => Comp.pure none
  | some ([], lin) => Comp.pure (some ([], lin))
  | some (g₁ :: rest, lin) => prim.drawU p T >>=ᶜ fun o => match o with
    | none => Comp.pure none
    | some u => if u < p then
        prim.czSplitC p m g₁ u >>=ᶜ fun hq => Comp.pure (some (czNext g₁ rest lin hq))
      else Comp.pure none

/-- After the passes: the roots `−a mod ℓ` of the linear factors `X + a` (`negModC`), sorted,
and the check by multiplication `∏(X − s_m) = g` (PDF p. 42, "verified zero-error by
multiplication"). Factors of degree `≥ 2` left, or a failed check, give `none`. -/
@[glue_allow List.headD rMove, glue_allow List.insertionSort rSort, glue_allow List.map rMove]
noncomputable def czFinishC (g : List ℤ) : Option CZState → Comp (Option (List ℕ))
  | some ([], lin) => flMapC (prim.negModC p) (lin.map fun f => f.headD 0) >>=ᶜ fun rs =>
      prim.flProdLinC p (((rs.map Int.toNat).insertionSort (· ≤ ·)).map (Nat.cast : ℕ → ℤ)) >>=ᶜ
        fun pr => flEqC pr g >>=ᶜ fun ok =>
          Comp.pure (if ok then some ((rs.map Int.toNat).insertionSort (· ≤ ·)) else none)
  | _ => Comp.pure none

/-- **Cantor–Zassenhaus root finding** of `g` (PDF p. 42), the splits capped at `Tcz` (PDF
pp. 41, 45: `⌈20d(L̂₁+1)²⌉`): an overwrite loop of `Tcz` passes from `g` placed in the state,
then `czFinishC`. -/
@[glue_allow czPlace rMove]
noncomputable def czRootsC (T m Tcz : ℕ) (g : List ℤ) : Comp (Option (List ℕ)) :=
  Comp.iterate (prim.czPass p T m) (List.replicate Tcz ()) (some (czPlace [g] ([], []))) >>=ᶜ
    prim.czFinishC p g

end Primitives

/-- A value together with the fact that it is the one a primitive's type fixes: the bits of the
value are what a bind holds. -/
instance {α : Type} [Sized α] (p : α → Prop) : Sized {x // p x} := ⟨fun x => Sized.bits x.1⟩

namespace DetCost

variable {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s)

/-- The primitive as a computation that returns its value with its specification: the charge is
exactly `k.run`'s, the value is `v` together with `v = v`. A continuation reads from it that the
value is the one the primitive's type fixes (for AKS, `b = decide (Nat.Prime n)`). -/
def runSpec : Comp {x : α // x = v} := Comp.charge k.time k.space ⟨v, rfl⟩

theorem meas_runSpec : k.runSpec.Meas := Comp.meas_charge _ _ _

theorem out_runSpec (ω : ℕ → Bool) : k.runSpec.out ω = some ⟨v, rfl⟩ := rfl

end DetCost

/-! ### The `𝔽_ℓ[X]` routines read no coins and halt, on every input

`DetVal` (FlPolyComp) is proved for stored forms of polynomials; the loop below also runs them
on arbitrary lists (states that never occur), where only returning a value and measurability are
needed: every routine is built from §2.1 deterministic primitives, `pure`, `bind` and overwrite
loops, so it returns one value at one cost on every coin sequence (`Det`). -/

namespace Comp

/-- `c` reads no coins: one value at one cost on every coin sequence. -/
def Det {α : Type} (c : Comp α) : Prop := ∃ v, c.DetVal v

theorem det_pure {α : Type} (a : α) : (Comp.pure a).Det := ⟨a, detVal_pure a⟩

theorem det_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) : k.run.Det :=
  ⟨v, k.detVal_run⟩

theorem det_runSpec {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.runSpec.Det :=
  ⟨⟨v, rfl⟩, ⟨⟨k.time, k.space⟩, fun _ => rfl⟩⟩

theorem det_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Det)
    (hf : ∀ x, (f x).Det) : (c >>=ᶜ f).Det := by
  obtain ⟨v, hv⟩ := hc
  obtain ⟨w, hw⟩ := hf v
  exact ⟨w, hv.bind hw⟩

theorem det_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (hs : ∀ x s, (step x s).Det) : ∀ (xs : List γ) (s : σ), (Comp.iterate step xs s).Det
  | [], s => det_pure s
  | x :: xs, s => by
    obtain ⟨s', h1⟩ := hs x s
    obtain ⟨t, h2⟩ := det_iterate hs xs s'
    exact ⟨t, detVal_iterate_cons h1 h2⟩

theorem Det.meas {α : Type} {c : Comp α} (h : c.Det) : c.Meas := h.choose_spec.meas

theorem Det.returns {α : Type} {c : Comp α} (h : c.Det) : c.Returns := h.choose_spec.returns

end Comp

namespace Primitives

variable (prim : Primitives) (p : ℕ) [Fact p.Prime]

/-- Close a `Det` goal for a routine built from primitives, `pure`, `bind` and loops. -/
macro "det_tac" : tactic => `(tactic| repeat' (first
  | exact Comp.det_pure _
  | exact Comp.det_run _
  | apply Comp.det_bind
  | apply Comp.det_iterate
  | (intro _)
  | split
  | simp only [DetPrim.run, modPC, addModC, mulModC, negModC, flMapC, flZipC, flNormC,
      flAddRawC, flNegRawC, flSmulRawC, flSubRawC, flMulRawPass, flMulRawC, flRedC, flAddC,
      flSubC, flMulC, flInvC, flDivPass, flDivAuxC, flDivModC, flRemC, flGcdPass, flGcdAuxC,
      flGcdC, flPowPass, flPowAuxC, flPowModC, flEqC, flProdLinPass, flProdLinC,
      Comp.pushPass]))

theorem det_czSplitC (m : ℕ) (g₁ : List ℤ) (u : ℕ) : (prim.czSplitC p m g₁ u).Det := by
  unfold czSplitC; det_tac

theorem det_czFinishC (g : List ℤ) (o : Option CZState) : (prim.czFinishC p g o).Det := by
  unfold czFinishC; det_tac

end Primitives

/-! ### The algebra of a split -/

namespace FlPoly

variable {p : ℕ} [Fact p.Prime]

/-- `∏_{s ∈ S} (X − s)` over `𝔽_ℓ`. -/
noncomputable def prodLin (S : Finset (ZMod p)) : (ZMod p)[X] := ∏ s ∈ S, (X - C s)

theorem prodLin_monic (S : Finset (ZMod p)) : (prodLin S).Monic :=
  monic_prod_of_monic _ _ fun s _ => monic_X_sub_C s

theorem natDegree_prodLin (S : Finset (ZMod p)) : (prodLin S).natDegree = S.card :=
  SamplerAlgebra.natDegree_prod_X_sub_C S

/-- The stored form of a nonzero polynomial has length `deg + 1`. -/
theorem length_rep {P : (ZMod p)[X]} (hP : P ≠ 0) : (rep p P).length = P.natDegree + 1 := by
  have hne : rep p P ≠ [] := fun h => hP (rep_eq_nil.1 h)
  have h := natDegree_eq (good_rep P) hne
  rw [toPoly_rep] at h
  have : 0 < (rep p P).length := List.length_pos_of_ne_nil hne
  omega

theorem length_rep_prodLin (S : Finset (ZMod p)) : (rep p (prodLin S)).length = S.card + 1 := by
  rw [length_rep (prodLin_monic S).ne_zero, natDegree_prodLin]

/-- `gcd(a, b + k a) = gcd(a, b)` (normalized gcd). -/
theorem gcd_add_mul_eq {K : Type*} [Field K] [DecidableEq K] (a b k : K[X]) :
    gcd a (b + k * a) = gcd a b :=
  dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _)
    (dvd_gcd (gcd_dvd_left _ _) ((dvd_add_left (dvd_mul_of_dvd_right (gcd_dvd_left _ _) k)).1
      (gcd_dvd_right _ _)))
    (dvd_gcd (gcd_dvd_left _ _) (dvd_add (gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)))

/-- The roots of `w − 1`, `w = (X + u)^m mod ∏_S`, in `S` are those of `(X + u)^m − 1`. -/
theorem filter_mod_eq (S : Finset (ZMod p)) (m : ℕ) (u : ZMod p) :
    S.filter (fun s => ((X + C u) ^ m % prodLin S - 1).eval s = 0) =
      S.filter (fun s => (SamplerAlgebra.czPoly m u).eval s = 0) := by
  refine Finset.filter_congr fun s hs => ?_
  have hG : (prodLin S).eval s = 0 := by
    rw [prodLin, eval_prod]
    exact Finset.prod_eq_zero hs (by simp)
  have hd := EuclideanDomain.div_add_mod ((X + C u) ^ m) (prodLin S)
  have : ((X + C u) ^ m % prodLin S).eval s = ((X + C u) ^ m).eval s := by
    conv_rhs => rw [← hd]
    rw [eval_add, eval_mul, hG, zero_mul, zero_add]
  rw [SamplerAlgebra.czPoly, eval_sub, eval_sub, this]

/-- The split set `S' = {s ∈ S : (s + u)^m = 1}`. -/
noncomputable def czSet (m : ℕ) (u : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p) :=
  S.filter (fun s => (SamplerAlgebra.czPoly m u).eval s = 0)

/-- The rest `S \ S'`. -/
noncomputable def czSetCompl (m : ℕ) (u : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p) :=
  S.filter (fun s => ¬ (SamplerAlgebra.czPoly m u).eval s = 0)

end FlPoly

namespace Primitives

variable (prim : Primitives) {p : ℕ} [Fact p.Prime]

/-- **A split's value** (PDF p. 42): on `g₁ = ∏_{s ∈ S} (X − s)` and `u < ℓ`, `czSplitC` returns
`h = ∏_{s ∈ S'} (X − s)` and `g₁ / h = ∏_{s ∈ S \ S'} (X − s)`, `S' = {s ∈ S : (s + u)^m = 1}`. -/
theorem detVal_czSplitC (m : ℕ) (S : Finset (ZMod p)) {u : ℕ} (hu : u < p) :
    (prim.czSplitC p m (rep p (prodLin S)) u).DetVal
      (rep p (prodLin (czSet m (u : ZMod p) S)), rep p (prodLin (czSetCompl m (u : ZMod p) S))) :=
          by
  have hu' : (0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < p := ⟨by positivity, by exact_mod_cast hu⟩
  have hX : [(u : ℤ), 1] = rep p (X + Polynomial.C (((u : ℤ)) : ZMod p)) := (rep_X_add_C hu').symm
  have hU : (((u : ℤ)) : ZMod p) = (u : ZMod p) := by push_cast; rfl
  rw [hU] at hX
  unfold czSplitC
  rw [hX]
  refine (prim.detVal_flPowModC _ _ _).bind ?_
  rw [← rep_one (p := p)]
  refine (prim.detVal_flSubC _ _).bind ?_
  refine (prim.detVal_flGcdC _ _).bind ?_
  have hg : gcd (prodLin S) ((X + Polynomial.C (u : ZMod p)) ^ m % prodLin S - 1) =
      prodLin (czSet m (u : ZMod p) S) := by
    have h1 := filter_mod_eq S m (u : ZMod p)
    simp only [prodLin] at h1 ⊢
    rw [SamplerAlgebra.gcd_prod_X_sub_C]
    unfold czSet
    convert congrArg (fun T : Finset (ZMod p) => ∏ s ∈ T, (X - Polynomial.C s)) h1
    ext s; simp
  rw [hg]
  refine (prim.detVal_flDivModC _ _).bind ?_
  have hsplit : prodLin S = prodLin (czSet m (u : ZMod p) S) *
      prodLin (czSetCompl m (u : ZMod p) S) :=
    (Finset.prod_filter_mul_prod_filter_not S _ _).symm
  have hq : prodLin S / prodLin (czSet m (u : ZMod p) S) =
      prodLin (czSetCompl m (u : ZMod p) S) := by
    rw [hsplit, mul_div_cancel_left₀ _ (prodLin_monic _).ne_zero]
  rw [hq]
  exact Comp.detVal_pure _

end Primitives

/-! ### The loop invariant -/

namespace FlPoly

variable {p : ℕ} [Fact p.Prime]

/-- The stored form of `∏_{s ∈ S} (X − s)`. -/
noncomputable def prl (S : Finset (ZMod p)) : List ℤ := rep p (prodLin S)

/-- **The invariant of the Cantor–Zassenhaus loop** for the root set `R`: the factors are
`∏_{s ∈ S}(X − s)` for sets `S` (at least two elements for the factors still to split, one for
the linear factors) whose multiset sum is `R` (so they partition `R`). -/
def CZInv (R : Finset (ZMod p)) (st : CZState) : Prop :=
  ∃ Sp Sl : List (Finset (ZMod p)), st = (Sp.map prl, Sl.map prl) ∧
    (∀ S ∈ Sp, 2 ≤ S.card) ∧ (∀ S ∈ Sl, S.card = 1) ∧ ((Sp ++ Sl).map Finset.val).sum = R.val

/-- The sorted roots `0 ≤ s₁ < ⋯ < s_r < ℓ` of `∏_{s ∈ R}(X − s)`. -/
def czTarget (R : Finset (ZMod p)) : List ℕ := (R.image ZMod.val).sort (· ≤ ·)

theorem filter_len_gt (l : List (Finset (ZMod p))) :
    (l.map prl).filter (fun f => 2 < f.length) = (l.filter fun S => 2 ≤ S.card).map prl := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun S _ => ?_
  simp only [Function.comp, prl, length_rep_prodLin, decide_eq_decide]
  omega

theorem filter_len_eq (l : List (Finset (ZMod p))) :
    (l.map prl).filter (fun f => f.length = 2) = (l.filter fun S => S.card = 1).map prl := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun S _ => ?_
  simp only [Function.comp, prl, length_rep_prodLin, decide_eq_decide]
  omega

theorem czPlace_prl (Sp Sl new : List (Finset (ZMod p))) :
    czPlace (new.map prl) (Sp.map prl, Sl.map prl) =
      ((Sp ++ new.filter fun S => 2 ≤ S.card).map prl,
        (Sl ++ new.filter fun S => S.card = 1).map prl) := by
  simp only [czPlace, List.map_append, filter_len_gt, filter_len_eq]

theorem czPot_prl (l : List (Finset (ZMod p))) :
    ∀ x : List (List ℤ), czPot (l.map prl, x) = (l.map fun S => S.card - 1).sum := by
  intro x
  simp only [czPot, List.map_map]
  congr 1
  refine List.map_congr_left fun S _ => ?_
  simp [prl, length_rep_prodLin]

/-- Splitting nonempty sets by `2 ≤ |S|` and `|S| = 1` keeps the multiset sum. -/
theorem sum_filter_split : ∀ l : List (Finset (ZMod p)), (∀ S ∈ l, S.Nonempty) →
    ((l.filter fun S => 2 ≤ S.card).map Finset.val).sum +
        ((l.filter fun S => S.card = 1).map Finset.val).sum = (l.map Finset.val).sum
  | [], _ => by simp
  | S :: l, h => by
    have ih := sum_filter_split l fun T hT => h T (List.mem_cons_of_mem _ hT)
    have hS := (h S List.mem_cons_self).card_pos
    by_cases h2 : 2 ≤ S.card
    · have h1 : decide (S.card = 1) = false := by simp; omega
      have h2' : decide (2 ≤ S.card) = true := by simp [h2]
      simp only [List.filter_cons, h2', h1, ite_true, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      rw [← ih, add_assoc]
    · have h1 : decide (S.card = 1) = true := by simp; omega
      have h2' : decide (2 ≤ S.card) = false := by simp [h2]
      simp only [List.filter_cons, h2', h1, ite_true, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      rw [← ih, add_left_comm]

/-- Dropping sets of one element does not change `∑ (|S| − 1)`. -/
theorem pot_filter : ∀ l : List (Finset (ZMod p)),
    ((l.filter fun S => 2 ≤ S.card).map fun S => S.card - 1).sum =
      (l.map fun S => S.card - 1).sum
  | [] => rfl
  | S :: l => by
    have ih := pot_filter l
    by_cases h2 : 2 ≤ S.card
    · simp [List.filter_cons, h2, ih]
    · have : S.card - 1 = 0 := by omega
      simp [List.filter_cons, h2, ih, this]

/-- A list of one-element sets is a list of singletons. -/
theorem exists_singletons : ∀ l : List (Finset (ZMod p)), (∀ S ∈ l, S.card = 1) →
    ∃ as : List (ZMod p), l = as.map fun a => {a}
  | [], _ => ⟨[], rfl⟩
  | S :: l, h => by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (h S List.mem_cons_self)
    obtain ⟨as, rfl⟩ := exists_singletons l fun T hT => h T (List.mem_cons_of_mem _ hT)
    exact ⟨a :: as, rfl⟩

/-- `X − a` is stored as `[(−a) mod ℓ, 1]`. -/
theorem prl_singleton (a : ZMod p) : prl {a} = [((-a).val : ℤ), 1] := by
  have h : prodLin {a} = X + C ((((-a).val : ℤ)) : ZMod p) := by
    simp [prodLin, sub_eq_add_neg]
  rw [prl, h, rep_X_add_C ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩]

/-- The root `(−a′) mod ℓ` read off `X + a′`, `a′ = (−a) mod ℓ`, is `a`. -/
theorem root_of_singleton (a : ZMod p) : ((-(((-a).val : ℕ) : ℤ)) % p).toNat = a.val := by
  have h1 : Int.cast (R := ZMod p) (-(((-a).val : ℕ) : ℤ)) = a := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
  have h2 := ZMod.val_intCast (n := p) (-(((-a).val : ℕ) : ℤ))
  rw [h1] at h2
  rw [← h2, Int.toNat_natCast]

end FlPoly

namespace Primitives

variable (prim : Primitives) {p : ℕ} [Fact p.Prime]

/-- **A proper split** (`0 < |S'| < |S|`) keeps the invariant and lowers the potential by one. -/
theorem czNext_proper (R S : Finset (ZMod p)) (Sp Sl : List (Finset (ZMod p)))
    (hS : 2 ≤ S.card) (hp2 : ∀ T ∈ Sp, 2 ≤ T.card) (hl1 : ∀ T ∈ Sl, T.card = 1)
    (hsum : ((S :: Sp ++ Sl).map Finset.val).sum = R.val) (m : ℕ) (u : ZMod p)
    (h0 : 0 < (czSet m u S).card) (h1 : (czSet m u S).card < S.card) :
    CZInv R (czNext (prl S) (Sp.map prl) (Sl.map prl) (prl (czSet m u S), prl (czSetCompl m u S))) ∧
      czPot (czNext (prl S) (Sp.map prl) (Sl.map prl) (prl (czSet m u S), prl
          (czSetCompl m u S))) + 1 =
        czPot ((S :: Sp).map prl, Sl.map prl) := by
  set A := czSet m u S
  set B := czSetCompl m u S
  have hAB : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hAv : A.val + B.val = S.val := by
    simp only [A, B, czSet, czSetCompl, Finset.filter_val]
    exact Multiset.filter_add_not _ _
  have hne : ∀ T ∈ [A, B], T.Nonempty := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact Finset.card_pos.1 h0
    · exact Finset.card_pos.1 (by omega)
  have hc : czNext (prl S) (Sp.map prl) (Sl.map prl) (prl A, prl B) =
      ((Sp ++ [A, B].filter fun T => 2 ≤ T.card).map prl,
        (Sl ++ [A, B].filter fun T => T.card = 1).map prl) := by
    rw [czNext, if_pos (by simp only [prl, length_rep_prodLin]; omega), ← czPlace_prl]
    rfl
  rw [hc]
  refine ⟨⟨_, _, rfl, fun T hT => ?_, fun T hT => ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.1 hT with h | h
    · exact hp2 T h
    · simpa using (List.mem_filter.1 h).2
  · rcases List.mem_append.1 hT with h | h
    · exact hl1 T h
    · simpa using (List.mem_filter.1 h).2
  · have hs := sum_filter_split [A, B] hne
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at hs
    rw [← hsum]
    simp only [List.map_append, List.sum_append, List.cons_append, List.map_cons, List.sum_cons]
    rw [← hAv, ← hs]
    abel
  · rw [czPot_prl, czPot_prl, List.map_append, List.sum_append, pot_filter]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega

/-- An improper split leaves the state unchanged. -/
theorem czNext_improper (S : Finset (ZMod p)) (rest lin : List (List ℤ)) (m : ℕ) (u : ZMod p)
    (h : ¬ (0 < (czSet m u S).card ∧ (czSet m u S).card < S.card)) :
    czNext (prl S) rest lin (prl (czSet m u S), prl (czSetCompl m u S)) = (prl S :: rest, lin) := by
  rw [czNext, if_neg (by simp only [prl, length_rep_prodLin]; omega)]

/-- **One pass keeps the invariant** and never raises the potential: on every coin sequence its
result is a timeout or a state satisfying the invariant. -/
theorem czPass_out (T m : ℕ) (R : Finset (ZMod p)) (st : CZState) (hI : CZInv R st)
    (ω : ℕ → Bool) (o : Option CZState) (h : (prim.czPass p T m () (some st)).out ω = some o) :
    o = none ∨ ∃ st', o = some st' ∧ CZInv R st' ∧ czPot st' ≤ czPot st := by
  obtain ⟨Sp, Sl, rfl, hp2, hl1, hsum⟩ := hI
  rcases Sp with _ | ⟨S, Sp⟩
  · simp only [List.map_nil, czPass, Comp.out, Comp.pure, Option.map_some,
      Option.some.injEq] at h
    subst h
    exact Or.inr ⟨_, rfl, ⟨[], Sl, by simp, by simp, hl1, hsum⟩, le_rfl⟩
  · simp only [List.map_cons, czPass] at h
    rw [Comp.out_bind] at h
    obtain ⟨ou, -, h⟩ := Option.bind_eq_some_iff.1 h
    rcases ou with _ | u
    · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
      exact Or.inl h.symm
    · simp only at h
      split_ifs at h with hu
      · have hv : (prim.czSplitC p m (prl S) u >>=ᶜ fun hq =>
            Comp.pure (some (czNext (prl S) (Sp.map prl) (Sl.map prl) hq))).out (odds ω) =
            some (some (czNext (prl S) (Sp.map prl) (Sl.map prl)
              (prl (czSet m (u : ZMod p) S), prl (czSetCompl m (u : ZMod p) S)))) :=
          (Comp.DetVal.bind (f := fun hq =>
            Comp.pure (some (czNext (prl S) (Sp.map prl) (Sl.map prl) hq)))
            (prim.detVal_czSplitC m S hu) (Comp.detVal_pure _)).out _
        rw [hv] at h
        cases h
        have hS := hp2 S List.mem_cons_self
        have hp2' : ∀ T ∈ Sp, 2 ≤ T.card := fun T hT => hp2 T (List.mem_cons_of_mem _ hT)
        by_cases hpr : 0 < (czSet m (u : ZMod p) S).card ∧ (czSet m (u : ZMod p) S).card < S.card
        · obtain ⟨hI', hpot⟩ := czNext_proper R S Sp Sl hS hp2' hl1 hsum m _ hpr.1 hpr.2
          exact Or.inr ⟨_, rfl, hI', (Nat.le_succ _).trans_eq hpot⟩
        · rw [czNext_improper S _ _ m _ hpr]
          exact Or.inr ⟨_, rfl, ⟨S :: Sp, Sl, rfl, hp2, hl1, hsum⟩, le_rfl⟩
      · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
        exact Or.inl h.symm

theorem det_czPass_meas (T m : ℕ) (x : Unit) (o : Option CZState) :
    (prim.czPass p T m x o).Meas ∧ (prim.czPass p T m x o).Returns := by
  rcases o with _ | ⟨_ | ⟨g₁, rest⟩, lin⟩
  · exact ⟨Comp.meas_pure _, fun _ => rfl⟩
  · exact ⟨Comp.meas_pure _, fun _ => rfl⟩
  · simp only [czPass]
    refine ⟨Comp.meas_bind (prim.meas_drawU _ _) fun ou => ?_,
      Comp.returns_bind (prim.returns_drawU _ _) fun ou => ?_⟩
    · rcases ou with _ | u
      · exact Comp.meas_pure _
      · simp only
        split_ifs
        · exact Comp.meas_bind (prim.det_czSplitC p m g₁ u).meas fun _ => Comp.meas_pure _
        · exact Comp.meas_pure _
    · rcases ou with _ | u
      · exact fun _ => rfl
      · simp only
        split_ifs
        · exact Comp.returns_bind (prim.det_czSplitC p m g₁ u).returns fun _ => fun _ => rfl
        · exact fun _ => rfl

theorem meas_czRootsC (T m Tcz : ℕ) (g : List ℤ) : (prim.czRootsC p T m Tcz g).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ (fun x o => (prim.det_czPass_meas T m x o).1) _ _)
    fun o => (prim.det_czFinishC p g o).meas

theorem returns_czRootsC (T m Tcz : ℕ) (g : List ℤ) : (prim.czRootsC p T m Tcz g).Returns :=
  Comp.returns_bind (Comp.returns_iterate _ (fun x o => (prim.det_czPass_meas T m x o).2) _ _)
    fun o => (prim.det_czFinishC p g o).returns

omit [Fact p.Prime] in
theorem sum_singletons (as : List (ZMod p)) :
    ((as.map fun a => ({a} : Finset (ZMod p))).map Finset.val).sum = (as : Multiset (ZMod p)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.singleton_val, Multiset.singleton_add,
      Multiset.cons_coe]

/-- The sorted root list read off singletons `{a}` partitioning `R` is `czTarget R`. -/
theorem sort_singletons (R : Finset (ZMod p)) (as : List (ZMod p))
    (h : (as : Multiset (ZMod p)) = R.val) :
    (as.map ZMod.val).insertionSort (· ≤ ·) = czTarget R := by
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (Finset.pairwise_sort _ _) ?_
  refine (List.perm_insertionSort _ _).trans (Multiset.coe_eq_coe.1 ?_)
  rw [czTarget, Finset.sort_eq, Finset.image_val_of_injOn
    (fun a _ b _ hab => ZMod.val_injective p hab), ← h, Multiset.map_coe]

/-- `∏(X − s_m)` over `czTarget R` is `∏_{s ∈ R}(X − s)`. -/
theorem prod_czTarget (R : Finset (ZMod p)) (as : List (ZMod p))
    (h : (as : Multiset (ZMod p)) = R.val) :
    (((czTarget R).map (Nat.cast : ℕ → ℤ)).map
      fun u : ℤ => X - Polynomial.C (u : ZMod p)).prod = prodLin R := by
  rw [← sort_singletons R as h, List.map_map]
  rw [((List.perm_insertionSort _ _).map _).prod_eq, List.map_map]
  have : ∀ a ∈ as, (((fun u : ℤ => X - Polynomial.C (u : ZMod p)) ∘ (Nat.cast : ℕ → ℤ)) ∘
      ZMod.val) a = X - Polynomial.C a := by
    intro a _
    simp only [Function.comp, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [List.map_congr_left this, prodLin, Finset.prod_eq_multiset_prod, ← h, Multiset.map_coe,
    Multiset.prod_coe]

/-- **The finishing step**: from a state satisfying the invariant, `czFinishC` returns the sorted
roots `czTarget R` if no factor of degree `≥ 2` is left, and `none` otherwise. -/
theorem czFinishC_out (R : Finset (ZMod p)) (st : CZState) (hI : CZInv R st) (ω : ℕ → Bool) :
    (prim.czFinishC p (prl R) (some st)).out ω =
      some (if st.1 = [] then some (czTarget R) else none) := by
  obtain ⟨Sp, Sl, rfl, hp2, hl1, hsum⟩ := hI
  rcases Sp with _ | ⟨S, Sp⟩
  · obtain ⟨as, rfl⟩ := exists_singletons Sl hl1
    have has : (as : Multiset (ZMod p)) = R.val := by
      rw [← sum_singletons as, ← hsum]; simp
    have hheads : (((as.map fun a => ({a} : Finset (ZMod p))).map prl).map
        fun f => f.headD 0) = as.map fun a => (((-a).val : ℕ) : ℤ) := by
      simp only [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp [prl_singleton]
    have hroots : ((as.map fun a => (((-a).val : ℕ) : ℤ)).map fun y => (-y) % (p : ℤ)).map
        Int.toNat = as.map ZMod.val := by
      simp only [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      exact root_of_singleton a
    simp only [List.map_nil, if_pos rfl]
    simp only [czFinishC]
    rw [hheads]
    refine Comp.DetVal.out ?_ ω
    refine (detVal_flMapC (fun y => prim.detVal_negModC (p := p) y) _).bind ?_
    rw [hroots, sort_singletons R as has]
    refine (prim.detVal_flProdLinC _).bind ?_
    have e : ∀ P, P = prodLin R → (flEqC (rep p P) (prl R) >>=ᶜ fun ok =>
        Comp.pure (if ok = true then some (czTarget R) else none)).DetVal
          (if True then some (czTarget R) else none) := by
      rintro P rfl
      refine (detVal_flEqC (prodLin R) (prodLin R)).bind ?_
      simpa using Comp.detVal_pure _
    apply e
    rw [← prod_czTarget R as has]
    have hfm : ∀ l : List ℤ, l.flatMap (fun a => [Int.cast (R := ZMod p) a]) =
        l.map (Int.cast (R := ZMod p)) := by
      intro l; induction l <;> simp_all [List.flatMap_cons]
    simp only [List.pure_def, List.bind_eq_flatMap]
    rw [hfm, List.map_map]
    rfl
  · rw [if_neg (by simp)]
    rfl

/-- The starting state `g` placed in the state satisfies the invariant. -/
theorem czInit_inv (R : Finset (ZMod p)) : CZInv R (czPlace [prl R] ([], [])) := by
  have h := czPlace_prl [] [] [R]
  simp only [List.map_nil, List.map_cons, List.nil_append] at h
  rw [h]
  refine ⟨_, _, rfl, fun T hT => by simpa using (List.mem_filter.1 hT).2,
    fun T hT => by simpa using (List.mem_filter.1 hT).2, ?_⟩
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp
  · rw [List.map_append, List.sum_append, sum_filter_split [R] (by simpa using hR)]
    simp

/-- The pass and the loop keep "timeout, or a state satisfying the invariant". -/
theorem czIter_out (T m : ℕ) (R : Finset (ZMod p)) (xs : List Unit) (st : CZState)
    (hI : CZInv R st) (ω : ℕ → Bool) (o : Option CZState)
    (h : (Comp.iterate (prim.czPass p T m) xs (some st)).out ω = some o) :
    o = none ∨ ∃ st', o = some st' ∧ CZInv R st' := by
  refine Comp.out_iterate_inv _ (fun o => o = none ∨ ∃ st', o = some st' ∧ CZInv R st')
    (fun x o ho ω o' h' => ?_) xs (some st) (Or.inr ⟨st, rfl, hI⟩) ω o h
  rcases ho with rfl | ⟨st₁, rfl, hI₁⟩
  · simp only [czPass, Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
    exact Or.inl h'.symm
  · rcases czPass_out prim T m R st₁ hI₁ ω o' h' with h | ⟨st', h, hI', -⟩
    · exact Or.inl h
    · exact Or.inr ⟨st', h, hI'⟩

/-- **Cantor–Zassenhaus root finding is zero-error** (PDF p. 42): on every coin sequence,
`czRootsC` on `g = ∏_{s ∈ R}(X − s)` returns a timeout or the sorted roots `0 ≤ s₁ < ⋯ < s_r < ℓ`
of `g`. -/
theorem czRootsC_out (T m Tcz : ℕ) (R : Finset (ZMod p)) (ω : ℕ → Bool) :
    (prim.czRootsC p T m Tcz (prl R)).out ω = some none ∨
      (prim.czRootsC p T m Tcz (prl R)).out ω = some (some (czTarget R)) := by
  unfold czRootsC
  rw [Comp.out_bind]
  obtain ⟨⟨o, k⟩, ho⟩ := Option.isSome_iff_exists.1
    (Comp.returns_iterate _ (fun x o => (prim.det_czPass_meas (p := p) T m x o).2)
      (List.replicate Tcz ())
      (some (czPlace [prl R] ([], []))) (evens ω))
  have ho' : (Comp.iterate (prim.czPass p T m) (List.replicate Tcz ())
      (some (czPlace [prl R] ([], [])))).out (evens ω) = some o := by
    simp only [Comp.out, ho, Option.map_some]
  rw [ho', Option.bind_some]
  rcases prim.czIter_out T m R _ _ (czInit_inv R) _ o ho' with rfl | ⟨st, rfl, hI⟩
  · exact Or.inl rfl
  · rw [prim.czFinishC_out R st hI]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

end Primitives

/-! ### The timeout of the Cantor–Zassenhaus loop

"which splits any factor of degree `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`" (PDF p. 42):
a pass on a state with a factor of degree `≥ 2` lowers the potential (the number of proper splits
still needed, at most `d`) with probability `≥ 1/4` (the draw succeeding with probability
`≥ 3/4`), and times out with probability `< 2^{−T}`. By induction on the passes, a state of
potential `k ≥ 1` is still unfinished after `n` passes with probability
`≤ 2^k (7/8)^n + n 2^{−T}` (`czLoop_bad_le`). -/

namespace Comp

variable {α : Type}

theorem measurable_elim {c : Comp α} (hc : c.Meas) (h : α → ℝ≥0∞) :
    Measurable fun ω => (c.out ω).elim 0 h := by
  have := hc.measurable_comp (fun r : Option (α × Cost) => (r.map Prod.fst).elim 0 h)
  exact this

open Classical in
/-- Integrating an indicator of the output. -/
theorem lintegral_out_ind [Sized α] {c : Comp α} (hc : c.Meas) (P : α → Prop) :
    ∫⁻ ω, (c.out ω).elim 0 (fun o => if P o then 1 else 0) ∂coinMeasure = c.outProb P := by
  have h := outProb_bind_out (f := fun x => Comp.pure x) hc (fun _ => meas_pure _) P
  simp only [outProb_pure] at h
  rw [← h]
  simpa using outProb_bind_pure hc id P

open Classical in
/-- **Three-event bound**: if on every output `F ≤ 1` on `E₀`, `≤ G₁` on `E₁`, `≤ G₂` on `E₂`
and the outputs lie in `E₀ ∪ E₁ ∪ E₂`, then `∫ F ≤ Pr[E₀] + G₁ Pr[E₁] + G₂ Pr[E₂]`. -/
theorem lintegral_three_le [Sized α] {c : Comp α} (hc : c.Meas) (F : α → ℝ≥0∞) (E₀ E₁ E₂ : α → Prop)
    (G₁ G₂ : ℝ≥0∞)
    (hF : ∀ ω o, c.out ω = some o →
      F o ≤ (if E₀ o then 1 else 0) + G₁ * (if E₁ o then 1 else 0) + G₂ * (if E₂ o then 1 else 0)) :
    ∫⁻ ω, (c.out ω).elim 0 F ∂coinMeasure ≤
      c.outProb E₀ + G₁ * c.outProb E₁ + G₂ * c.outProb E₂ := by
  calc ∫⁻ ω, (c.out ω).elim 0 F ∂coinMeasure
      ≤ ∫⁻ ω, ((c.out ω).elim 0 (fun o => if E₀ o then 1 else 0) +
          G₁ * (c.out ω).elim 0 (fun o => if E₁ o then 1 else 0)) +
          G₂ * (c.out ω).elim 0 (fun o => if E₂ o then 1 else 0) ∂coinMeasure := by
        refine lintegral_mono fun ω => ?_
        rcases h : c.out ω with _ | o
        · simp
        · simpa using hF ω o h
    _ = _ := by
        rw [lintegral_add_right _ ((measurable_elim hc _).const_mul _),
          lintegral_add_right _ ((measurable_elim hc _).const_mul _),
          lintegral_const_mul _ (measurable_elim hc _),
          lintegral_const_mul _ (measurable_elim hc _),
          lintegral_out_ind hc, lintegral_out_ind hc, lintegral_out_ind hc]

/-- Two exclusive events have total probability `≤ 1`. -/
theorem outProb_add_le_one {c : Comp α} (hc : c.Meas) (E₁ E₂ : α → Prop)
    (h : ∀ o, E₁ o → ¬ E₂ o) : c.outProb E₁ + c.outProb E₂ ≤ 1 := by
  unfold outProb
  rw [← measure_union (fun s h1 h2 ω hω => ?_) (hc.measurableSet_out E₂)]
  · exact prob_le_one
  · obtain ⟨v, hv, h1v⟩ := h1 hω
    obtain ⟨w, hw, h2w⟩ := h2 hω
    rw [hv] at hw; cases hw
    exact h v h1v h2w

end Comp

namespace Primitives

variable (prim : Primitives) {p : ℕ} [Fact p.Prime]

/-- The loop's final state is a failure: a timeout, or factors of degree `≥ 2` left. -/
def czBad (o : Option CZState) : Prop := ∀ st, o = some st → st.1 ≠ []

/-- The bound `2^k (7/8)^n + n 2^{−T}` (`0` for `k = 0` in the first term). -/
noncomputable def czG (T n k : ℕ) : ℝ≥0∞ :=
  (if k = 0 then 0 else 2 ^ k * (7 * 8⁻¹ : ℝ≥0∞) ^ n) + n * (2⁻¹ : ℝ≥0∞) ^ T

theorem czG_mono (T n : ℕ) {k k' : ℕ} (h : k ≤ k') : czG T n k ≤ czG T n k' := by
  unfold czG
  gcongr
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le
  · omega
  · gcongr
    norm_num

theorem czPot_eq_zero (R : Finset (ZMod p)) (st : CZState) (hI : CZInv R st)
    (h : czPot st = 0) : st.1 = [] := by
  obtain ⟨Sp, Sl, rfl, hp2, -, -⟩ := hI
  rcases Sp with _ | ⟨S, Sp⟩
  · rfl
  · rw [czPot_prl] at h
    have := hp2 S List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at h
    omega

/-- The number of `u ∈ 𝔽_ℓ` giving a proper split of `∏_{s ∈ S}(X − s)`, `|S| ≥ 2`, is
`≥ (ℓ − 3)/2` (`cz_split_count`). -/
theorem czGood_card (S : Finset (ZMod p)) (hS : 2 ≤ S.card) (hp : p ≠ 2) :
    p - 3 ≤ 2 * ((Finset.range p).filter fun u : ℕ =>
      0 < (czSet ((p - 1) / 2) (u : ZMod p) S).card ∧
        (czSet ((p - 1) / 2) (u : ZMod p) S).card < S.card).card := by
  have h := SamplerAlgebra.cz_split_count hp S hS
  have hset : ∀ u : ZMod p, (gcd (SamplerAlgebra.czPoly ((p - 1) / 2) u)
      (∏ s ∈ S, (X - Polynomial.C s))).natDegree = (czSet ((p - 1) / 2) u S).card := by
    intro u
    rw [gcd_comm, SamplerAlgebra.gcd_prod_X_sub_C, SamplerAlgebra.natDegree_prod_X_sub_C]
    rfl
  simp only [hset, SamplerAlgebra.natDegree_prod_X_sub_C] at h
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_) (fun a _ b _ hab =>
    ZMod.val_injective p hab) (fun u hu => ⟨(u : ZMod p), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt u, hu⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hu
    simpa using hu.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hu
    exact ZMod.val_cast_of_lt hu.1

/-- **A pass times out with probability `< 2^{−T}`** (the §2.1 capped draw, PDF p. 8). -/
theorem czPass_none_le (T m : ℕ) (hT : 1 ≤ T) (st : CZState) :
    (prim.czPass p T m () (some st)).outProb (· = none) ≤ (2⁻¹ : ℝ≥0∞) ^ T := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨g, lin⟩ := st
  rcases g with _ | ⟨g₁, rest⟩
  · rw [Comp.outProb_of_out (v := some ([], lin)) (fun _ => rfl)]
    simp
  · simp only [czPass]
    rw [prim.outProb_drawU_bind p T hp1 hT (fun o => ?_)]
    · have h0 : ∀ u ∈ Finset.range p, (match some u with
          | none => Comp.pure none
          | some u => if u < p then prim.czSplitC p m g₁ u >>=ᶜ fun hq =>
              Comp.pure (some (czNext g₁ rest lin hq)) else Comp.pure none :
            Comp (Option CZState)).outProb (· = none) = 0 := by
        intro u hu
        dsimp only; rw [if_pos (Finset.mem_range.1 hu)]
        obtain ⟨v, hv⟩ := prim.det_czSplitC p m g₁ u
        rw [Comp.outProb_of_out (hv.bind (f := fun hq => Comp.pure (some (czNext g₁ rest lin hq)))
          (Comp.detVal_pure _)).out]
        simp
      rw [Finset.sum_congr rfl fun u hu => by rw [h0 u hu, zero_mul], Finset.sum_const_zero,
        add_zero, Comp.outProb_pure, if_pos rfl, one_mul]
      exact ((prim.uniformCapped p T hp1 hT).2.2.1).le
    · rcases o with _ | u
      · exact Comp.meas_pure _
      · simp only
        split_ifs
        · exact Comp.meas_bind (prim.det_czSplitC p m g₁ u).meas fun _ => Comp.meas_pure _
        · exact Comp.meas_pure _

/-- **A pass lowers the potential with probability `≥ 1/4`** (PDF p. 42: a split "splits any
factor of degree `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`"; the draw succeeds with
probability `≥ 3/4`): on a state with a factor `∏_{s ∈ S}(X − s)`, `|S| ≥ 2`, to split. -/
theorem czPass_low_ge (T : ℕ) (hT : 2 ≤ T) (hp : 9 < p) (R S : Finset (ZMod p))
    (Sp Sl : List (Finset (ZMod p))) (hS : 2 ≤ S.card) (hp2 : ∀ T ∈ Sp, 2 ≤ T.card)
    (hl1 : ∀ T ∈ Sl, T.card = 1) (hsum : ((S :: Sp ++ Sl).map Finset.val).sum = R.val) :
    (4⁻¹ : ℝ≥0∞) ≤ (prim.czPass p T ((p - 1) / 2) () (some ((S :: Sp).map prl, Sl.map prl))).outProb
      (fun o => ∃ st', o = some st' ∧ CZInv R st' ∧
        czPot st' < czPot ((S :: Sp).map prl, Sl.map prl)) := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hT1 : 1 ≤ T := by omega
  set m := (p - 1) / 2
  set good := (Finset.range p).filter fun u : ℕ =>
    0 < (czSet m (u : ZMod p) S).card ∧ (czSet m (u : ZMod p) S).card < S.card
  have hgood : p - 3 ≤ 2 * good.card := czGood_card S hS (by omega : p ≠ 2)
  set f := failProb (prim.uniformCapped p T hp1 hT1).1
  have hf : f ≤ 4⁻¹ := by
    refine ((prim.uniformCapped p T hp1 hT1).2.2.1).le.trans ?_
    calc (2⁻¹ : ℝ≥0∞) ^ T ≤ 2⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
      _ = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
  simp only [List.map_cons, czPass]
  rw [prim.outProb_drawU_bind p T hp1 hT1 (fun o => ?_)]
  · refine le_add_left ?_
    have hterm : ∀ u ∈ good, (match some u with
        | none => Comp.pure none
        | some u => if u < p then prim.czSplitC p m (prl S) u >>=ᶜ fun hq =>
            Comp.pure (some (czNext (prl S) (Sp.map prl) (Sl.map prl) hq)) else Comp.pure none :
          Comp (Option CZState)).outProb (fun o => ∃ st', o = some st' ∧ CZInv R st' ∧
            czPot st' < czPot (prl S :: Sp.map prl, Sl.map prl)) = 1 := by
      intro u hu
      obtain ⟨hur, hpr⟩ := Finset.mem_filter.1 hu
      have hv : ∀ ω, (prim.czSplitC p m (prl S) u >>=ᶜ fun hq =>
          Comp.pure (some (czNext (prl S) (Sp.map prl) (Sl.map prl) hq))).out ω =
          some (some (czNext (prl S) (Sp.map prl) (Sl.map prl)
            (prl (czSet m (u : ZMod p) S), prl (czSetCompl m (u : ZMod p) S)))) :=
        ((prim.detVal_czSplitC m S (Finset.mem_range.1 hur)).bind (f := fun hq =>
          Comp.pure (some (czNext (prl S) (Sp.map prl) (Sl.map prl) hq)))
          (Comp.detVal_pure _)).out
      dsimp only; rw [if_pos (Finset.mem_range.1 hur), Comp.outProb_of_out hv]
      obtain ⟨hI', hpot⟩ := czNext_proper R S Sp Sl hS hp2 hl1 hsum m _ hpr.1 hpr.2
      rw [if_pos ⟨_, rfl, hI', (Nat.lt_succ_self _).trans_eq hpot⟩]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show good ⊆ Finset.range p from Finset.filter_subset _ _) (fun _ _ _ => zero_le))
    rw [Finset.sum_congr rfl fun u hu => by rw [hterm u hu]]
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul]
    calc (4⁻¹ : ℝ≥0∞) ≤ good.card * ((1 - f) / p) := by
          rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (by left; exact_mod_cast
            (show p ≠ 0 by omega)) (by left; exact ENNReal.natCast_ne_top p)]
          have h3 : (3 * 4⁻¹ : ℝ≥0∞) ≤ 1 - f := by
            refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by norm_num) hf) ?_
            calc f + 3 * 4⁻¹ ≤ 4⁻¹ + 3 * 4⁻¹ := by gcongr
              _ = 1 := by
                rw [show (4:ℝ≥0∞)⁻¹ + 3 * 4⁻¹ = ((4⁻¹ + 3 * 4⁻¹ : NNReal) : ℝ≥0∞) by
                  push_cast; rfl]
                norm_num
          have hpg : (p : ℝ≥0∞) ≤ 3 * good.card := by exact_mod_cast (by omega : p ≤ 3 * good.card)
          calc 4⁻¹ * (p : ℝ≥0∞) ≤ 4⁻¹ * (3 * good.card) := by gcongr
            _ = good.card * (3 * 4⁻¹) := by ring
            _ ≤ good.card * (1 - f) := by gcongr
      _ = _ := rfl
  · rcases o with _ | u
    · exact Comp.meas_pure _
    · simp only
      split_ifs
      · exact Comp.meas_bind (prim.det_czSplitC p m _ u).meas fun _ => Comp.meas_pure _
      · exact Comp.meas_pure _

theorem quarter_add : (4 : ℝ≥0∞)⁻¹ + 3 * 4⁻¹ = 1 := by
  rw [show (4:ℝ≥0∞)⁻¹ + 3 * 4⁻¹ = ((4⁻¹ + 3 * 4⁻¹ : NNReal) : ℝ≥0∞) by push_cast; rfl]
  norm_num

theorem seven_eighths : (2 : ℝ≥0∞)⁻¹ * 4⁻¹ + 3 * 4⁻¹ = 7 * 8⁻¹ := by
  rw [show (2:ℝ≥0∞)⁻¹ * 4⁻¹ + 3 * 4⁻¹ = ((2⁻¹ * 4⁻¹ + 3 * 4⁻¹ : NNReal) : ℝ≥0∞) by push_cast; rfl,
    show (7 * 8⁻¹ : ℝ≥0∞) = ((7 * 8⁻¹ : NNReal) : ℝ≥0∞) by
      rw [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num)]; rfl]
  congr 1; norm_num

/-- The arithmetic of one step of the induction: with `Pr[timeout] ≤ 2^{−T}`, `Pr[lower] ≥ 1/4`,
`ε + G(n, k−1) a + G(n, k) b ≤ G(n+1, k)`. -/
theorem czG_step (T n k : ℕ) (hk : 1 ≤ k) (e₀ a b : ℝ≥0∞) (he : e₀ ≤ (2⁻¹ : ℝ≥0∞) ^ T)
    (ha : 4⁻¹ ≤ a) (hab : a + b ≤ 1) :
    e₀ + czG T n (k - 1) * a + czG T n k * b ≤ czG T (n + 1) k := by
  obtain ⟨a', rfl⟩ := le_iff_exists_add.1 ha
  have hab' : a' + b ≤ 3 * 4⁻¹ := by
    rw [← quarter_add, add_assoc] at hab
    exact (ENNReal.add_le_add_iff_left (by norm_num)).1 hab
  have hG : czG T n (k - 1) ≤ czG T n k := czG_mono T n (Nat.sub_le k 1)
  set ε := (2⁻¹ : ℝ≥0∞) ^ T
  set X := (2 : ℝ≥0∞) ^ k * (7 * 8⁻¹) ^ n
  have hA : czG T n (k - 1) ≤ X * 2⁻¹ + n * ε := by
    unfold czG
    gcongr
    split_ifs
    · exact zero_le
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      simp only [X, pow_succ]
      rw [show (2 : ℝ≥0∞) ^ j * 2 * (7 * 8⁻¹) ^ n * 2⁻¹ =
        2 ^ j * (7 * 8⁻¹) ^ n * (2 * 2⁻¹) by ring,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have hB : czG T n k = X + n * ε := by
    unfold czG; rw [if_neg (by omega)]
  calc e₀ + czG T n (k - 1) * (4⁻¹ + a') + czG T n k * b
      = e₀ + czG T n (k - 1) * 4⁻¹ + (czG T n (k - 1) * a' + czG T n k * b) := by ring
    _ ≤ ε + czG T n (k - 1) * 4⁻¹ + (czG T n k * a' + czG T n k * b) := by gcongr
    _ = ε + czG T n (k - 1) * 4⁻¹ + czG T n k * (a' + b) := by ring
    _ ≤ ε + (X * 2⁻¹ + n * ε) * 4⁻¹ + (X + n * ε) * (3 * 4⁻¹) := by
        rw [hB]; gcongr
    _ = X * (2⁻¹ * 4⁻¹ + 3 * 4⁻¹) + ε * (1 + n * (4⁻¹ + 3 * 4⁻¹)) := by ring
    _ = czG T (n + 1) k := by
        rw [seven_eighths, quarter_add]
        unfold czG
        rw [if_neg (by omega)]
        simp only [X, pow_succ, Nat.cast_add, Nat.cast_one]
        ring

/-- **The Cantor–Zassenhaus loop's failure bound**: from a state of potential `k` satisfying the
invariant, after `n` passes the loop has timed out or still has factors of degree `≥ 2` with
probability `≤ 2^k (7/8)^n + n 2^{−T}` (`0` in place of `2^k (7/8)^n` when `k = 0`). -/
theorem czLoop_bad_le (T : ℕ) (hT : 2 ≤ T) (hp : 9 < p) (R : Finset (ZMod p)) :
    ∀ (n : ℕ) (st : CZState), CZInv R st →
      (Comp.iterate (prim.czPass p T ((p - 1) / 2)) (List.replicate n ()) (some st)).outProb
        czBad ≤ czG T n (czPot st)
  | 0, st, hI => by
    classical
    rw [List.replicate_zero, Comp.iterate_nil, Comp.outProb_pure]
    split_ifs with hb
    · have hk : czPot st ≠ 0 := fun h0 => hb st rfl (czPot_eq_zero R st hI h0)
      unfold czG
      rw [if_neg hk, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      exact one_le_pow₀ (by norm_num)
    · exact zero_le
  | n + 1, st, hI => by
    classical
    have hmeas := fun x o => (prim.det_czPass_meas (p := p) T ((p - 1) / 2) x o).1
    rw [List.replicate_succ, Comp.outProb_iterate_cons _ hmeas]
    obtain ⟨Sp, Sl, hst, hp2, hl1, hsum⟩ := hI
    rcases Sp with _ | ⟨S, Sp⟩
    · subst hst
      have hout : ∀ ω, (prim.czPass p T ((p - 1) / 2) ()
          (some (([] : List (Finset (ZMod p))).map prl, Sl.map prl))).out ω =
          some (some (([] : List (Finset (ZMod p))).map prl, Sl.map prl)) := fun ω => rfl
      simp only [hout, Option.elim_some, lintegral_const, measure_univ, mul_one]
      refine (czLoop_bad_le T hT hp R n _ ⟨[], Sl, rfl, by simp, hl1, hsum⟩).trans ?_
      unfold czG
      simp only [List.map_nil, czPot, List.sum_nil, if_true, zero_add, Nat.cast_add,
        Nat.cast_one]
      gcongr
      exact le_self_add
    · subst hst
      set st := ((S :: Sp).map prl, Sl.map prl) with hst
      have hS := hp2 S List.mem_cons_self
      have hk : 1 ≤ czPot st := by
        rw [hst, czPot_prl]; simp only [List.map_cons, List.sum_cons]; omega
      refine (Comp.lintegral_three_le (hmeas () (some st))
        (fun o => (Comp.iterate (prim.czPass p T ((p - 1) / 2)) (List.replicate n ()) o).outProb
          czBad)
        (· = none) (fun o => ∃ st', o = some st' ∧ CZInv R st' ∧ czPot st' < czPot st)
        (fun o => ∃ st', o = some st' ∧ CZInv R st' ∧ czPot st' = czPot st)
        (czG T n (czPot st - 1)) (czG T n (czPot st)) (fun ω o h => ?_)).trans ?_
      · rcases prim.czPass_out T _ R st ⟨S :: Sp, Sl, rfl, hp2, hl1, hsum⟩ ω o h with
          rfl | ⟨st', rfl, hI', hle⟩
        · calc _ ≤ (1 : ℝ≥0∞) := by unfold Comp.outProb; exact prob_le_one
            _ ≤ _ := by simp
        · have IH := czLoop_bad_le T hT hp R n st' hI'
          rcases Nat.lt_or_ge (czPot st') (czPot st) with hlt | hge
          · calc _ ≤ czG T n (czPot st - 1) := IH.trans (czG_mono _ _ (by omega))
              _ ≤ _ := by simp [hI', hlt, hlt.ne]
          · have heq : czPot st' = czPot st := le_antisymm hle hge
            calc _ ≤ czG T n (czPot st) := heq ▸ IH
              _ ≤ _ := by simp [hI', heq]
      · exact czG_step T n _ hk _ _ _ (prim.czPass_none_le T _ (by omega) st)
          (prim.czPass_low_ge T hT hp R S Sp Sl hS
            (fun T hT => hp2 T (List.mem_cons_of_mem _ hT)) hl1 hsum)
          (Comp.outProb_add_le_one (hmeas () (some st)) _ _
            (fun o ⟨s1, h1, _, h1'⟩ ⟨s2, h2, _, h2'⟩ => by rw [h1] at h2; cases h2; omega))

theorem czPot_init_le (R : Finset (ZMod p)) : czPot (czPlace [prl R] ([], [])) ≤ R.card := by
  have h := czPlace_prl [] [] [R]
  simp only [List.map_nil, List.map_cons, List.nil_append] at h
  rw [h, czPot_prl]
  by_cases h2 : 2 ≤ R.card
  · simp [List.filter_cons, h2]
  · simp [List.filter_cons, h2]

/-- **Timeout of Cantor–Zassenhaus root finding** (PDF pp. 41–42, 45): with the splits capped at
`Tcz` and each draw at `T ≥ 2` attempts, `czRootsC` on `∏_{s ∈ R}(X − s)` (`ℓ > 9`) times out
with probability `≤ 2^{|R|} (7/8)^{Tcz} + Tcz 2^{−T}`. -/
theorem czRootsC_none_le (T Tcz : ℕ) (hT : 2 ≤ T) (hp : 9 < p) (R : Finset (ZMod p)) :
    (prim.czRootsC p T ((p - 1) / 2) Tcz (prl R)).outProb (· = none) ≤
      2 ^ R.card * (7 * 8⁻¹ : ℝ≥0∞) ^ Tcz + Tcz * (2⁻¹ : ℝ≥0∞) ^ T := by
  classical
  have hmeas := fun x o => (prim.det_czPass_meas (p := p) T ((p - 1) / 2) x o).1
  have hit := Comp.meas_iterate _ hmeas (List.replicate Tcz ()) (some (czPlace [prl R] ([], [])))
  unfold czRootsC
  rw [Comp.outProb_bind_out hit fun o => (prim.det_czFinishC p _ o).meas]
  calc _ ≤ ∫⁻ ω, ((Comp.iterate (prim.czPass p T ((p - 1) / 2)) (List.replicate Tcz ())
        (some (czPlace [prl R] ([], [])))).out ω).elim 0 (fun o => if czBad o then 1 else 0)
          ∂coinMeasure := by
        refine lintegral_mono fun ω => ?_
        rcases h : (Comp.iterate (prim.czPass p T ((p - 1) / 2)) (List.replicate Tcz ())
          (some (czPlace [prl R] ([], [])))).out ω with _ | o
        · exact le_rfl
        · simp only [Option.elim_some]
          rcases prim.czIter_out T _ R _ _ (czInit_inv R) ω o h with rfl | ⟨st, rfl, hI⟩
          · rw [Comp.outProb_of_out (v := none) (fun _ => rfl)]
            simp [czBad]
          · rw [Comp.outProb_of_out (prim.czFinishC_out R st hI)]
            by_cases h1 : st.1 = []
            · simp [h1]
            · have hb : czBad (some st) := fun st' h' => by cases h'; exact h1
              simp [h1, hb]
    _ = _ := Comp.lintegral_out_ind hit _
    _ ≤ czG T Tcz (czPot (czPlace [prl R] ([], []))) :=
        prim.czLoop_bad_le T hT hp R Tcz _ (czInit_inv R)
    _ ≤ czG T Tcz R.card := czG_mono T Tcz (czPot_init_le R)
    _ ≤ _ := by
        unfold czG
        gcongr
        split_ifs
        · exact zero_le
        · exact le_rfl

end Primitives

/-! ### The sampler of `I_ch(ι)` (PDF p. 42) and its caps (PDF pp. 41, 45)

"To sample uniformly from `I_ch(ι)`, draw `ℓ ∼ Unif((½x_ch, x_ch] ∩ ℤ)` and `k ∼ Unif({1, …, d})`.
Certify `ℓ` prime deterministically by AKS (Section 2.1) […], and verify `ℓ ∤ 2N` and
`gcd(f̃_ι, f̃′_ι) = 1` in `𝔽_ℓ[X]` (equivalently `ℓ ∤ Δ̃_ι`). Compute
`g(X) := gcd(X^ℓ − X, f̃_ι(X))`
[…] and factor `g(X) = ∏(X − s_m)` […] by Cantor–Zassenhaus […]. Output `(ℓ, s_k)` if
`k ≤ r_ℓ`" (PDF p. 42), "capping outer proposals at `⌈exp(2Λ̂_{1/3})⌉` and Cantor–Zassenhaus
splits at `⌈20d(L̂₁+1)²⌉`" (PDF p. 41), each elementary draw at `⌈10(L̂₁+1)²⌉` attempts and
"restart on timeout" (PDF p. 45).

`ℓ = ⌊x_ch/2⌋ + 1 + v` for `v ∼ Unif{0, …, x_ch − ⌊x_ch/2⌋ − 1}` (one §2.1 addition); `k` is
drawn as `k − 1 ∼ Unif{0, …, d − 1}` and the output is the `(k−1)`-th entry of the sorted roots.
A drawn value is used only when it lies in the draw's range (not charged; it fails with
probability `0`). The `Fact ℓ.Prime` the `𝔽_ℓ[X]` routines take is read from the AKS step itself:
`DetCost.runSpec` returns its answer `b` with the proof `b = decide (ℓ.Prime)`, so no second
primality decision is made. Each proposal returns `none` (a timeout: an elementary draw or the
Cantor–Zassenhaus cap), `some none` (rejected) or `some (some (ℓ, s))`. -/

namespace Primitives

variable (prim : Primitives)

/-- The steps after AKS certified `ℓ` prime (PDF p. 42): `ℓ ∤ 2N` (`mul`, `divmod`),
`gcd(f̃, f̃′) = 1` in `𝔽_ℓ[X]`, `g = gcd(f̃, (X^ℓ mod f̃) − X) = gcd(X^ℓ − X, f̃)`, `m = (ℓ−1)/2`
(`subC`, `divmod`), Cantor–Zassenhaus root finding capped at `Tcz` splits, and the output
`(ℓ, s_k)` if `k ≤ r_ℓ`. -/
@[glue_allow GetElem.getElem@Nat rMove,
  glue_allow List.length rCount,
  glue_allow instDecidableEqList rTest]
noncomputable def chPrime (P : Params) (Tcz : ℕ) (ft : List ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    Comp (Option (Option (ℕ × ℕ))) :=
  (prim.mul 2 P.N).run >>=ᶜ fun n2 =>
  (prim.divmod n2 ℓ (FlPoly.natCast_ne_zero ℓ)).run >>=ᶜ fun qr =>
  if qr.2 = 0 then Comp.pure (some none) else
  prim.flRedC ℓ ft >>=ᶜ fun fb =>
  prim.flDerivC ℓ fb >>=ᶜ fun fd =>
  prim.flGcdC ℓ fb fd >>=ᶜ fun g' =>
  if g' ≠ [1] then Comp.pure (some none) else
  prim.flPowModC ℓ [0, 1] ℓ fb >>=ᶜ fun xl =>
  prim.flSubC ℓ xl [0, 1] >>=ᶜ fun w =>
  prim.flGcdC ℓ fb w >>=ᶜ fun g =>
  prim.subC ℓ 1 >>=ᶜ fun l1 =>
  (prim.divmod l1 2 two_ne_zero).run >>=ᶜ fun mq =>
  prim.czRootsC ℓ P.Tel mq.1.toNat Tcz g >>=ᶜ fun o => Comp.pure (match o with
    | none => none
    | some srt => some (if h : k < srt.length then some (ℓ, srt[k]) else none))

/-- The proposal after the draws `v`, `k` (PDF p. 42): `ℓ = ⌊x_ch/2⌋ + 1 + v` (`add`), AKS, and
`chPrime`; a draw outside its range (probability `0`) gives `none`. The draw range `h = x_ch −
⌊x_ch/2⌋` and the offset `hp = ⌊x_ch/2⌋ + 1` are computed once per character draw (`chBoundsC`)
and passed down. -/
noncomputable def chBody (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) (v k : ℕ) :
    Comp (Option (Option (ℕ × ℕ))) :=
  if v < h ∧ k < P.d then
    (prim.add (hp : ℤ) v).run >>=ᶜ fun lz =>
      if h2 : 2 ≤ lz.toNat then (prim.aks lz.toNat h2).runSpec >>=ᶜ fun b =>
        if hb : b.1 = true then
          haveI : Fact lz.toNat.Prime := ⟨of_decide_eq_true (b.2 ▸ hb)⟩
          prim.chPrime P Tcz ft lz.toNat k
        else Comp.pure (some none)
      else Comp.pure (some none)
  else Comp.pure none

/-- **One proposal of the `I_ch(ι)` sampler** (PDF p. 42) for `f̃` stored as `ft` (`repZ f̃`):
draw `v ∼ Unif{0, …, x_ch − ⌊x_ch/2⌋ − 1}` and `k ∼ Unif{0, …, d − 1}` (each capped at `T_el`
attempts, PDF p. 45), then `chBody`; `h` and `hp` are the bounds `chBoundsC` computed. -/
noncomputable def chProp (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) :
    Comp (Option (Option (ℕ × ℕ))) :=
  prim.drawU h P.Tel >>=ᶜ fun ov =>
  prim.drawU P.d P.Tel >>=ᶜ fun ok =>
  match ov, ok with
  | some v, some k => prim.chBody P Tcz ft h hp v k
  | _, _ => Comp.pure none

/-- The bounds of the proposal: `h = x_ch − ⌊x_ch/2⌋` and `hp = ⌊x_ch/2⌋ + 1` for `x_ch =
2^{K_ch}`. For `K_ch ≥ 1`, `h = ⌊x_ch/2⌋ = 2^{K_ch − 1}` (`pow2C`, `K_ch − 1` doublings by `mul`)
and `hp = h + 1` (`add`); the case `K_ch = 0` (`x_ch = 1`, `⌊x_ch/2⌋ = 0`, which does not occur for
large `N`) is a test on the stored `K_ch`, which is not charged. -/
@[glue_allow HSub.hSub@Nat rCount]
noncomputable def chBoundsC (P : Params) : Comp (ℤ × ℤ) :=
  prim.pow2C (P.Kch - 1) >>=ᶜ fun h =>
  (prim.add (if P.Kch = 0 then 0 else h) 1).run >>=ᶜ fun hp => Comp.pure (h, hp)

/-- The proposal at the bounds `x_ch − ⌊x_ch/2⌋` and `⌊x_ch/2⌋ + 1` that `chBoundsC` computes. -/
noncomputable abbrev chPropAt (P : Params) (Tcz : ℕ) (ft : List ℤ) :
    Comp (Option (Option (ℕ × ℕ))) :=
  prim.chProp P Tcz ft (P.xch - P.xch / 2) (P.xch / 2 + 1)

/-- The proposal body at the same bounds. -/
noncomputable abbrev chBodyAt (P : Params) (Tcz : ℕ) (ft : List ℤ) (v k : ℕ) :
    Comp (Option (Option (ℕ × ℕ))) :=
  prim.chBody P Tcz ft (P.xch - P.xch / 2) (P.xch / 2 + 1) v k

/-- The Cantor–Zassenhaus cap `⌈20d(L̂₁+1)²⌉` (PDF pp. 41, 45). -/
noncomputable def Tcz (P : Params) : ℕ := ⌈20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2⌉₊

/-- **The capped sampler of `I_ch(ι)`** (Lemma 5.1(3), PDF pp. 41–42, 45) for `f̃_ι = f`: the
bounds `chBoundsC` once, then at most `T_out` proposals. -/
@[glue_allow FlPoly.repZ rMove]
noncomputable def chDraw (P : Params) (f : ℤ[X]) : Comp (Option (ℕ × ℕ)) :=
  prim.chBoundsC P >>=ᶜ fun b =>
    Comp.capLoop (P.Tout) (prim.chProp P (Tcz P) (FlPoly.repZ f) b.1.toNat b.2.toNat)

/-- The capped loop of proposals at the bounds `chBoundsC` computes. -/
noncomputable abbrev chDrawAt (P : Params) (f : ℤ[X]) : Comp (Option (ℕ × ℕ)) :=
  Comp.capLoop (P.Tout) (prim.chPropAt P (Tcz P) (FlPoly.repZ f))

theorem mh_pure {α : Type} (a : α) : (Comp.pure a).Meas ∧ (Comp.pure a).Returns :=
  ⟨Comp.meas_pure a, fun _ => rfl⟩

theorem mh_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas ∧ c.Returns)
    (hf : ∀ x, (f x).Meas ∧ (f x).Returns) : (c >>=ᶜ f).Meas ∧ (c >>=ᶜ f).Returns :=
  ⟨Comp.meas_bind hc.1 fun x => (hf x).1, Comp.returns_bind hc.2 fun x => (hf x).2⟩

theorem mh_det {α : Type} {c : Comp α} (h : c.Det) : c.Meas ∧ c.Returns := ⟨h.meas, h.returns⟩

theorem mh_chPrime (P : Params) (Tcz : ℕ) (ft : List ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (prim.chPrime P Tcz ft ℓ k).Meas ∧ (prim.chPrime P Tcz ft ℓ k).Returns := by
  unfold chPrime
  refine mh_bind (mh_det (Comp.det_run _)) fun n2 => ?_
  refine mh_bind (mh_det (Comp.det_run _)) fun qr => ?_
  split_ifs
  · exact mh_pure _
  refine mh_bind (mh_det (by det_tac)) fun fb => ?_
  refine mh_bind (mh_det (by det_tac)) fun fd => ?_
  refine mh_bind (mh_det (by det_tac)) fun g' => ?_
  split_ifs
  · exact mh_pure _
  refine mh_bind (mh_det (by det_tac)) fun xl => ?_
  refine mh_bind (mh_det (by det_tac)) fun w => ?_
  refine mh_bind (mh_det (by det_tac)) fun g => ?_
  refine mh_bind (mh_det (Comp.det_run _)) fun l1 => ?_
  refine mh_bind (mh_det (Comp.det_run _)) fun mq => ?_
  exact mh_bind ⟨prim.meas_czRootsC _ _ _ _, prim.returns_czRootsC _ _ _ _⟩ fun _ => mh_pure _

theorem mh_chBody (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) (v k : ℕ) :
    (prim.chBody P Tcz ft h hp v k).Meas ∧ (prim.chBody P Tcz ft h hp v k).Returns := by
  unfold chBody
  split_ifs
  · refine mh_bind (mh_det (Comp.det_run _)) fun lz => ?_
    by_cases h2 : 2 ≤ lz.toNat
    · rw [dif_pos h2]
      refine mh_bind (mh_det (Comp.det_runSpec _)) fun b => ?_
      by_cases hb : b.1 = true
      · rw [dif_pos hb]
        exact @Primitives.mh_chPrime prim P Tcz ft lz.toNat ⟨of_decide_eq_true (b.2 ▸ hb)⟩ k
      · rw [dif_neg hb]; exact mh_pure _
    · rw [dif_neg h2]; exact mh_pure _
  · exact mh_pure _

theorem mh_chProp (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) :
    (prim.chProp P Tcz ft h hp).Meas ∧ (prim.chProp P Tcz ft h hp).Returns := by
  unfold chProp
  refine mh_bind ⟨prim.meas_drawU _ _, prim.returns_drawU _ _⟩ fun ov => ?_
  refine mh_bind ⟨prim.meas_drawU _ _, prim.returns_drawU _ _⟩ fun ok => ?_
  rcases ov with _ | v <;> rcases ok with _ | k
  · exact mh_pure _
  · exact mh_pure _
  · exact mh_pure _
  · exact prim.mh_chBody P Tcz ft h hp v k

theorem meas_chProp (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) :
    (prim.chProp P Tcz ft h hp).Meas :=
  (prim.mh_chProp P Tcz ft h hp).1

theorem returns_chProp (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) :
    (prim.chProp P Tcz ft h hp).Returns :=
  (prim.mh_chProp P Tcz ft h hp).2

theorem meas_chPropAt (P : Params) (Tcz : ℕ) (ft : List ℤ) : (prim.chPropAt P Tcz ft).Meas :=
  prim.meas_chProp P Tcz ft _ _

theorem mh_chBoundsC (P : Params) : (prim.chBoundsC P).Meas ∧ (prim.chBoundsC P).Returns := by
  unfold chBoundsC
  refine mh_bind ⟨prim.meas_pow2C _, fun ω => ?_⟩ fun h => ?_
  · have := prim.out_pow2C (P.Kch - 1) ω
    simp only [Comp.out, Option.map_eq_some_iff] at this
    obtain ⟨p, hp, -⟩ := this
    rw [hp]; rfl
  refine mh_bind (mh_det (Comp.det_run _)) fun hp => ?_
  exact mh_pure _

/-- The bounds are deterministic: `(2^{K_ch − 1}, ⌊x_ch/2⌋ + 1)` on every coin sequence. -/
theorem out_chBoundsC (P : Params) (ω : ℕ → Bool) :
    (prim.chBoundsC P).out ω =
      some (2 ^ (P.Kch - 1), (if P.Kch = 0 then 0 else 2 ^ (P.Kch - 1)) + 1) := by
  simp only [chBoundsC, Comp.out_bind, prim.out_pow2C, DetCost.out_run, Option.bind_some]
  rfl

/-- The bounds as natural numbers are `x_ch − ⌊x_ch/2⌋` and `⌊x_ch/2⌋ + 1`. -/
theorem chBounds_toNat (P : Params) :
    ((2 : ℤ) ^ (P.Kch - 1)).toNat = P.xch - P.xch / 2 ∧
      (((if P.Kch = 0 then 0 else (2 : ℤ) ^ (P.Kch - 1)) + 1 : ℤ)).toNat = P.xch / 2 + 1 := by
  unfold Params.xch
  rcases h : P.Kch with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [h3, h2]
    constructor <;> omega

/-- The capped sampler is measurable. -/
theorem meas_chDraw (P : Params) (f : ℤ[X]) : (prim.chDraw P f).Meas :=
  Comp.meas_bind (prim.mh_chBoundsC P).1 fun _ => Comp.meas_capLoop (prim.meas_chProp P _ _ _ _) _

/-- **The capped sampler returns a value on every coin sequence.** -/
theorem returns_chDraw (P : Params) (f : ℤ[X]) : (prim.chDraw P f).Returns :=
  Comp.returns_bind (prim.mh_chBoundsC P).2 fun _ =>
    Comp.returns_capLoop (prim.returns_chProp P _ _ _ _) _

/-- The draw's value on `ω` is the loop's at the bounds, on the odd coins. -/
theorem out_chDraw (P : Params) (f : ℤ[X]) (ω : ℕ → Bool) :
    (prim.chDraw P f).out ω = (prim.chDrawAt P f).out (odds ω) := by
  unfold chDraw
  rw [Comp.out_bind, prim.out_chBoundsC, Option.bind_some]
  obtain ⟨h1, h2⟩ := chBounds_toNat P
  simp only [h1, h2]

/-- The draw's law is the loop's at the bounds. -/
theorem outProb_chDraw (P : Params) (f : ℤ[X]) (Q : Option (ℕ × ℕ) → Prop) :
    (prim.chDraw P f).outProb Q = (prim.chDrawAt P f).outProb Q := by
  unfold chDraw
  rw [Comp.outProb_det_bind (prim.mh_chBoundsC P).1 (prim.out_chBoundsC P)
    (fun _ => Comp.meas_capLoop (prim.meas_chProp P _ _ _ _) _)]
  obtain ⟨h1, h2⟩ := chBounds_toNat P
  simp only [h1, h2]

end Primitives

end IntegerFactorization
