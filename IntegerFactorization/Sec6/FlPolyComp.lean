import IntegerFactorization.Capped
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Data.List.GetD
import Mathlib.Data.List.TakeWhile

/-!
# Arithmetic in `𝔽_ℓ[X]` as computations (Lemma 5.1(3), PDF p. 42)

Proof of Lemma 5.1(3) (PDF p. 42): "verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃_ι′) = 1` in `𝔽_ℓ[X]`
(equivalently `ℓ ∤ Δ̃_ι`). Compute `g(X) := gcd(X^ℓ − X, f̃_ι(X)) ∈ 𝔽_ℓ[X]` (`r_ℓ := deg g ≤ d`)
and factor `g(X) = ∏_{m=1}^{r_ℓ} (X − s_m)` (`0 ≤ s₁ < ⋯ < s_{r_ℓ} < ℓ`) by Cantor–Zassenhaus
(taking `gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))` for `u ∼ Unif(𝔽_ℓ)`, which splits any factor of
degree `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`, verified zero-error by multiplication)."

Neither §2.1 nor p. 42 states the cost of any `𝔽_ℓ[X]` step, so (charging rule) each routine here
is a loop of charged §2.1 integer primitives: `add`, `mul`, `divmod` (reduction mod `ℓ`), `xgcd`
(inverse of a leading coefficient), and every comparison, equality test and negation charged as
the §2.1 subtraction (`eqC`, `negC`). Every list loop charges its counter (`loopStep`,
`loopStop`); every test's bit is consumed by a branch. The routines:

* `flRedC`: reduction of an integer polynomial mod `ℓ` (`f̃_ι ↦ f̃_ι mod ℓ`);
* `flAddC`, `flSubC`, `flMulC`: sum, difference (`X^ℓ − X`, `(X + u)^{(ℓ−1)/2} − 1`), product;
* `flDivModC`, `flRemC`: long division (inverse of the divisor's leading coefficient by `xgcd`);
* `flGcdC`: Euclid's gcd, made monic (Mathlib's normalized `gcd`);
* `flPowModC`: `bⁿ mod g` by square-and-multiply (`X^ℓ mod g`, `(X + u)^{(ℓ−1)/2} mod g`);
* `flDerivC`: the formal derivative (`f̃_ι′`);
* `flProdLinC`, `flEqC`: `∏ (X − s_m)` and the equality test (the check by multiplication).

**Representation.** A polynomial over `𝔽_ℓ` is stored as the list of its coefficients, lowest
degree first, each an integer in `{0, …, ℓ−1}`, with no trailing zeros (`rep ℓ P`); its length
(one more than the degree, `0` for the zero polynomial) is stored with it. `toPoly ℓ l` reads a
list back as an element of `(ZMod ℓ)[X]`. Each routine's value is proved to be `rep` of the
Mathlib operation on the inputs (`DetVal`: the computation reads no coins and returns that value
at one fixed cost on every coin sequence, hence halts and is measurable).

The recursions of `flGcdAuxC` and `flPowAuxC` carry a natural-number bound `fuel` only so that
Lean accepts them as terminating; the bound used always exceeds the number of passes
(`detVal_flGcdAuxC`, `detVal_flPowAuxC`), so it is never reached.
-/

namespace IntegerFactorization

open Polynomial
open scoped _root_.IntegerFactorization.Comp

/-- A list is stored as its entries (and one cell for its end). -/
instance {α : Type} [Sized α] : Sized (List α) := ⟨fun l => (l.map Sized.bits).sum + 1⟩

namespace Comp

/-- `c` reads no coins and returns `v` at one fixed cost on every coin sequence. -/
def DetVal {α : Type} (c : Comp α) (v : α) : Prop := ∃ k : Cost, ∀ ω, c ω = some (v, k)

end Comp

namespace FlPoly

/-- A coefficient list (lowest degree first) read as a polynomial over `R` (Horner form). -/
noncomputable def toPolyR (R : Type) [CommRing R] : List ℤ → R[X]
  | [] => 0
  | a :: l => C (a : R) + X * toPolyR R l

/-- A coefficient list read as a polynomial over `𝔽_ℓ = ZMod ℓ`. -/
scoped notation:max "toPoly " p:max => toPolyR (ZMod p)

/-- Every entry lies in `{0, …, ℓ−1}`. -/
def Red (p : ℕ) (l : List ℤ) : Prop := ∀ a ∈ l, 0 ≤ a ∧ a < p

/-- No trailing zero. -/
def Norm (l : List ℤ) : Prop := ∀ h : l ≠ [], l.getLast h ≠ 0

/-- The stored form of a polynomial over `𝔽_ℓ`: reduced entries, no trailing zero. -/
def Good (p : ℕ) (l : List ℤ) : Prop := Red p l ∧ Norm l

/-- Strip trailing zeros. -/
def normV (l : List ℤ) : List ℤ := (l.reverse.dropWhile fun a => decide (a = 0)).reverse

/-- The stored form `rep ℓ P` of `P ∈ 𝔽_ℓ[X]`: its coefficients `0, …, deg P` as integers in
`{0, …, ℓ−1}` (the empty list for `P = 0`). -/
noncomputable def rep (p : ℕ) (P : (ZMod p)[X]) : List ℤ :=
  normV ((List.range (P.natDegree + 1)).map fun i => ((P.coeff i).val : ℤ))

/-- The coefficient list of an integer polynomial, the input form of `f̃_ι ∈ ℤ[X]`. -/
noncomputable def repZ (f : ℤ[X]) : List ℤ := (List.range (f.natDegree + 1)).map f.coeff

/-- Pairwise combination, the longer list's tail passed through. -/
def zipV (g : ℤ → ℤ → ℤ) : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: l, [] => a :: l
  | x :: a, y :: b => g x y :: zipV g a b

/-- `[k a₀, (k+1) a₁, (k+2) a₂, …]` reduced mod `ℓ`. -/
def scaleV (p : ℕ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: l => (k * a) % p :: scaleV p (k + 1) l

theorem natCast_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℤ) ≠ 0 :=
  Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero

end FlPoly

namespace Primitives

open FlPoly

variable (prim : Primitives) (p : ℕ) [Fact p.Prime]

/-- `a mod ℓ ∈ {0, …, ℓ−1}` by the §2.1 division with remainder. -/
noncomputable def modPC (a : ℤ) : Comp ℤ :=
  (prim.divmod a p (natCast_ne_zero p)).run >>=ᶜ fun qr => Comp.pure qr.2

/-- `(x + y) mod ℓ`. -/
noncomputable def addModC (x y : ℤ) : Comp ℤ := (prim.add x y).run >>=ᶜ prim.modPC p

/-- `(x y) mod ℓ`. -/
noncomputable def mulModC (x y : ℤ) : Comp ℤ := (prim.mul x y).run >>=ᶜ prim.modPC p

/-- `(−y) mod ℓ`. -/
noncomputable def negModC (y : ℤ) : Comp ℤ := prim.negC y >>=ᶜ prim.modPC p

/-- Apply `f` to every entry; the loop counter is charged. -/
noncomputable def flMapC (f : ℤ → Comp ℤ) : List ℤ → Comp (List ℤ)
  | [] => prim.loopStop (Comp.pure [])
  | a :: l => prim.loopStep (l.length + 1)
      (f a >>=ᶜ fun x => flMapC f l >>=ᶜ fun r => Comp.pure (x :: r))

/-- Combine entries pairwise by `f`, passing the longer list's tail through; the loop counter is
charged. -/
noncomputable def flZipC (f : ℤ → ℤ → Comp ℤ) : List ℤ → List ℤ → Comp (List ℤ)
  | [], b => prim.loopStop (Comp.pure b)
  | a :: l, [] => prim.loopStop (Comp.pure (a :: l))
  | x :: a, y :: b => prim.loopStep (min a.length b.length + 1)
      (f x y >>=ᶜ fun z => flZipC f a b >>=ᶜ fun r => Comp.pure (z :: r))

/-- Drop leading zeros, each zero test charged (`eqC`), stopping at the first nonzero entry. -/
noncomputable def flDropC : List ℤ → Comp (List ℤ)
  | [] => prim.loopStop (Comp.pure [])
  | a :: l => prim.loopStep (l.length + 1)
      (prim.eqC a 0 >>=ᶜ fun z => if z then flDropC l else Comp.pure (a :: l))

/-- Strip trailing zeros (read from the top coefficient down). -/
noncomputable def flNormC (l : List ℤ) : Comp (List ℤ) :=
  prim.flDropC l.reverse >>=ᶜ fun r => Comp.pure r.reverse

/-- Entrywise sum mod `ℓ` (trailing zeros not stripped). -/
noncomputable def flAddRawC (a b : List ℤ) : Comp (List ℤ) := prim.flZipC (prim.addModC p) a b

/-- Entrywise negation mod `ℓ`. -/
noncomputable def flNegRawC (b : List ℤ) : Comp (List ℤ) := prim.flMapC (prim.negModC p) b

/-- `c · b` mod `ℓ`, entrywise. -/
noncomputable def flSmulRawC (c : ℤ) (b : List ℤ) : Comp (List ℤ) :=
  prim.flMapC (prim.mulModC p c) b

/-- `a − b` mod `ℓ`, entrywise (trailing zeros not stripped). -/
noncomputable def flSubRawC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flNegRawC p b >>=ᶜ fun nb => prim.flAddRawC p a nb

/-- Schoolbook product `(x + X a) b = x b + X (a b)`; the loop counter is charged. -/
noncomputable def flMulRawC : List ℤ → List ℤ → Comp (List ℤ)
  | [], _ => prim.loopStop (Comp.pure [])
  | x :: a, b => prim.loopStep (a.length + 1)
      (prim.flSmulRawC p x b >>=ᶜ fun xb => flMulRawC a b >>=ᶜ fun r =>
        prim.flAddRawC p xb (0 :: r))

/-- **Reduction mod `ℓ`** of an integer polynomial (`f̃_ι mod ℓ`). -/
noncomputable def flRedC (l : List ℤ) : Comp (List ℤ) :=
  prim.flMapC (prim.modPC p) l >>=ᶜ prim.flNormC

/-- **Sum** in `𝔽_ℓ[X]`. -/
noncomputable def flAddC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flAddRawC p a b >>=ᶜ prim.flNormC

/-- **Difference** in `𝔽_ℓ[X]`. -/
noncomputable def flSubC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flSubRawC p a b >>=ᶜ prim.flNormC

/-- **Product** in `𝔽_ℓ[X]`. -/
noncomputable def flMulC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flMulRawC p a b >>=ᶜ prim.flNormC

/-- The inverse of `c` mod `ℓ` (`0 < c < ℓ`): `xgcd(c, ℓ)` gives `s` with `s c + t ℓ = 1`;
return `s mod ℓ`. -/
noncomputable def flInvC (c : ℤ) : Comp ℤ :=
  (prim.xgcd c p).run >>=ᶜ fun v => prim.modPC p v.2.1

/-- Long division by `b` (whose top coefficient has inverse `inv`), by recursion on the dividend
`x + X a`: from `a = q′ b + r′`, set `s = x + X r′`; if `s` has the length of `b`,
`c = lead(s) · inv`, quotient `c + X q′` and remainder `s − c b`; otherwise quotient `X q′` and
remainder `s`. The length test is charged (`eqC`), the loop counter too. -/
noncomputable def flDivAuxC (b : List ℤ) (inv : ℤ) : List ℤ → Comp (List ℤ × List ℤ)
  | [] => prim.loopStop (Comp.pure ([], []))
  | x :: a => prim.loopStep (a.length + 1) (flDivAuxC b inv a >>=ᶜ fun qr =>
      prim.eqC ((x :: qr.2).length : ℤ) (b.length : ℤ) >>=ᶜ fun e =>
      if e then
        prim.mulModC p ((x :: qr.2).getLastD 0) inv >>=ᶜ fun c =>
        prim.flSmulRawC p c b >>=ᶜ fun cb => prim.flSubRawC p (x :: qr.2) cb >>=ᶜ fun t =>
        prim.flNormC t >>=ᶜ fun r => Comp.pure (c :: qr.1, r)
      else prim.flNormC (x :: qr.2) >>=ᶜ fun r => Comp.pure (0 :: qr.1, r))

/-- **Long division** in `𝔽_ℓ[X]`: quotient and remainder. -/
noncomputable def flDivModC (a b : List ℤ) : Comp (List ℤ × List ℤ) :=
  prim.flInvC p (b.getLastD 0) >>=ᶜ fun inv => prim.flDivAuxC p b inv a >>=ᶜ fun qr =>
    prim.flNormC qr.1 >>=ᶜ fun q => Comp.pure (q, qr.2)

/-- **Remainder** in `𝔽_ℓ[X]`. -/
noncomputable def flRemC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flDivModC p a b >>=ᶜ fun qr => Comp.pure qr.2

/-- Euclid's loop: while `b ≠ 0` (the length test charged), `(a, b) ← (b, a mod b)`. -/
noncomputable def flGcdAuxC : ℕ → List ℤ → List ℤ → Comp (List ℤ)
  | 0, a, _ => Comp.pure a
  | fuel + 1, a, b => prim.eqC (b.length : ℤ) 0 >>=ᶜ fun z => if z then Comp.pure a else
      prim.flRemC p a b >>=ᶜ fun r => flGcdAuxC fuel b r

/-- **gcd** in `𝔽_ℓ[X]`: Euclid's loop, then division by the leading coefficient (monic). -/
noncomputable def flGcdC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flGcdAuxC p (b.length + 1) a b >>=ᶜ fun g => prim.flInvC p (g.getLastD 0) >>=ᶜ fun inv =>
    prim.flSmulRawC p inv g >>=ᶜ prim.flNormC

/-- Square-and-multiply: `baseⁿ mod g` from `base` already reduced mod `g`. The exponent is the
loop counter: its zero test (`eqC`) and halving (`divmod` by `2`) are charged, as is the parity
test of the bit. -/
noncomputable def flPowAuxC (g base : List ℤ) : ℕ → ℕ → Comp (List ℤ)
  | 0, _ => Comp.pure []
  | fuel + 1, n => prim.eqC (n : ℤ) 0 >>=ᶜ fun z => if z then prim.flRemC p [1] g else
      (prim.divmod (n : ℤ) 2 two_ne_zero).run >>=ᶜ fun qr =>
      flPowAuxC g base fuel qr.1.toNat >>=ᶜ fun h =>
      prim.flMulC p h h >>=ᶜ fun h2 => prim.flRemC p h2 g >>=ᶜ fun h3 =>
      prim.eqC qr.2 0 >>=ᶜ fun ev => if ev then Comp.pure h3 else
        prim.flMulC p h3 base >>=ᶜ fun h4 => prim.flRemC p h4 g

/-- **`bⁿ mod g`** in `𝔽_ℓ[X]` by square-and-multiply. -/
noncomputable def flPowModC (b : List ℤ) (n : ℕ) (g : List ℤ) : Comp (List ℤ) :=
  prim.flRemC p b g >>=ᶜ fun b' => prim.flPowAuxC p g b' (n + 1) n

/-- `[k a₀, (k+1) a₁, …]` mod `ℓ`; the index `k` is advanced by `add`, the loop counter
charged. -/
noncomputable def flScaleC : ℤ → List ℤ → Comp (List ℤ)
  | _, [] => prim.loopStop (Comp.pure [])
  | k, a :: l => prim.loopStep (l.length + 1) (prim.mulModC p k a >>=ᶜ fun x =>
      (prim.add k 1).run >>=ᶜ fun k' => flScaleC k' l >>=ᶜ fun r => Comp.pure (x :: r))

/-- **Formal derivative** in `𝔽_ℓ[X]`: `[0 a₀, 1 a₁, 2 a₂, …]` without its first entry. -/
noncomputable def flDerivC (l : List ℤ) : Comp (List ℤ) :=
  prim.flScaleC p 0 l >>=ᶜ fun s => prim.flNormC s.tail

/-- Entrywise equality of two lists of the same length, each test charged (`eqC`), stopping at
the first difference; the loop counter is charged. -/
noncomputable def flEqListC : List ℤ → List ℤ → Comp Bool
  | [], _ => prim.loopStop (Comp.pure true)
  | _ :: _, [] => prim.loopStop (Comp.pure false)
  | x :: a, y :: b => prim.loopStep (a.length + 1)
      (prim.eqC x y >>=ᶜ fun e => if e then flEqListC a b else Comp.pure false)

/-- **Equality test** in `𝔽_ℓ[X]`: lengths (charged `eqC`), then entries. -/
noncomputable def flEqC (a b : List ℤ) : Comp Bool :=
  prim.eqC (a.length : ℤ) (b.length : ℤ) >>=ᶜ fun e => if e then prim.flEqListC a b
    else Comp.pure false

/-- **`∏ (X − s_m)`** in `𝔽_ℓ[X]` (the check by multiplication): `X − s = [(−s) mod ℓ, 1]`,
multiplied in turn; the loop counter is charged. -/
noncomputable def flProdLinC : List ℤ → Comp (List ℤ)
  | [] => prim.loopStop (Comp.pure [1])
  | u :: s => prim.loopStep (s.length + 1) (prim.negModC p u >>=ᶜ fun v =>
      flProdLinC s >>=ᶜ fun r => prim.flMulC p [v, 1] r)

end Primitives

/-! ### Deterministic computations -/

namespace Comp

variable {α β : Type} {c : Comp α} {v : α}

theorem DetVal.out (h : c.DetVal v) (ω : ℕ → Bool) : c.out ω = some v := by
  obtain ⟨k, hk⟩ := h
  simp [Comp.out, hk]

theorem DetVal.halts (h : c.DetVal v) : c.Halts := Comp.halts_of_out h.out

theorem DetVal.meas (h : c.DetVal v) : c.Meas := by
  obtain ⟨k, hk⟩ := h
  have : c = fun _ => some (v, k) := funext hk
  rw [this]
  exact Comp.meas_of_const _

theorem DetVal.congr {w : α} (h : c.DetVal v) (e : v = w) : c.DetVal w := e ▸ h

theorem detVal_pure (a : α) : (Comp.pure a).DetVal a := ⟨⟨0, 0⟩, fun _ => rfl⟩

theorem DetVal.bind [Sized α] {f : α → Comp β} {w : β} (hc : c.DetVal v) (hf : (f v).DetVal w) :
    (c >>=ᶜ f).DetVal w := by
  obtain ⟨k₁, h₁⟩ := hc
  obtain ⟨k₂, h₂⟩ := hf
  exact ⟨⟨k₁.time + k₂.time, max k₁.space (Sized.bits v + k₂.space)⟩, fun ω => by
    simp only [Comp.bind, h₁, h₂, Option.bind_some, Option.map_some]⟩

end Comp

theorem DetCost.detVal_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.DetVal v := ⟨_, fun _ => rfl⟩

namespace Primitives

variable (prim : Primitives)

theorem detVal_subC (a b : ℤ) : (prim.subC a b).DetVal (a - b) :=
  (DetCost.detVal_run _).congr (sub_eq_add_neg a b).symm

theorem detVal_eqC (a b : ℤ) : (prim.eqC a b).DetVal (decide (a = b)) := by
  unfold eqC
  exact (Comp.DetVal.bind (prim.detVal_subC a b)
    (Comp.detVal_pure (decide (a - b = 0)))).congr (by simp [sub_eq_zero])

theorem detVal_negC (a : ℤ) : (prim.negC a).DetVal (-a) :=
  (prim.detVal_subC 0 a).congr (zero_sub a)

theorem detVal_loopStep {α : Type} (k : ℕ) {c : Comp α} {v : α} (h : c.DetVal v) :
    (prim.loopStep k c).DetVal v :=
  Comp.DetVal.bind (prim.detVal_eqC _ _) (Comp.DetVal.bind (DetCost.detVal_run _) h)

theorem detVal_loopStop {α : Type} {c : Comp α} {v : α} (h : c.DetVal v) :
    (prim.loopStop c).DetVal v :=
  Comp.DetVal.bind (prim.detVal_eqC _ _) h

end Primitives

/-! ### Coefficient lists -/

namespace FlPoly

section Ring

variable {R : Type} [CommRing R]

@[simp] theorem toPolyR_nil : toPolyR R [] = 0 := rfl

@[simp] theorem toPolyR_cons (a : ℤ) (l : List ℤ) :
    toPolyR R (a :: l) = C (a : R) + X * toPolyR R l := rfl

theorem coeff_toPolyR : ∀ (l : List ℤ) (i : ℕ), (toPolyR R l).coeff i = ((l.getD i 0 : ℤ) : R)
  | [], i => by simp
  | a :: l, 0 => by
    rw [toPolyR_cons, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero]; simp
  | a :: l, i + 1 => by
    rw [toPolyR_cons, coeff_add, coeff_C_succ, coeff_X_mul, coeff_toPolyR l i]; simp

theorem toPolyR_replicate : ∀ k : ℕ, toPolyR R (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, toPolyR_replicate k]

theorem toPolyR_append_replicate : ∀ (l : List ℤ) (k : ℕ),
    toPolyR R (l ++ List.replicate k 0) = toPolyR R l
  | [], k => by simp [toPolyR_replicate]
  | a :: l, k => by simp [toPolyR_append_replicate l k]

theorem degree_toPolyR_lt (l : List ℤ) : (toPolyR R l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPolyR, List.getD_eq_default _ _ hm, Int.cast_zero]

theorem toPolyR_map (p : ℕ) : ∀ l : List ℤ,
    toPolyR (ZMod p) l = (toPolyR ℤ l).map (Int.castRingHom (ZMod p))
  | [] => by simp
  | a :: l => by simp [toPolyR_map p l]

/-- The coefficient list of `f ∈ ℤ[X]` reads back as `f`. -/
theorem toPolyR_repZ (f : ℤ[X]) : toPolyR ℤ (repZ f) = f := by
  ext i
  rw [coeff_toPolyR, repZ, List.getD_eq_getElem?_getD, List.getElem?_map, Int.cast_id]
  by_cases h : i < f.natDegree + 1
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem toPolyR_dropWhile_reverse : ∀ m : List ℤ,
    toPolyR R (m.dropWhile fun a => decide (a = 0)).reverse = toPolyR R m.reverse
  | [] => rfl
  | a :: t => by
    rw [List.dropWhile_cons]
    by_cases ha : a = 0
    · simp only [ha, decide_true, ite_true, List.reverse_cons]
      rw [toPolyR_dropWhile_reverse t, ← List.replicate_one, toPolyR_append_replicate]
    · simp [ha]

theorem toPolyR_normV (l : List ℤ) : toPolyR R (normV l) = toPolyR R l := by
  rw [normV, toPolyR_dropWhile_reverse, List.reverse_reverse]

theorem coeff_last (l : List ℤ) (h : l ≠ []) :
    (toPolyR R l).coeff (l.length - 1) = (l.getLast h : R) := by
  have := List.length_pos_iff.2 h
  rw [coeff_toPolyR, List.getD_eq_getElem (l := l) (d := 0) (by omega), List.getLast_eq_getElem]

end Ring

theorem norm_normV (l : List ℤ) : Norm (normV l) := by
  intro h
  simp only [normV] at h ⊢
  rw [List.getLast_reverse]
  have := List.head_dropWhile_not (fun a => decide (a = 0)) (l := l.reverse) (by simpa using h)
  simpa using this

theorem length_normV_le (l : List ℤ) : (normV l).length ≤ l.length := by
  simp only [normV, List.length_reverse]
  exact (List.length_dropWhile_le _ _).trans (List.length_reverse ..).le

section ZMod

variable {p : ℕ} [hp : Fact p.Prime]

theorem one_lt_p : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem red_nil : Red p [] := by simp [Red]

omit hp in
theorem red_cons {a : ℤ} {l : List ℤ} : Red p (a :: l) ↔ (0 ≤ a ∧ a < p) ∧ Red p l := by
  simp [Red]

omit hp in
theorem red_normV {l : List ℤ} (hl : Red p l) : Red p (normV l) := by
  intro a ha
  simp only [normV, List.mem_reverse] at ha
  exact hl a (List.mem_reverse.1 ((List.dropWhile_sublist _).subset ha))

theorem emod_red (a : ℤ) : 0 ≤ a % p ∧ a % p < p :=
  ⟨Int.emod_nonneg a (natCast_ne_zero p),
    Int.emod_lt_of_pos a (by have := one_lt_p (p := p); omega)⟩

theorem cast_emod (a : ℤ) : (((a % p : ℤ)) : ZMod p) = a := ZMod.intCast_mod a p

theorem cast_inj {a b : ℤ} (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p)
    (h : (a : ZMod p) = b) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at h

theorem cast_ne_zero {a : ℤ} (ha : 0 ≤ a ∧ a < p) (h0 : a ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h
  exact h0 (cast_inj ha ⟨le_rfl, by have := one_lt_p (p := p); omega⟩ (by simpa using h))

omit hp in
theorem good_nil : Good p [] := ⟨red_nil, fun h => absurd rfl h⟩

omit hp in
theorem last_red {l : List ℤ} (hl : Good p l) (h : l ≠ []) :
    0 ≤ l.getLast h ∧ l.getLast h < p :=
  hl.1 _ (List.getLast_mem h)

theorem last_ne {l : List ℤ} (hl : Good p l) (h : l ≠ []) : (l.getLast h : ZMod p) ≠ 0 :=
  cast_ne_zero (last_red hl h) (hl.2 h)

/-- For a stored polynomial, `deg < n` exactly when the list has at most `n` entries. -/
theorem degree_lt_iff {l : List ℤ} (hl : Good p l) (n : ℕ) :
    (toPoly p l).degree < n ↔ l.length ≤ n := by
  constructor
  · intro hd
    by_cases h : l = []
    · simp [h]
    · have h1 := le_degree_of_ne_zero (p := toPoly p l) (n := l.length - 1)
        (by rw [coeff_last l h]; exact last_ne hl h)
      have h2 : ((l.length - 1 : ℕ) : WithBot ℕ) < n := lt_of_le_of_lt h1 hd
      have h3 : l.length - 1 < n := by exact_mod_cast h2
      have := List.length_pos_iff.2 h
      omega
  · intro hn
    exact lt_of_lt_of_le (degree_toPolyR_lt l) (by exact_mod_cast hn)

theorem degree_eq {l : List ℤ} (hl : Good p l) (h : l ≠ []) :
    (toPoly p l).degree = (l.length - 1 : ℕ) := by
  refine degree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeff_last l h]; exact last_ne hl h)
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have hm' : l.length - 1 < m := by exact_mod_cast hm
  rw [coeff_toPolyR, List.getD_eq_default _ _ (by omega), Int.cast_zero]

theorem natDegree_eq {l : List ℤ} (hl : Good p l) (h : l ≠ []) :
    (toPoly p l).natDegree = l.length - 1 :=
  natDegree_eq_of_degree_eq_some (degree_eq hl h)

theorem leadingCoeff_eq {l : List ℤ} (hl : Good p l) (h : l ≠ []) :
    (toPoly p l).leadingCoeff = (l.getLast h : ZMod p) := by
  rw [leadingCoeff, natDegree_eq hl h, coeff_last l h]

theorem toPoly_eq_zero_iff {l : List ℤ} (hl : Good p l) : toPoly p l = 0 ↔ l = [] := by
  constructor
  · intro h0
    by_contra h
    have := leadingCoeff_eq hl h
    rw [h0, leadingCoeff_zero] at this
    exact last_ne hl h this.symm
  · rintro rfl; rfl

/-- Two stored polynomials with the same value are the same list. -/
theorem good_ext {a b : List ℤ} (ha : Good p a) (hb : Good p b) (h : toPoly p a = toPoly p b) :
    a = b := by
  have hlen : a.length = b.length := by
    apply le_antisymm
    · exact (degree_lt_iff ha _).1 (by rw [h]; exact degree_toPolyR_lt b)
    · exact (degree_lt_iff hb _).1 (by rw [← h]; exact degree_toPolyR_lt a)
  apply List.ext_getElem hlen
  intro i h1 h2
  have := congrArg (fun P => P.coeff i) h
  simp only [coeff_toPolyR, List.getD_eq_getElem (l := a) (d := 0) h1,
    List.getD_eq_getElem (l := b) (d := 0) h2] at this
  exact cast_inj (ha.1 _ (List.getElem_mem h1)) (hb.1 _ (List.getElem_mem h2)) this

theorem red_coeffs (P : (ZMod p)[X]) :
    Red p ((List.range (P.natDegree + 1)).map fun i => ((P.coeff i).val : ℤ)) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

/-- `rep ℓ P` is a stored polynomial. -/
theorem good_rep (P : (ZMod p)[X]) : Good p (rep p P) := ⟨red_normV (red_coeffs P), norm_normV _⟩

/-- `rep ℓ P` reads back as `P`. -/
theorem toPoly_rep (P : (ZMod p)[X]) : toPoly p (rep p P) = P := by
  show toPolyR (ZMod p) _ = P
  rw [rep, toPolyR_normV]
  ext i
  rw [coeff_toPolyR, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < P.natDegree + 1
  · rw [List.getElem?_range h]; simp
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp only [Option.map_none, Option.getD_none, Int.cast_zero]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Every stored polynomial is `rep` of its value. -/
theorem eq_rep {l : List ℤ} (hl : Good p l) : l = rep p (toPoly p l) :=
  good_ext hl (good_rep _) (toPoly_rep _).symm

theorem rep_inj {P Q : (ZMod p)[X]} (h : rep p P = rep p Q) : P = Q := by
  rw [← toPoly_rep P, h, toPoly_rep]

theorem rep_zero : rep p 0 = [] := (eq_rep good_nil).symm

theorem rep_eq_nil {P : (ZMod p)[X]} : rep p P = [] ↔ P = 0 :=
  ⟨fun h => rep_inj (h.trans rep_zero.symm), fun h => h ▸ rep_zero⟩

theorem good_pair {u : ℤ} (hu : 0 ≤ u ∧ u < p) : Good p [u, 1] := by
  refine ⟨?_, fun _ => by simp⟩
  have := one_lt_p (p := p)
  simp only [Red, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hu, by omega, this⟩

theorem toPoly_pair (u : ℤ) : toPoly p [u, 1] = X + C (u : ZMod p) := by
  simp [toPolyR]; ring

/-- `X + u` (`0 ≤ u < ℓ`) is stored as `[u, 1]`. -/
theorem rep_X_add_C {u : ℤ} (hu : 0 ≤ u ∧ u < p) : rep p (X + C (u : ZMod p)) = [u, 1] := by
  rw [eq_rep (good_pair hu), toPoly_pair]

/-- `1` is stored as `[1]`. -/
theorem rep_one : rep p 1 = [1] := by
  have := one_lt_p (p := p)
  have hg : Good p [1] := ⟨by simp [Red]; omega, fun _ => by simp⟩
  rw [eq_rep hg]
  simp [toPolyR]

theorem length_rep_le {l : List ℤ} (hl : Red p l) : (rep p (toPoly p l)).length ≤ l.length := by
  have h := eq_rep (p := p) ⟨red_normV hl, norm_normV l⟩
  rw [toPolyR_normV] at h
  rw [← h]
  exact length_normV_le l

/-- Division with remainder in `K[X]` is unique. -/
theorem div_mod_unique {K : Type} [Field K] {A B Q R : K[X]} (hB : B ≠ 0)
    (h : A = Q * B + R) (hR : R.degree < B.degree) : A / B = Q ∧ A % B = R := by
  have hmod : A % B = R := by
    rw [h, Polynomial.add_mod, (EuclideanDomain.mod_eq_zero).2 (dvd_mul_left B Q), zero_add,
      (Polynomial.mod_eq_self_iff hB).2 hR]
  refine ⟨?_, hmod⟩
  have h1 := EuclideanDomain.div_add_mod A B
  rw [hmod] at h1
  have h2 : B * (A / B) = B * Q := by
    have := h1.trans h
    rw [mul_comm Q B] at this
    exact add_right_cancel this
  exact mul_left_cancel₀ hB h2

end ZMod

/-- `c` returns, at a fixed cost, a list with entries in `{0, …, ℓ−1}` reading back as `P`
(trailing zeros allowed). -/
def Computes (p : ℕ) (c : Comp (List ℤ)) (P : (ZMod p)[X]) : Prop :=
  ∃ v, c.DetVal v ∧ Red p v ∧ toPoly p v = P

end FlPoly

/-! ### Values of the routines

Each routine reads no coins and returns, at a fixed cost, the stored form of the Mathlib
operation on its inputs (`DetVal`); so it halts (`Comp.DetVal.halts`) and is measurable
(`Comp.DetVal.meas`). -/

namespace Primitives

open FlPoly

variable (prim : Primitives)

theorem detVal_flMapC {f : ℤ → Comp ℤ} {g : ℤ → ℤ} (hf : ∀ a, (f a).DetVal (g a)) :
    ∀ l, (prim.flMapC f l).DetVal (l.map g)
  | [] => by rw [flMapC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | a :: l => by
    rw [flMapC]
    exact prim.detVal_loopStep _ ((hf a).bind ((detVal_flMapC hf l).bind (Comp.detVal_pure _)))

theorem detVal_flZipC {f : ℤ → ℤ → Comp ℤ} {g : ℤ → ℤ → ℤ}
    (hf : ∀ x y, (f x y).DetVal (g x y)) : ∀ a b, (prim.flZipC f a b).DetVal (zipV g a b)
  | [], b => by rw [flZipC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | a :: l, [] => by rw [flZipC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | x :: a, y :: b => by
    rw [flZipC]
    exact prim.detVal_loopStep _
      ((hf x y).bind ((detVal_flZipC hf a b).bind (Comp.detVal_pure _)))

theorem detVal_flDropC : ∀ l : List ℤ,
    (prim.flDropC l).DetVal (l.dropWhile fun a => decide (a = 0))
  | [] => by rw [flDropC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | a :: l => by
    rw [flDropC, List.dropWhile_cons]
    refine prim.detVal_loopStep _ ((prim.detVal_eqC a 0).bind ?_)
    by_cases ha : a = 0
    · subst ha
      simp only [decide_true, ite_true]
      exact detVal_flDropC l
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false]
      exact Comp.detVal_pure _

theorem detVal_flNormC (l : List ℤ) : (prim.flNormC l).DetVal (normV l) :=
  (prim.detVal_flDropC _).bind (Comp.detVal_pure _)

section ZMod

variable {p : ℕ} [Fact p.Prime]

theorem detVal_modPC (a : ℤ) : (prim.modPC p a).DetVal (a % p) :=
  (DetCost.detVal_run _).bind (Comp.detVal_pure _)

theorem detVal_addModC (x y : ℤ) : (prim.addModC p x y).DetVal ((x + y) % p) :=
  (DetCost.detVal_run _).bind (prim.detVal_modPC _)

theorem detVal_mulModC (x y : ℤ) : (prim.mulModC p x y).DetVal ((x * y) % p) :=
  (DetCost.detVal_run _).bind (prim.detVal_modPC _)

theorem detVal_negModC (y : ℤ) : (prim.negModC p y).DetVal ((-y) % p) :=
  (prim.detVal_negC _).bind (prim.detVal_modPC _)

/-- Stripping trailing zeros of a reduced list gives the stored form of its value. -/
theorem detVal_flNormC_rep {l : List ℤ} (hl : Red p l) :
    (prim.flNormC l).DetVal (rep p (toPoly p l)) := by
  have h := eq_rep (p := p) ⟨red_normV hl, norm_normV l⟩
  rw [toPolyR_normV] at h
  exact (prim.detVal_flNormC l).congr h

theorem Computes.norm {c : Comp (List ℤ)} {P : (ZMod p)[X]} (h : Computes p c P) :
    (c >>=ᶜ prim.flNormC).DetVal (rep p P) := by
  obtain ⟨v, hv, hr, rfl⟩ := h
  exact hv.bind (prim.detVal_flNormC_rep hr)

theorem computes_bind {α : Type} [Sized α] {c : Comp α} {v : α} {f : α → Comp (List ℤ)}
    {P : (ZMod p)[X]} (hc : c.DetVal v) (hf : Computes p (f v) P) :
    Computes p (c >>=ᶜ f) P := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  exact ⟨w, hc.bind hw, h1, h2⟩

theorem zipV_add : ∀ a b : List ℤ, Red p a → Red p b →
    Red p (zipV (fun x y => (x + y) % p) a b) ∧
      toPoly p (zipV (fun x y => (x + y) % p) a b) = toPoly p a + toPoly p b
  | [], b, _, hb => ⟨hb, by simp [zipV]⟩
  | a :: l, [], ha, _ => ⟨ha, by simp [zipV]⟩
  | x :: a, y :: b, ha, hb => by
    obtain ⟨h1, h2⟩ := zipV_add a b (red_cons.1 ha).2 (red_cons.1 hb).2
    refine ⟨red_cons.2 ⟨emod_red _, h1⟩, ?_⟩
    simp only [zipV, toPolyR_cons, h2, cast_emod, Int.cast_add, C_add]
    ring

theorem map_neg (b : List ℤ) :
    Red p (b.map fun y => (-y) % p) ∧ toPoly p (b.map fun y => (-y) % p) = -toPoly p b := by
  induction b with
  | nil => exact ⟨red_nil, by simp⟩
  | cons y b ih =>
    refine ⟨red_cons.2 ⟨emod_red _, ih.1⟩, ?_⟩
    simp only [List.map_cons, toPolyR_cons, ih.2, cast_emod, Int.cast_neg, C_neg]
    ring

theorem map_smul (c : ℤ) (b : List ℤ) :
    Red p (b.map fun y => (c * y) % p) ∧
      toPoly p (b.map fun y => (c * y) % p) = Polynomial.C (c : ZMod p) * toPoly p b := by
  induction b with
  | nil => exact ⟨red_nil, by simp⟩
  | cons y b ih =>
    refine ⟨red_cons.2 ⟨emod_red _, ih.1⟩, ?_⟩
    simp only [List.map_cons, toPolyR_cons, ih.2, cast_emod, Int.cast_mul, C_mul]
    ring

theorem map_mod (l : List ℤ) :
    Red p (l.map fun a => a % p) ∧ toPoly p (l.map fun a => a % p) = toPoly p l := by
  induction l with
  | nil => exact ⟨red_nil, rfl⟩
  | cons a l ih =>
    refine ⟨red_cons.2 ⟨emod_red _, ih.1⟩, ?_⟩
    simp only [List.map_cons, toPolyR_cons, ih.2, cast_emod]

theorem computes_flAddRawC {a b : List ℤ} (ha : Red p a) (hb : Red p b) :
    Computes p (prim.flAddRawC p a b) (toPoly p a + toPoly p b) :=
  ⟨_, prim.detVal_flZipC (prim.detVal_addModC) a b, zipV_add a b ha hb⟩

theorem computes_flSmulRawC (c : ℤ) (b : List ℤ) :
    Computes p (prim.flSmulRawC p c b) (Polynomial.C (c : ZMod p) * toPoly p b) :=
  ⟨_, prim.detVal_flMapC (prim.detVal_mulModC c) b, map_smul c b⟩

theorem computes_flSubRawC {a : List ℤ} (ha : Red p a) (b : List ℤ) :
    Computes p (prim.flSubRawC p a b) (toPoly p a - toPoly p b) := by
  have hn := map_neg (p := p) b
  refine computes_bind (prim.detVal_flMapC (prim.detVal_negModC) b) ?_
  obtain ⟨v, hv, h1, h2⟩ := prim.computes_flAddRawC ha hn.1
  exact ⟨v, hv, h1, by rw [h2, hn.2, sub_eq_add_neg]⟩

theorem computes_flMulRawC : ∀ a b : List ℤ,
    Computes p (prim.flMulRawC p a b) (toPoly p a * toPoly p b)
  | [], b => ⟨[], by rw [flMulRawC]; exact prim.detVal_loopStop (Comp.detVal_pure _), red_nil,
      by simp⟩
  | x :: a, b => by
    rw [flMulRawC]
    obtain ⟨v, hv, h1, h2⟩ := computes_flMulRawC a b
    have hs := map_smul (p := p) x b
    have h0 : Red p (0 :: v) := red_cons.2 ⟨⟨le_rfl, by have := one_lt_p (p := p); omega⟩, h1⟩
    obtain ⟨w, hw, h3, h4⟩ := prim.computes_flAddRawC hs.1 h0
    refine ⟨w, prim.detVal_loopStep _
      ((prim.detVal_flMapC (prim.detVal_mulModC x) b).bind (hv.bind hw)), h3, ?_⟩
    rw [h4, hs.2, toPolyR_cons, h2, toPolyR_cons]
    simp only [Int.cast_zero, Polynomial.C_0]
    ring

/-- **Reduction mod `ℓ`**: the stored form of `f mod ℓ`, for the coefficient list `l` of `f`. -/
theorem detVal_flRedC (l : List ℤ) :
    (prim.flRedC p l).DetVal (rep p ((toPolyR ℤ l).map (Int.castRingHom (ZMod p)))) := by
  rw [← toPolyR_map]
  exact Computes.norm prim ⟨_, prim.detVal_flMapC prim.detVal_modPC l, map_mod l⟩

/-- **Reduction mod `ℓ`** of `f̃ ∈ ℤ[X]` given by its coefficient list. -/
theorem detVal_flRedC_repZ (f : ℤ[X]) :
    (prim.flRedC p (repZ f)).DetVal (rep p (f.map (Int.castRingHom (ZMod p)))) := by
  have := prim.detVal_flRedC (p := p) (repZ f)
  rwa [toPolyR_repZ] at this

/-- **Sum** in `𝔽_ℓ[X]`. -/
theorem detVal_flAddC (A B : (ZMod p)[X]) :
    (prim.flAddC p (rep p A) (rep p B)).DetVal (rep p (A + B)) := by
  have := Computes.norm prim (prim.computes_flAddRawC (good_rep A).1 (good_rep B).1)
  rwa [toPoly_rep, toPoly_rep] at this

/-- **Difference** in `𝔽_ℓ[X]`. -/
theorem detVal_flSubC (A B : (ZMod p)[X]) :
    (prim.flSubC p (rep p A) (rep p B)).DetVal (rep p (A - B)) := by
  have := Computes.norm prim (prim.computes_flSubRawC (good_rep A).1 (rep p B))
  rwa [toPoly_rep, toPoly_rep] at this

/-- **Product** in `𝔽_ℓ[X]`. -/
theorem detVal_flMulC (A B : (ZMod p)[X]) :
    (prim.flMulC p (rep p A) (rep p B)).DetVal (rep p (A * B)) := by
  have := Computes.norm prim (prim.computes_flMulRawC (p := p) (rep p A) (rep p B))
  rwa [toPoly_rep, toPoly_rep] at this

theorem detVal_flMulC' {a b : List ℤ} (ha : Good p a) (hb : Good p b) :
    (prim.flMulC p a b).DetVal (rep p (toPoly p a * toPoly p b)) := by
  have := prim.detVal_flMulC (toPoly p a) (toPoly p b)
  rwa [← eq_rep ha, ← eq_rep hb] at this

/-- The inverse of `c` mod `ℓ`. -/
theorem detVal_flInvC (c : ℤ) :
    (prim.flInvC p c).DetVal ((prim.xgcd c p).val.2.1 % p) :=
  (DetCost.detVal_run (prim.xgcd c p).cost).bind (prim.detVal_modPC _)

/-- `xgcd(c, ℓ)` gives the inverse of `c` mod `ℓ` for `0 < c < ℓ`. -/
theorem xgcd_inv {c : ℤ} (h0 : 0 < c) (h1 : c < p) :
    (((prim.xgcd c p).val.2.1 % p : ℤ) : ZMod p) * (c : ZMod p) = 1 := by
  obtain ⟨hg, hb⟩ := (prim.xgcd c p).spec
  have hcop : Int.gcd c p = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 ?_)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have := congrArg (fun z : ℤ => (z : ZMod p)) hb
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero] at this
  rw [cast_emod, this, hg, hcop, Nat.cast_one]

/-- The step of long division keeps `a = q b + r` with `r` stored and shorter than `b`. -/
theorem detVal_flDivAuxC {b : List ℤ} (hb : Good p b) {inv : ℤ}
    (hinv : ∀ h : b ≠ [], (inv : ZMod p) * (b.getLast h : ZMod p) = 1) :
    ∀ a : List ℤ, Red p a → ∃ q r, (prim.flDivAuxC p b inv a).DetVal (q, r) ∧ Red p q ∧
      Good p r ∧ toPoly p a = toPoly p q * toPoly p b + toPoly p r ∧
      (b ≠ [] → r.length < b.length) ∧ (b = [] → toPoly p q = 0)
  | [], _ => ⟨[], [], by rw [flDivAuxC]; exact prim.detVal_loopStop (Comp.detVal_pure _),
      red_nil, good_nil, by simp, fun h => List.length_pos_iff.2 h, fun _ => rfl⟩
  | x :: a, ha => by
    obtain ⟨hx, ha'⟩ := red_cons.1 ha
    obtain ⟨q', r', hqr, hq', hr', heq, hlen, hnil⟩ := detVal_flDivAuxC hb hinv a ha'
    have hs : Red p (x :: r') := red_cons.2 ⟨hx, hr'.1⟩
    rw [flDivAuxC]
    by_cases he : (x :: r').length = b.length
    · have hbne : b ≠ [] := by intro h; simp [h] at he
      have hsm := map_smul (p := p) (((x :: r').getLastD 0 * inv) % p) b
      obtain ⟨t, ht, htR, htP⟩ := prim.computes_flSubRawC hs
        (b.map fun y => (((x :: r').getLastD 0 * inv) % p * y) % p)
      refine ⟨((x :: r').getLastD 0 * inv) % p :: q', rep p (toPoly p t), ?_,
        red_cons.2 ⟨emod_red _, hq'⟩, good_rep _, ?_, fun _ => ?_, fun h => absurd h hbne⟩
      · refine prim.detVal_loopStep _ (hqr.bind ?_)
        dsimp only
        refine (prim.detVal_eqC _ _).bind ?_
        rw [ite_eq_left (decide_eq_true (by exact_mod_cast he))]
        exact (prim.detVal_mulModC _ _).bind ((prim.detVal_flMapC (prim.detVal_mulModC _) b).bind
          (ht.bind ((prim.detVal_flNormC_rep htR).bind (Comp.detVal_pure _))))
      · rw [toPoly_rep, htP, hsm.2, toPolyR_cons, heq, toPolyR_cons, toPolyR_cons]
        ring
      · -- the top coefficient cancels
        have hlb := List.length_pos_iff.2 hbne
        have hdeg : (toPoly p t).degree < ((b.length - 1 : ℕ) : WithBot ℕ) := by
          rw [degree_lt_iff_coeff_zero]
          intro m hm
          rw [htP, hsm.2, coeff_sub, coeff_C_mul]
          rcases Nat.lt_or_ge m b.length with hmb | hmb
          · have hm' : m = b.length - 1 := by omega
            have e1 := coeff_last (R := ZMod p) (x :: r') (List.cons_ne_nil _ _)
            have e2 := coeff_last (R := ZMod p) b hbne
            rw [he, ← hm'] at e1
            rw [← hm'] at e2
            rw [e1, e2, cast_emod, Int.cast_mul, List.getLastD_eq_getLast?,
              List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.getD_some, mul_assoc,
              hinv hbne, mul_one, sub_self]
          · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_toPolyR_lt _)
                (by rw [he]; exact_mod_cast hmb)),
              coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_toPolyR_lt _)
                (by exact_mod_cast hmb)), mul_zero, sub_zero]
        have := (degree_lt_iff (good_rep (toPoly p t)) _).1 (by rwa [toPoly_rep])
        omega
    · have hs' := prim.detVal_flNormC_rep hs
      refine ⟨0 :: q', rep p (toPoly p (x :: r')), ?_,
        red_cons.2 ⟨⟨le_rfl, by have := one_lt_p (p := p); omega⟩, hq'⟩, good_rep _, ?_,
        fun h => ?_, fun h => ?_⟩
      · refine prim.detVal_loopStep _ (hqr.bind ?_)
        dsimp only
        refine (prim.detVal_eqC _ _).bind ?_
        rw [ite_eq_right (by rw [decide_eq_true_eq]; exact_mod_cast he)]
        exact hs'.bind (Comp.detVal_pure _)
      · rw [toPoly_rep, toPolyR_cons, heq, toPolyR_cons, toPolyR_cons]
        simp only [Int.cast_zero, Polynomial.C_0]
        ring
      · have h1 := length_rep_le hs
        have h2 := hlen h
        simp only [List.length_cons] at h1 he ⊢
        omega
      · rw [toPolyR_cons, hnil h]
        simp

/-- **Long division** in `𝔽_ℓ[X]`: the stored forms of `A / B` and `A % B`. -/
theorem detVal_flDivModC (A B : (ZMod p)[X]) :
    (prim.flDivModC p (rep p A) (rep p B)).DetVal (rep p (A / B), rep p (A % B)) := by
  have hb := good_rep B
  have hinv : ∀ h : rep p B ≠ [], ((((prim.xgcd ((rep p B).getLastD 0) p).val.2.1 % p : ℤ)) :
      ZMod p) * ((rep p B).getLast h : ZMod p) = 1 := by
    intro h
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some]
    have h1 := last_red hb h
    have h2 := hb.2 h
    exact prim.xgcd_inv (by omega) h1.2
  obtain ⟨q, r, hqr, hq, hr, heq, hlen, hnil⟩ :=
    prim.detVal_flDivAuxC hb hinv (rep p A) (good_rep A).1
  unfold flDivModC
  refine (prim.detVal_flInvC _).bind (hqr.bind ?_)
  dsimp only
  refine (prim.detVal_flNormC_rep hq).bind ((Comp.detVal_pure _).congr ?_)
  rw [toPoly_rep, toPoly_rep] at heq
  rw [eq_rep hr]
  by_cases hB : B = 0
  · subst hB
    have h0 := hnil rep_zero
    rw [h0, zero_mul, zero_add] at heq
    rw [h0, ← heq, EuclideanDomain.div_zero, EuclideanDomain.mod_zero]
  · have hbne : rep p B ≠ [] := fun h => hB (rep_eq_nil.1 h)
    have hlt := hlen hbne
    have hR : (toPoly p r).degree < B.degree := by
      rw [← toPoly_rep B, degree_eq hb hbne, degree_lt_iff hr]
      omega
    obtain ⟨h1, h2⟩ := div_mod_unique hB heq hR
    rw [h1, h2]

/-- **Remainder** in `𝔽_ℓ[X]`. -/
theorem detVal_flRemC (A B : (ZMod p)[X]) :
    (prim.flRemC p (rep p A) (rep p B)).DetVal (rep p (A % B)) :=
  (prim.detVal_flDivModC A B).bind (Comp.detVal_pure _)

/-- Euclid's loop returns `gcd(B, A)` (Mathlib's `EuclideanDomain.gcd`) when the bound exceeds
the length of `B`'s stored form (it is never reached). -/
theorem detVal_flGcdAuxC : ∀ (fuel : ℕ) (A B : (ZMod p)[X]), (rep p B).length < fuel →
    (prim.flGcdAuxC p fuel (rep p A) (rep p B)).DetVal (rep p (EuclideanDomain.gcd B A))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, A, B, h => by
    rw [flGcdAuxC]
    refine (prim.detVal_eqC _ _).bind ?_
    by_cases hB : B = 0
    · subst hB
      rw [rep_zero, ite_eq_left (by simp), EuclideanDomain.gcd_zero_left]
      exact Comp.detVal_pure _
    · have hbne : rep p B ≠ [] := fun h => hB (rep_eq_nil.1 h)
      have hlb := List.length_pos_iff.2 hbne
      rw [ite_eq_right (by simp; omega)]
      have hlt : (rep p (A % B)).length < fuel := by
        have hd : (A % B).degree < ((rep p B).length - 1 : ℕ) := by
          have hdB := degree_eq (good_rep B) hbne
          rw [toPoly_rep] at hdB
          exact hdB ▸ Polynomial.degree_mod_lt A hB
        rw [← toPoly_rep (A % B), degree_lt_iff (good_rep _)] at hd
        omega
      refine (prim.detVal_flRemC A B).bind ?_
      rw [EuclideanDomain.gcd_val B A]
      exact detVal_flGcdAuxC fuel B (A % B) hlt

/-- **gcd** in `𝔽_ℓ[X]`: the stored form of Mathlib's normalized (monic) `gcd A B`. -/
theorem detVal_flGcdC (A B : (ZMod p)[X]) :
    (prim.flGcdC p (rep p A) (rep p B)).DetVal (rep p (gcd A B)) := by
  unfold flGcdC
  refine (prim.detVal_flGcdAuxC _ A B (Nat.lt_succ_self _)).bind ?_
  refine (prim.detVal_flInvC _).bind ?_
  set G := EuclideanDomain.gcd B A with hG
  refine (Computes.norm prim (prim.computes_flSmulRawC _ (rep p G))).congr ?_
  rw [toPoly_rep]
  congr 1
  by_cases hG0 : G = 0
  · obtain ⟨hB0, hA0⟩ := EuclideanDomain.gcd_eq_zero_iff.1 hG0
    rw [hG0, hA0, hB0, mul_zero, gcd_zero_left, normalize_zero]
  · have hne : rep p G ≠ [] := fun h => hG0 (rep_eq_nil.1 h)
    have hl := leadingCoeff_eq (good_rep G) hne
    rw [toPoly_rep] at hl
    have hinv := prim.xgcd_inv (p := p) (c := (rep p G).getLastD 0)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some] at hinv ⊢
    have h1 := last_red (good_rep G) hne
    have h2 := (good_rep G).2 hne
    have hi := hinv (by omega) h1.2
    rw [← hl] at hi
    rw [eq_inv_of_mul_eq_one_left hi]
    have hn : gcd A B = normalize G := by
      apply gcd_eq_normalize
      · exact EuclideanDomain.dvd_gcd (gcd_dvd_right A B) (gcd_dvd_left A B)
      · exact dvd_gcd (EuclideanDomain.gcd_dvd_right B A) (EuclideanDomain.gcd_dvd_left B A)
    rw [hn, normalize_apply, coe_normUnit_of_ne_zero hG0, mul_comm]

/-- Square-and-multiply returns `Bⁿ mod G` when the bound exceeds `n` (it is never
reached). -/
theorem detVal_flPowAuxC (B G : (ZMod p)[X]) : ∀ (fuel n : ℕ), n < fuel →
    (prim.flPowAuxC p (rep p G) (rep p (B % G)) fuel n).DetVal (rep p (B ^ n % G))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
    rw [flPowAuxC]
    refine (prim.detVal_eqC _ _).bind ?_
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left (by simp), pow_zero, ← rep_one (p := p)]
      exact prim.detVal_flRemC 1 G
    · rw [ite_eq_right (by simpa using hn)]
      refine (DetCost.detVal_run _).bind ?_
      dsimp only
      have hq : ((n : ℤ) / 2).toNat = n / 2 := by omega
      rw [hq]
      refine (detVal_flPowAuxC B G fuel (n / 2) (by omega)).bind ?_
      refine (prim.detVal_flMulC _ _).bind ?_
      refine (prim.detVal_flRemC _ _).bind ?_
      refine (prim.detVal_eqC _ _).bind ?_
      have h2 : B ^ (n / 2) % G * (B ^ (n / 2) % G) % G = B ^ (2 * (n / 2)) % G := by
        rw [← Polynomial.mul_mod, ← pow_add, two_mul]
      rw [h2]
      by_cases hev : (n : ℤ) % 2 = 0
      · rw [ite_eq_left (by simpa using hev), show 2 * (n / 2) = n by omega]
        exact Comp.detVal_pure _
      · rw [ite_eq_right (by simpa using hev)]
        refine (prim.detVal_flMulC _ _).bind ?_
        have hB : B ^ (2 * (n / 2)) % G * (B % G) % G = B ^ n % G := by
          rw [← Polynomial.mul_mod, ← pow_succ, show 2 * (n / 2) + 1 = n by omega]
        rw [← hB]
        exact prim.detVal_flRemC _ _

/-- **`Bⁿ mod G`** in `𝔽_ℓ[X]` by square-and-multiply. -/
theorem detVal_flPowModC (B : (ZMod p)[X]) (n : ℕ) (G : (ZMod p)[X]) :
    (prim.flPowModC p (rep p B) n (rep p G)).DetVal (rep p (B ^ n % G)) :=
  (prim.detVal_flRemC B G).bind (prim.detVal_flPowAuxC B G (n + 1) n (Nat.lt_succ_self n))

theorem detVal_flScaleC : ∀ (k : ℤ) (l : List ℤ), (prim.flScaleC p k l).DetVal (scaleV p k l)
  | _, [] => by rw [flScaleC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | k, a :: l => by
    rw [flScaleC]
    exact prim.detVal_loopStep _ ((prim.detVal_mulModC k a).bind ((DetCost.detVal_run _).bind
      ((detVal_flScaleC (k + 1) l).bind (Comp.detVal_pure _))))

theorem scaleV_spec : ∀ (k : ℤ) (l : List ℤ), Red p (scaleV p k l) ∧
    toPoly p (scaleV p k l) =
      Polynomial.C (k : ZMod p) * toPoly p l + X * derivative (toPoly p l)
  | _, [] => ⟨red_nil, by simp [scaleV]⟩
  | k, a :: l => by
    obtain ⟨h1, h2⟩ := scaleV_spec (k + 1) l
    refine ⟨red_cons.2 ⟨emod_red _, h1⟩, ?_⟩
    simp only [scaleV, toPolyR_cons, h2, cast_emod, derivative_add, derivative_C,
      derivative_mul, derivative_X, Int.cast_mul, Int.cast_add, Int.cast_one, Polynomial.C_mul,
      Polynomial.C_add, Polynomial.C_1]
    ring

/-- **Formal derivative** in `𝔽_ℓ[X]`. -/
theorem detVal_flDerivC (A : (ZMod p)[X]) :
    (prim.flDerivC p (rep p A)).DetVal (rep p (derivative A)) := by
  unfold flDerivC
  refine (prim.detVal_flScaleC 0 _).bind ?_
  have hA := toPoly_rep A
  cases h : rep p A with
  | nil =>
    rw [h] at hA
    rw [← hA]
    exact prim.detVal_flNormC_rep (p := p) red_nil
  | cons a l =>
    rw [h] at hA
    obtain ⟨h1, h2⟩ := scaleV_spec (p := p) 1 l
    refine (prim.detVal_flNormC_rep h1).congr ?_
    rw [h2, ← hA, toPolyR_cons]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, Int.cast_one,
      Polynomial.C_1]
    ring_nf

theorem detVal_flEqListC : ∀ a b : List ℤ, a.length = b.length →
    (prim.flEqListC a b).DetVal (decide (a = b))
  | [], [], _ => by rw [flEqListC]; exact prim.detVal_loopStop (Comp.detVal_pure _)
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: a, y :: b, h => by
    rw [flEqListC]
    refine prim.detVal_loopStep _ ((prim.detVal_eqC x y).bind ?_)
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, ite_true]
      exact (detVal_flEqListC a b (by simpa using h)).congr (by simp)
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false]
      exact (Comp.detVal_pure _).congr (by simp [hxy])

/-- **Equality test** in `𝔽_ℓ[X]`. -/
theorem detVal_flEqC (A B : (ZMod p)[X]) :
    (prim.flEqC (rep p A) (rep p B)).DetVal (decide (A = B)) := by
  unfold flEqC
  refine (prim.detVal_eqC _ _).bind ?_
  by_cases hl : (rep p A).length = (rep p B).length
  · rw [ite_eq_left (decide_eq_true (by exact_mod_cast hl))]
    exact (prim.detVal_flEqListC _ _ hl).congr
      (decide_eq_decide.2 ⟨rep_inj, fun h => h ▸ rfl⟩)
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact_mod_cast hl)]
    refine (Comp.detVal_pure _).congr (Eq.symm (decide_eq_false ?_))
    rintro rfl
    exact hl rfl

/-- **`∏ (X − s_m)`** in `𝔽_ℓ[X]` (the check by multiplication). -/
theorem detVal_flProdLinC : ∀ s : List ℤ,
    (prim.flProdLinC p s).DetVal (rep p (s.map fun u => X - Polynomial.C (u : ZMod p)).prod)
  | [] => by
    rw [flProdLinC]
    exact prim.detVal_loopStop ((Comp.detVal_pure _).congr (by simp [rep_one]))
  | u :: s => by
    rw [flProdLinC]
    refine prim.detVal_loopStep _ ((prim.detVal_negModC u).bind
      ((detVal_flProdLinC s).bind ?_))
    have hg : Good p [(-u) % p, 1] := good_pair (emod_red _)
    have : [(-u) % (p : ℤ), 1] = rep p (X - Polynomial.C (u : ZMod p)) := by
      rw [eq_rep hg, toPoly_pair, cast_emod, Int.cast_neg, Polynomial.C_neg, sub_eq_add_neg]
    rw [this]
    exact (prim.detVal_flMulC _ _).congr (by simp)

end ZMod

end Primitives

end IntegerFactorization
