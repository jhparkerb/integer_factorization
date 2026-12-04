module

public import IntegerFactorization.Capped
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.TakeWhile
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Arithmetic in `𝔽_ℓ[X]` as computations (Lemma 5.1(3), PDF p. 42)

Proof of Lemma 5.1(3) (PDF p. 42): "verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃_ι′) = 1` in `𝔽_ℓ[X]`
(equivalently `ℓ ∤ Δ̃_ι`). Compute `g(X) := gcd(X^ℓ − X, f̃_ι(X)) ∈ 𝔽_ℓ[X]` (`r_ℓ := deg g ≤ d`)
and factor `g(X) = ∏_{m=1}^{r_ℓ} (X − s_m)` (`0 ≤ s₁ < ⋯ < s_{r_ℓ} < ℓ`) by Cantor–Zassenhaus
(taking `gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))` for `u ∼ Unif(𝔽_ℓ)`, which splits any factor of
degree `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`, verified zero-error by multiplication)."

Neither §2.1 nor pp. 41–42 states the cost of any `𝔽_ℓ[X]` step (the paper states only the
totals of Lemma 5.1(3), p. 41), so each routine here performs its coefficient arithmetic by the
§2.1 integer primitives at their §2.1 cost: `add`, `mul`, `divmod` (reduction mod `ℓ`), `xgcd`
(inverse of a leading coefficient). Nothing else is charged: no comparison, equality or length
test, negation, loop counter, exponent halving or index advance, and no normalisation (stripping
trailing zeros); the paper charges none of them. The routines:

* `flRedC`: reduction of an integer polynomial mod `ℓ` (`f̃_ι ↦ f̃_ι mod ℓ`);
* `flAddC`, `flSubC`, `flMulC`: sum, difference (`X^ℓ − X`, `(X + u)^{(ℓ−1)/2} − 1`), product;
* `flDivModC`, `flRemC`: long division (inverse of the divisor's leading coefficient by `xgcd`);
* `flGcdC`: Euclid's gcd, made monic (Mathlib's normalized `gcd`);
* `flPowModC`: `bⁿ mod g` by square-and-multiply (`X^ℓ mod g`, `(X + u)^{(ℓ−1)/2} mod g`);
* `flDerivC`: the formal derivative (`f̃_ι′`);
* `flProdLinC`, `flEqC`: `∏ (X − s_m)` and the equality test (the check by multiplication).

**Representation.** A polynomial over `𝔽_ℓ` is stored as the list of its coefficients, lowest degree
first, each an integer in `{0, …, ℓ−1}`, with no trailing zeros (`rep ℓ P`); its length (one more
than the degree, `0` for the zero polynomial) is stored with it. `toPoly ℓ l` reads a list back as
an element of `(ZMod ℓ)[X]`. The value of each routine other than `flAddC` is proved to be `rep` of
the Mathlib operation on the inputs (`DetVal`: the computation reads no coins and returns that value
at one fixed cost on every coin sequence, hence returns a value and is measurable).

Every loop is an overwrite loop (`Comp.iterate`, PDF p. 8 "by overwriting u"): each pass's state
replaces the last, so space is the maximum over passes, not the sum. Right-recursive builders
(`flMapC`, `flZipC`, `flMulRawC`, `flDivAuxC`, `flScaleC`, `flProdLinC`) keep an accumulator state;
those that built from the last entry inwards (`flMulRawC`, `flDivAuxC`, `flProdLinC`) run over the
reversed list. The loops of `flGcdAuxC` and `flPowAuxC` carry a natural-number bound `fuel` only to
list their passes; the bound used always exceeds the number of passes (`detVal_flGcdAuxC`,
`detVal_flPowAuxC`), so it is never reached.
-/

namespace IntegerFactorization

open Polynomial
open scoped _root_.IntegerFactorization.Comp

namespace Comp

/-- `c` reads no coins and returns `v` at one fixed cost on every coin sequence. -/
def DetVal {α : Type} (c : Comp α) (v : α) : Prop := ∃ k : Cost, ∀ ω, c ω = some (v, k)

/-- One pass that appends the result of `h x` to the state. -/
@[glue_allow HAppend.hAppend@List rMove]
noncomputable def pushPass {γ β : Type} [Sized β] (h : γ → Comp β) (x : γ) (acc : List β) :
    Comp (List β) :=
  h x >>=ᶜ fun y => Comp.pure (acc ++ [y])

theorem detVal_pure {α : Type} (a : α) : (Comp.pure a).DetVal a := ⟨⟨0, 0⟩, fun _ => rfl⟩

theorem DetVal.bind {α β : Type} [Sized α] {c : Comp α} {v : α} {f : α → Comp β} {w : β}
    (hc : c.DetVal v) (hf : (f v).DetVal w) : (c >>=ᶜ f).DetVal w := by
  obtain ⟨k₁, h₁⟩ := hc
  obtain ⟨k₂, h₂⟩ := hf
  exact ⟨⟨k₁.time + k₂.time, max k₁.space (Sized.bits v + k₂.space)⟩, fun ω => by
    simp only [Comp.bind, h₁, h₂, Option.bind_some, Option.map_some]⟩

section Iterate

variable {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}

/-- A loop whose first pass and remaining passes are `DetVal` is `DetVal`. -/
theorem detVal_iterate_cons {x : γ} {xs : List γ} {s s' t : σ} (h1 : (step x s).DetVal s')
    (h2 : (Comp.iterate step xs s').DetVal t) : (Comp.iterate step (x :: xs) s).DetVal t := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  exact ⟨⟨k1.time + k2.time, max (Sized.bits s + k1.space) k2.space⟩, fun ω => by
    simp [Comp.iterate_cons, Comp.seqWith_eq, Comp.seqRest, h1, h2, Comp.overCost]⟩

/-- A loop of deterministic passes that keep an invariant is deterministic and keeps it: `zs` are
the entries already processed (most recent first), `xs` those still to do, `ok` the entries the
passes are proved for. -/
theorem detVal_iterate_inv (ok : γ → Prop) (Inv : List γ → σ → Prop)
    (h : ∀ zs x s, ok x → Inv zs s → ∃ s', (step x s).DetVal s' ∧ Inv (x :: zs) s') :
    ∀ (xs zs : List γ) (s : σ), (∀ x ∈ xs, ok x) → Inv zs s →
      ∃ s', (Comp.iterate step xs s).DetVal s' ∧ Inv (xs.reverse ++ zs) s'
  | [], zs, s, _, hI => ⟨s, detVal_pure s, by simpa using hI⟩
  | x :: xs, zs, s, hok, hI => by
    obtain ⟨s', h1, hI'⟩ := h zs x s (hok x (by simp)) hI
    obtain ⟨s'', h2, hI''⟩ := detVal_iterate_inv ok Inv h xs (x :: zs) s'
      (fun y hy => hok y (by simp [hy])) hI'
    exact ⟨s'', detVal_iterate_cons h1 h2, by simpa using hI''⟩

end Iterate

/-- A loop appending `g x` for each `x` (each `h x` is `DetVal`). -/
theorem detVal_iterate_push {γ β : Type} [Sized β] {h : γ → Comp β} {g : γ → β}
    (hh : ∀ x, (h x).DetVal (g x)) :
    ∀ (xs : List γ) (acc : List β),
      (Comp.iterate (pushPass h) xs acc).DetVal (acc ++ xs.map g)
  | [], acc => by rw [Comp.iterate_nil]; simpa using detVal_pure acc
  | x :: xs, acc => by
    refine detVal_iterate_cons ((hh x).bind (detVal_pure _)) ?_
    simpa using detVal_iterate_push hh xs (acc ++ [g x])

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
noncomputable def negModC (y : ℤ) : Comp ℤ := prim.modPC p (-y)

/-- Apply `f` to every entry: an overwrite loop (`Comp.iterate`) whose state is the list of results
so far; one pass is the one call `f a`, then the (uncharged) append of its result. -/
noncomputable def flMapC (f : ℤ → Comp ℤ) (l : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (Comp.pushPass f) l []

/-- Combine entries pairwise by `f`, passing the longer list's tail through: an overwrite loop over
the paired entries (state: the results so far; one pass is the one call `f x y`), then the
(uncharged) append of the longer list's tail. -/
@[glue_allow HAppend.hAppend@List rMove,
  glue_allow List.drop rMove,
  glue_allow List.length rCount,
  glue_allow List.zip rMove]
noncomputable def flZipC (f : ℤ → ℤ → Comp ℤ) (a b : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (Comp.pushPass fun xy : ℤ × ℤ => f xy.1 xy.2) (a.zip b) [] >>=ᶜ fun r =>
    Comp.pure (r ++ a.drop b.length ++ b.drop a.length)

/-- Strip trailing zeros (normalisation; not charged: the paper charges no zero test). -/
@[glue_allow FlPoly.normV rNorm]
noncomputable def flNormC (l : List ℤ) : Comp (List ℤ) := Comp.pure (normV l)

/-- Entrywise sum mod `ℓ` (trailing zeros not stripped). -/
noncomputable def flAddRawC (a b : List ℤ) : Comp (List ℤ) := flZipC (prim.addModC p) a b

/-- Entrywise negation mod `ℓ`. -/
noncomputable def flNegRawC (b : List ℤ) : Comp (List ℤ) := flMapC (prim.negModC p) b

/-- `c · b` mod `ℓ`, entrywise. -/
noncomputable def flSmulRawC (c : ℤ) (b : List ℤ) : Comp (List ℤ) :=
  flMapC (prim.mulModC p c) b

/-- `a − b` mod `ℓ`, entrywise (trailing zeros not stripped). -/
noncomputable def flSubRawC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flNegRawC p b >>=ᶜ fun nb => prim.flAddRawC p a nb

/-- One pass of the schoolbook product `(x + X a) b = x b + X (a b)`: from the product `r` of the
entries after `x` (and `b`), `x b + X r`. -/
noncomputable def flMulRawPass (b : List ℤ) (x : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  prim.flSmulRawC p x b >>=ᶜ fun xb => prim.flAddRawC p xb (0 :: r)

/-- Schoolbook product `(x + X a) b = x b + X (a b)`: an overwrite loop over `a` from its last
entry to its first, the state the product of the entries seen so far with `b`. -/
@[glue_allow List.reverse rMove]
noncomputable def flMulRawC (a b : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.flMulRawPass p b) a.reverse []

/-- **Reduction mod `ℓ`** of an integer polynomial (`f̃_ι mod ℓ`). -/
noncomputable def flRedC (l : List ℤ) : Comp (List ℤ) :=
  flMapC (prim.modPC p) l >>=ᶜ flNormC

/-- **Sum** in `𝔽_ℓ[X]`. -/
noncomputable def flAddC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flAddRawC p a b >>=ᶜ flNormC

/-- **Difference** in `𝔽_ℓ[X]`. -/
noncomputable def flSubC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flSubRawC p a b >>=ᶜ flNormC

/-- **Product** in `𝔽_ℓ[X]`. -/
noncomputable def flMulC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flMulRawC p a b >>=ᶜ flNormC

/-- The inverse of `c` mod `ℓ` (`0 < c < ℓ`): `xgcd(c, ℓ)` gives `s` with `s c + t ℓ = 1`;
return `s mod ℓ`. -/
noncomputable def flInvC (c : ℤ) : Comp ℤ :=
  (prim.xgcd c p).run >>=ᶜ fun v => prim.modPC p v.2.1

/-- One pass of long division by `b` (whose top coefficient has inverse `inv`), on the dividend's
entry `x`: from `a = q′ b + r′` (the state `(q′, r′)`), set `s = x + X r′`; if `s` has the length
of `b`, `c = lead(s) · inv`, quotient `c + X q′` and remainder `s − c b`; otherwise quotient
`X q′` and remainder `s` (the length test is not charged). -/
@[glue_allow List.getLastD rMove, glue_allow List.length rCount]
noncomputable def flDivPass (b : List ℤ) (inv : ℤ) (x : ℤ) (qr : List ℤ × List ℤ) :
    Comp (List ℤ × List ℤ) :=
  if (x :: qr.2).length = b.length then
    prim.mulModC p ((x :: qr.2).getLastD 0) inv >>=ᶜ fun c =>
    prim.flSmulRawC p c b >>=ᶜ fun cb => prim.flSubRawC p (x :: qr.2) cb >>=ᶜ fun t =>
    flNormC t >>=ᶜ fun r => Comp.pure (c :: qr.1, r)
  else flNormC (x :: qr.2) >>=ᶜ fun r => Comp.pure (0 :: qr.1, r)

/-- Long division by `b` (whose top coefficient has inverse `inv`): an overwrite loop over the
dividend from its last entry to its first, the state the quotient and remainder of the entries
seen so far (`flDivPass`). -/
@[glue_allow List.reverse rMove]
noncomputable def flDivAuxC (b : List ℤ) (inv : ℤ) (a : List ℤ) : Comp (List ℤ × List ℤ) :=
  Comp.iterate (prim.flDivPass p b inv) a.reverse ([], [])

/-- **Long division** in `𝔽_ℓ[X]`: quotient and remainder. -/
@[glue_allow List.getLastD rMove]
noncomputable def flDivModC (a b : List ℤ) : Comp (List ℤ × List ℤ) :=
  prim.flInvC p (b.getLastD 0) >>=ᶜ fun inv => prim.flDivAuxC p b inv a >>=ᶜ fun qr =>
    flNormC qr.1 >>=ᶜ fun q => Comp.pure (q, qr.2)

/-- **Remainder** in `𝔽_ℓ[X]`. -/
noncomputable def flRemC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flDivModC p a b >>=ᶜ fun qr => Comp.pure qr.2

/-- One pass of Euclid's loop on the state `(a, b)`: while `b ≠ 0` (the test is not charged),
`(a, b) ← (b, a mod b)`; once `b = 0` the pass leaves the state alone (no cost). -/
@[glue_allow List.length rCount]
noncomputable def flGcdPass (_ : Unit) (ab : List ℤ × List ℤ) : Comp (List ℤ × List ℤ) :=
  if ab.2.length = 0 then Comp.pure ab else
    prim.flRemC p ab.1 ab.2 >>=ᶜ fun r => Comp.pure (ab.2, r)

/-- Euclid's loop: an overwrite loop of `fuel` passes (`flGcdPass`) on `(a, b)`, then the first
component. -/
noncomputable def flGcdAuxC (fuel : ℕ) (a b : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.flGcdPass p) (List.replicate fuel ()) (a, b) >>=ᶜ fun s => Comp.pure s.1

/-- **gcd** in `𝔽_ℓ[X]`: Euclid's loop, then division by the leading coefficient (monic). -/
@[glue_allow HAdd.hAdd@Nat rFuel, glue_allow List.getLastD rMove, glue_allow List.length rCount]
noncomputable def flGcdC (a b : List ℤ) : Comp (List ℤ) :=
  prim.flGcdAuxC p (b.length + 1) a b >>=ᶜ fun g => prim.flInvC p (g.getLastD 0) >>=ᶜ fun inv =>
    prim.flSmulRawC p inv g >>=ᶜ flNormC

/-- One pass of square-and-multiply, for the exponent prefix `m` (`n / 2ⁱ`): from
`h = baseᵐ⸍² mod g`, square it (`h² mod g`) and, for odd `m`, multiply by `base` (mod `g`). The
prefix is the loop counter: its zero test, halving and parity test are not charged (the paper
charges no loop counter or test); the pass for `m = 0` leaves the state alone (no cost). -/
@[glue_allow HMod.hMod@Nat rHalve]
noncomputable def flPowPass (g base : List ℤ) (m : ℕ) (h : List ℤ) : Comp (List ℤ) :=
  if m = 0 then Comp.pure h else
    prim.flMulC p h h >>=ᶜ fun h2 => prim.flRemC p h2 g >>=ᶜ fun h3 =>
    if m % 2 = 0 then Comp.pure h3 else
      prim.flMulC p h3 base >>=ᶜ fun h4 => prim.flRemC p h4 g

/-- The exponent prefixes `n / 2^(fuel-1), …, n / 2, n`, shortest first. -/
def powExps (n fuel : ℕ) : List ℕ := (List.range fuel).reverse.map fun i => n / 2 ^ i

/-- Square-and-multiply: `baseⁿ mod g` from `base` already reduced mod `g`: `1 mod g`, then an
overwrite loop over the prefixes of `n` from the shortest (`powExps`, `flPowPass`). The bound
`fuel` only lists the prefixes; it exceeds `n` whenever used (`detVal_flPowAuxC`). -/
@[glue_allow Primitives.powExps rHalve]
noncomputable def flPowAuxC (g base : List ℤ) (fuel n : ℕ) : Comp (List ℤ) :=
  prim.flRemC p [1] g >>=ᶜ fun h0 => Comp.iterate (prim.flPowPass p g base) (powExps n fuel) h0

/-- **`bⁿ mod g`** in `𝔽_ℓ[X]` by square-and-multiply. -/
@[glue_allow HAdd.hAdd@Nat rFuel]
noncomputable def flPowModC (b : List ℤ) (n : ℕ) (g : List ℤ) : Comp (List ℤ) :=
  prim.flRemC p b g >>=ᶜ fun b' => prim.flPowAuxC p g b' (n + 1) n

/-- One pass of `flScaleC` on the entry `a`: state `(results so far, index k)`; append `k a` mod
`ℓ` (one `mulModC`) and advance the index (uncharged). -/
@[glue_allow HAdd.hAdd@Int rIndex, glue_allow HAppend.hAppend@List rMove]
noncomputable def flScalePass (a : ℤ) (rk : List ℤ × ℤ) : Comp (List ℤ × ℤ) :=
  prim.mulModC p rk.2 a >>=ᶜ fun x => Comp.pure (rk.1 ++ [x], rk.2 + 1)

/-- `[k a₀, (k+1) a₁, …]` mod `ℓ` (each product by `mulModC`; the index `k` is the loop counter,
advanced uncharged): an overwrite loop (`flScalePass`), then the list of results. -/
noncomputable def flScaleC (k : ℤ) (l : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.flScalePass p) l ([], k) >>=ᶜ fun s => Comp.pure s.1

/-- **Formal derivative** in `𝔽_ℓ[X]`: `[0 a₀, 1 a₁, 2 a₂, …]` without its first entry. -/
@[glue_allow List.tail rMove]
noncomputable def flDerivC (l : List ℤ) : Comp (List ℤ) :=
  prim.flScaleC p 0 l >>=ᶜ fun s => flNormC s.tail

/-- **Equality test** in `𝔽_ℓ[X]` (of stored forms; not charged: the paper charges no equality
test). -/
@[glue_allow instDecidableEqList rPolyEq]
noncomputable def flEqC (a b : List ℤ) : Comp Bool := Comp.pure (decide (a = b))

/-- One pass of `flProdLinC`: `X − u = [(−u) mod ℓ, 1]` times the product `r` so far. -/
noncomputable def flProdLinPass (u : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  prim.negModC p u >>=ᶜ fun v => prim.flMulC p [v, 1] r

/-- **`∏ (X − s_m)`** in `𝔽_ℓ[X]` (the check by multiplication): `X − s = [(−s) mod ℓ, 1]`,
multiplied in turn: an overwrite loop over `s` from its last entry to its first, the state the
product so far (`flProdLinPass`), starting from `1`. -/
@[glue_allow List.reverse rMove]
noncomputable def flProdLinC (s : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.flProdLinPass p) s.reverse [1]

end Primitives

/-! ### Deterministic computations -/

namespace Comp

variable {α β : Type} {c : Comp α} {v : α}

theorem DetVal.out (h : c.DetVal v) (ω : ℕ → Bool) : c.out ω = some v := by
  obtain ⟨k, hk⟩ := h
  simp [Comp.out, hk]

theorem DetVal.returns (h : c.DetVal v) : c.Returns := Comp.returns_of_out h.out

theorem DetVal.meas (h : c.DetVal v) : c.Meas := by
  obtain ⟨k, hk⟩ := h
  have : c = fun _ => some (v, k) := funext hk
  rw [this]
  exact Comp.meas_of_const _

theorem DetVal.congr {w : α} (h : c.DetVal v) (e : v = w) : c.DetVal w := e ▸ h


end Comp

theorem DetCost.detVal_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.DetVal v := ⟨_, fun _ => rfl⟩

namespace Primitives

variable (prim : Primitives)

theorem detVal_subC (a b : ℤ) : (prim.subC a b).DetVal (a - b) :=
  (DetCost.detVal_run _).congr (sub_eq_add_neg a b).symm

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
operation on its inputs (`DetVal`); so it returns a value (`Comp.DetVal.returns`) and is measurable
(`Comp.DetVal.meas`). -/

namespace Primitives

open FlPoly

variable (prim : Primitives)

theorem detVal_flMapC {f : ℤ → Comp ℤ} {g : ℤ → ℤ} (hf : ∀ a, (f a).DetVal (g a)) (l : List ℤ) :
    (flMapC f l).DetVal (l.map g) := by
  unfold flMapC
  simpa using Comp.detVal_iterate_push hf l []

theorem zipV_eq_zip (g : ℤ → ℤ → ℤ) : ∀ a b : List ℤ,
    zipV g a b = (a.zip b).map (fun xy => g xy.1 xy.2) ++ a.drop b.length ++ b.drop a.length
  | [], b => by simp [zipV]
  | a :: l, [] => by simp [zipV]
  | x :: a, y :: b => by simp [zipV, zipV_eq_zip g a b]

theorem detVal_flZipC {f : ℤ → ℤ → Comp ℤ} {g : ℤ → ℤ → ℤ}
    (hf : ∀ x y, (f x y).DetVal (g x y)) (a b : List ℤ) : (flZipC f a b).DetVal (zipV g a b) := by
  unfold flZipC
  have := Comp.detVal_iterate_push (h := fun xy : ℤ × ℤ => f xy.1 xy.2)
    (g := fun xy => g xy.1 xy.2) (fun xy => hf xy.1 xy.2) (a.zip b) []
  rw [zipV_eq_zip]
  simp only [List.nil_append] at this
  exact (Comp.DetVal.bind this (Comp.detVal_pure _))

theorem detVal_flNormC (l : List ℤ) : (flNormC l).DetVal (normV l) := Comp.detVal_pure _

section ZMod

variable {p : ℕ} [Fact p.Prime]

theorem detVal_modPC (a : ℤ) : (prim.modPC p a).DetVal (a % p) :=
  (DetCost.detVal_run _).bind (Comp.detVal_pure _)

theorem detVal_addModC (x y : ℤ) : (prim.addModC p x y).DetVal ((x + y) % p) :=
  (DetCost.detVal_run _).bind (prim.detVal_modPC _)

theorem detVal_mulModC (x y : ℤ) : (prim.mulModC p x y).DetVal ((x * y) % p) :=
  (DetCost.detVal_run _).bind (prim.detVal_modPC _)

theorem detVal_negModC (y : ℤ) : (prim.negModC p y).DetVal ((-y) % p) :=
  prim.detVal_modPC _

/-- Stripping trailing zeros of a reduced list gives the stored form of its value. -/
theorem detVal_flNormC_rep {l : List ℤ} (hl : Red p l) :
    (flNormC l).DetVal (rep p (toPoly p l)) := by
  have h := eq_rep (p := p) ⟨red_normV hl, norm_normV l⟩
  rw [toPolyR_normV] at h
  exact (detVal_flNormC l).congr h

theorem Computes.norm {c : Comp (List ℤ)} {P : (ZMod p)[X]} (h : Computes p c P) :
    (c >>=ᶜ flNormC).DetVal (rep p P) := by
  obtain ⟨v, hv, hr, rfl⟩ := h
  exact hv.bind (detVal_flNormC_rep hr)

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
  ⟨_, detVal_flZipC (prim.detVal_addModC) a b, zipV_add a b ha hb⟩

theorem computes_flSmulRawC (c : ℤ) (b : List ℤ) :
    Computes p (prim.flSmulRawC p c b) (Polynomial.C (c : ZMod p) * toPoly p b) :=
  ⟨_, detVal_flMapC (prim.detVal_mulModC c) b, map_smul c b⟩

theorem computes_flSubRawC {a : List ℤ} (ha : Red p a) (b : List ℤ) :
    Computes p (prim.flSubRawC p a b) (toPoly p a - toPoly p b) := by
  have hn := map_neg (p := p) b
  refine computes_bind (detVal_flMapC (prim.detVal_negModC) b) ?_
  obtain ⟨v, hv, h1, h2⟩ := prim.computes_flAddRawC ha hn.1
  exact ⟨v, hv, h1, by rw [h2, hn.2, sub_eq_add_neg]⟩

theorem computes_flMulRawC (a b : List ℤ) :
    Computes p (prim.flMulRawC p a b) (toPoly p a * toPoly p b) := by
  obtain ⟨v, hv, h1, h2⟩ := Comp.detVal_iterate_inv
    (step := prim.flMulRawPass p b) (fun _ => True) (fun zs (r : List ℤ) => Red p r ∧
      toPoly p r = toPoly p zs * toPoly p b)
    (fun zs x r _ hr => by
      obtain ⟨h1, h2⟩ := hr
      have hs := map_smul (p := p) x b
      have h0 : Red p (0 :: r) :=
        red_cons.2 ⟨⟨le_rfl, by have := one_lt_p (p := p); omega⟩, h1⟩
      obtain ⟨w, hw, h3, h4⟩ := prim.computes_flAddRawC hs.1 h0
      refine ⟨w, (detVal_flMapC (prim.detVal_mulModC x) b).bind hw, h3, ?_⟩
      rw [h4, hs.2, toPolyR_cons, h2, toPolyR_cons]
      simp only [Int.cast_zero, Polynomial.C_0]
      ring) a.reverse [] [] (fun _ _ => trivial) ⟨red_nil, by simp⟩
  exact ⟨v, hv, h1, by simpa using h2⟩

/-- **Reduction mod `ℓ`**: the stored form of `f mod ℓ`, for the coefficient list `l` of `f`. -/
theorem detVal_flRedC (l : List ℤ) :
    (prim.flRedC p l).DetVal (rep p ((toPolyR ℤ l).map (Int.castRingHom (ZMod p)))) := by
  rw [← toPolyR_map]
  exact Computes.norm ⟨_, detVal_flMapC prim.detVal_modPC l, map_mod l⟩

/-- **Reduction mod `ℓ`** of `f̃ ∈ ℤ[X]` given by its coefficient list. -/
theorem detVal_flRedC_repZ (f : ℤ[X]) :
    (prim.flRedC p (repZ f)).DetVal (rep p (f.map (Int.castRingHom (ZMod p)))) := by
  have := prim.detVal_flRedC (p := p) (repZ f)
  rwa [toPolyR_repZ] at this

/-- **Difference** in `𝔽_ℓ[X]`. -/
theorem detVal_flSubC (A B : (ZMod p)[X]) :
    (prim.flSubC p (rep p A) (rep p B)).DetVal (rep p (A - B)) := by
  have := Computes.norm (prim.computes_flSubRawC (good_rep A).1 (rep p B))
  rwa [toPoly_rep, toPoly_rep] at this

/-- **Product** in `𝔽_ℓ[X]`. -/
theorem detVal_flMulC (A B : (ZMod p)[X]) :
    (prim.flMulC p (rep p A) (rep p B)).DetVal (rep p (A * B)) := by
  have := Computes.norm (prim.computes_flMulRawC (p := p) (rep p A) (rep p B))
  rwa [toPoly_rep, toPoly_rep] at this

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

/-- The passes of long division keep `a = q b + r` with `r` stored and shorter than `b`. -/
theorem detVal_flDivAuxC {b : List ℤ} (_hb : Good p b) {inv : ℤ}
    (hinv : ∀ h : b ≠ [], (inv : ZMod p) * (b.getLast h : ZMod p) = 1) (a : List ℤ)
    (ha : Red p a) : ∃ q r, (prim.flDivAuxC p b inv a).DetVal (q, r) ∧ Red p q ∧
      Good p r ∧ toPoly p a = toPoly p q * toPoly p b + toPoly p r ∧
      (b ≠ [] → r.length < b.length) ∧ (b = [] → toPoly p q = 0) := by
  obtain ⟨⟨q, r⟩, hqr, -, hq, hr, heq, hlen, hnil⟩ := Comp.detVal_iterate_inv
    (step := prim.flDivPass p b inv) (fun x => 0 ≤ x ∧ x < (p : ℤ))
    (fun zs (qr : List ℤ × List ℤ) => Red p zs ∧ Red p qr.1 ∧ Good p qr.2 ∧
      toPoly p zs = toPoly p qr.1 * toPoly p b + toPoly p qr.2 ∧
      (b ≠ [] → qr.2.length < b.length) ∧ (b = [] → toPoly p qr.1 = 0))
    (by
      rintro zs x ⟨q', r'⟩ hx ⟨hz, hq', hr', heq, hlen, hnil⟩
      dsimp only at hq' hr' heq hlen hnil
      have hs : Red p (x :: r') := red_cons.2 ⟨hx, hr'.1⟩
      by_cases he : (x :: r').length = b.length
      · have hbne : b ≠ [] := by intro h; simp [h] at he
        have hsm := map_smul (p := p) (((x :: r').getLastD 0 * inv) % p) b
        obtain ⟨t, ht, htR, htP⟩ := prim.computes_flSubRawC hs
          (b.map fun y => (((x :: r').getLastD 0 * inv) % p * y) % p)
        refine ⟨(((x :: r').getLastD 0 * inv) % p :: q', rep p (toPoly p t)), ?_,
          red_cons.2 ⟨hx, hz⟩, red_cons.2 ⟨emod_red _, hq'⟩, good_rep _, ?_, fun _ => ?_,
          fun h => absurd h hbne⟩
        · unfold flDivPass
          dsimp only
          rw [ite_eq_left he]
          exact (prim.detVal_mulModC _ _).bind ((detVal_flMapC (prim.detVal_mulModC _) b).bind
            (ht.bind ((detVal_flNormC_rep htR).bind (Comp.detVal_pure _))))
        · dsimp only
          rw [toPoly_rep, htP, hsm.2, toPolyR_cons, heq, toPolyR_cons, toPolyR_cons]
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
          dsimp only
          omega
      · have hs' := detVal_flNormC_rep hs
        refine ⟨(0 :: q', rep p (toPoly p (x :: r'))), ?_, red_cons.2 ⟨hx, hz⟩,
          red_cons.2 ⟨⟨le_rfl, by have := one_lt_p (p := p); omega⟩, hq'⟩, good_rep _, ?_,
          fun h => ?_, fun h => ?_⟩
        · unfold flDivPass
          dsimp only
          rw [ite_eq_right he]
          exact hs'.bind (Comp.detVal_pure _)
        · dsimp only
          rw [toPoly_rep, toPolyR_cons, heq, toPolyR_cons, toPolyR_cons]
          simp only [Int.cast_zero, Polynomial.C_0]
          ring
        · have h1 := length_rep_le hs
          have h2 := hlen h
          simp only [List.length_cons] at h1 he ⊢
          omega
        · dsimp only
          rw [toPolyR_cons, hnil h]
          simp)
    a.reverse [] ([], []) (fun x hx => ha x (List.mem_reverse.1 hx))
    ⟨red_nil, red_nil, good_nil, by simp, fun h => List.length_pos_iff.2 h, fun _ => rfl⟩
  exact ⟨q, r, hqr, hq, hr, by simpa using heq, hlen, hnil⟩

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
  refine (detVal_flNormC_rep hq).bind ((Comp.detVal_pure _).congr ?_)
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

/-- Once `b = 0` the passes of Euclid's loop leave the state alone. -/
theorem detVal_flGcdPass_halted (a : List ℤ) :
    ∀ fuel : ℕ, (Comp.iterate (prim.flGcdPass p) (List.replicate fuel ()) (a, [])).DetVal (a, [])
  | 0 => by rw [List.replicate_zero, Comp.iterate_nil]; exact Comp.detVal_pure _
  | fuel + 1 => by
    rw [List.replicate_succ]
    refine Comp.detVal_iterate_cons ?_ (detVal_flGcdPass_halted a fuel)
    unfold flGcdPass
    rw [ite_eq_left (by simp)]
    exact Comp.detVal_pure _

/-- Euclid's loop ends in the state `(gcd(B, A), 0)` when the bound exceeds the length of `B`'s
stored form (it is never reached). -/
theorem detVal_flGcdPass_loop : ∀ (fuel : ℕ) (A B : (ZMod p)[X]), (rep p B).length < fuel →
    (Comp.iterate (prim.flGcdPass p) (List.replicate fuel ()) (rep p A, rep p B)).DetVal
      (rep p (EuclideanDomain.gcd B A), [])
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, A, B, h => by
    rw [List.replicate_succ]
    by_cases hB : B = 0
    · subst hB
      rw [rep_zero, EuclideanDomain.gcd_zero_left]
      refine Comp.detVal_iterate_cons ?_ (prim.detVal_flGcdPass_halted (rep p A) fuel)
      unfold flGcdPass
      rw [ite_eq_left (by simp)]
      exact Comp.detVal_pure _
    · have hbne : rep p B ≠ [] := fun h => hB (rep_eq_nil.1 h)
      have hlb := List.length_pos_iff.2 hbne
      have hlt : (rep p (A % B)).length < fuel := by
        have hd : (A % B).degree < ((rep p B).length - 1 : ℕ) := by
          have hdB := degree_eq (good_rep B) hbne
          rw [toPoly_rep] at hdB
          exact hdB ▸ Polynomial.degree_mod_lt A hB
        rw [← toPoly_rep (A % B), degree_lt_iff (good_rep _)] at hd
        omega
      refine Comp.detVal_iterate_cons ?_ (by
        rw [EuclideanDomain.gcd_val B A]
        exact detVal_flGcdPass_loop fuel B (A % B) hlt)
      unfold flGcdPass
      have hne : ¬ (rep p B).length = 0 := by omega
      rw [ite_eq_right hne]
      exact (prim.detVal_flRemC A B).bind (Comp.detVal_pure _)

/-- Euclid's loop returns `gcd(B, A)` (Mathlib's `EuclideanDomain.gcd`) when the bound exceeds
the length of `B`'s stored form (it is never reached). -/
theorem detVal_flGcdAuxC (fuel : ℕ) (A B : (ZMod p)[X]) (h : (rep p B).length < fuel) :
    (prim.flGcdAuxC p fuel (rep p A) (rep p B)).DetVal (rep p (EuclideanDomain.gcd B A)) :=
  (prim.detVal_flGcdPass_loop fuel A B h).bind (Comp.detVal_pure _)

/-- **gcd** in `𝔽_ℓ[X]`: the stored form of Mathlib's normalized (monic) `gcd A B`. -/
theorem detVal_flGcdC (A B : (ZMod p)[X]) :
    (prim.flGcdC p (rep p A) (rep p B)).DetVal (rep p (gcd A B)) := by
  unfold flGcdC
  refine (prim.detVal_flGcdAuxC _ A B (Nat.lt_succ_self _)).bind ?_
  refine (prim.detVal_flInvC _).bind ?_
  set G := EuclideanDomain.gcd B A with hG
  refine (Computes.norm (prim.computes_flSmulRawC _ (rep p G))).congr ?_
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

/-- One pass of square-and-multiply turns `B^(m/2) mod G` into `B^m mod G`. -/
theorem detVal_flPowPass (B G : (ZMod p)[X]) (m : ℕ) :
    (prim.flPowPass p (rep p G) (rep p (B % G)) m (rep p (B ^ (m / 2) % G))).DetVal
      (rep p (B ^ m % G)) := by
  unfold flPowPass
  by_cases hn : m = 0
  · subst hn
    rw [ite_eq_left rfl]
    exact (Comp.detVal_pure _).congr (by simp)
  · rw [ite_eq_right hn]
    refine (prim.detVal_flMulC _ _).bind ?_
    refine (prim.detVal_flRemC _ _).bind ?_
    have h2 : B ^ (m / 2) % G * (B ^ (m / 2) % G) % G = B ^ (2 * (m / 2)) % G := by
      rw [← Polynomial.mul_mod, ← pow_add, two_mul]
    rw [h2]
    by_cases hev : m % 2 = 0
    · rw [ite_eq_left hev, show 2 * (m / 2) = m by omega]
      exact Comp.detVal_pure _
    · rw [ite_eq_right hev]
      refine (prim.detVal_flMulC _ _).bind ?_
      have hB : B ^ (2 * (m / 2)) % G * (B % G) % G = B ^ m % G := by
        rw [← Polynomial.mul_mod, ← pow_succ, show 2 * (m / 2) + 1 = m by omega]
      rw [← hB]
      exact prim.detVal_flRemC _ _

theorem powExps_succ (n k : ℕ) : powExps n (k + 1) = n / 2 ^ k :: powExps n k := by
  simp [powExps, List.range_succ]

/-- The passes over the exponent prefixes, from `B^(n / 2^k) mod G`, end at `Bⁿ mod G`. -/
theorem detVal_flPowAuxC_loop (B G : (ZMod p)[X]) :
    ∀ (k n : ℕ) (h : List ℤ), h = rep p (B ^ (n / 2 ^ k) % G) →
      (Comp.iterate (prim.flPowPass p (rep p G) (rep p (B % G))) (powExps n k) h).DetVal
        (rep p (B ^ n % G))
  | 0, n, h, hh => by
    simp only [powExps, List.range_zero, List.reverse_nil, List.map_nil, pow_zero, Nat.div_one] at *
    rw [Comp.iterate_nil, hh]
    exact Comp.detVal_pure _
  | k + 1, n, h, hh => by
    rw [powExps_succ]
    refine Comp.detVal_iterate_cons (s' := rep p (B ^ (n / 2 ^ k) % G)) ?_
      (detVal_flPowAuxC_loop B G k n _ rfl)
    have : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hh, ← this]
    exact prim.detVal_flPowPass B G _

/-- Square-and-multiply returns `Bⁿ mod G` when the bound exceeds `n` (it is never
reached). -/
theorem detVal_flPowAuxC (B G : (ZMod p)[X]) (fuel n : ℕ) (h : n < fuel) :
    (prim.flPowAuxC p (rep p G) (rep p (B % G)) fuel n).DetVal (rep p (B ^ n % G)) := by
  unfold flPowAuxC
  have h0 : n / 2 ^ fuel = 0 := Nat.div_eq_of_lt (h.trans Nat.lt_two_pow_self)
  have hr := prim.detVal_flRemC (p := p) 1 G
  rw [rep_one] at hr
  refine hr.bind ?_
  refine prim.detVal_flPowAuxC_loop B G fuel n _ ?_
  rw [h0, pow_zero]

/-- **`Bⁿ mod G`** in `𝔽_ℓ[X]` by square-and-multiply. -/
theorem detVal_flPowModC (B : (ZMod p)[X]) (n : ℕ) (G : (ZMod p)[X]) :
    (prim.flPowModC p (rep p B) n (rep p G)).DetVal (rep p (B ^ n % G)) :=
  (prim.detVal_flRemC B G).bind (prim.detVal_flPowAuxC B G (n + 1) n (Nat.lt_succ_self n))

theorem detVal_flScalePass_loop : ∀ (l r : List ℤ) (k : ℤ),
    (Comp.iterate (prim.flScalePass p) l (r, k)).DetVal (r ++ scaleV p k l, k + l.length)
  | [], r, k => by
    rw [Comp.iterate_nil]
    exact (Comp.detVal_pure _).congr (by simp [scaleV])
  | a :: l, r, k => by
    refine Comp.detVal_iterate_cons (s' := (r ++ [(k * a) % p], k + 1)) ?_ ?_
    · exact (prim.detVal_mulModC k a).bind (Comp.detVal_pure _)
    · refine (detVal_flScalePass_loop l _ (k + 1)).congr ?_
      simp only [scaleV, List.length_cons, List.append_assoc, List.singleton_append]
      push_cast
      rw [add_assoc, add_comm 1]

theorem detVal_flScaleC (k : ℤ) (l : List ℤ) : (prim.flScaleC p k l).DetVal (scaleV p k l) := by
  unfold flScaleC
  have := (prim.detVal_flScalePass_loop (p := p) l [] k).bind (f := fun s => Comp.pure s.1)
    (Comp.detVal_pure _)
  simpa using this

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
    exact detVal_flNormC_rep (p := p) red_nil
  | cons a l =>
    rw [h] at hA
    obtain ⟨h1, h2⟩ := scaleV_spec (p := p) 1 l
    refine (detVal_flNormC_rep h1).congr ?_
    rw [h2, ← hA, toPolyR_cons]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, Int.cast_one,
      Polynomial.C_1]
    ring_nf

/-- **Equality test** in `𝔽_ℓ[X]`. -/
theorem detVal_flEqC (A B : (ZMod p)[X]) :
    (flEqC (rep p A) (rep p B)).DetVal (decide (A = B)) := by
  exact (Comp.detVal_pure _).congr (decide_eq_decide.2 ⟨rep_inj, fun h => h ▸ rfl⟩)

/-- **`∏ (X − s_m)`** in `𝔽_ℓ[X]` (the check by multiplication). -/
theorem detVal_flProdLinC (s : List ℤ) :
    (prim.flProdLinC p s).DetVal (rep p (s.map fun u => X - Polynomial.C (u : ZMod p)).prod) := by
  obtain ⟨r, hr, hI⟩ := Comp.detVal_iterate_inv (step := prim.flProdLinPass p) (fun _ => True)
    (fun zs (r : List ℤ) => r = rep p (zs.map fun u => X - Polynomial.C (u : ZMod p)).prod)
    (fun zs u r _ hr => by
      refine ⟨rep p ((X - Polynomial.C (u : ZMod p)) *
        (zs.map fun u => X - Polynomial.C (u : ZMod p)).prod), ?_, by simp⟩
      refine (prim.detVal_negModC u).bind ?_
      have hg : Good p [(-u) % p, 1] := good_pair (emod_red _)
      have : [(-u) % (p : ℤ), 1] = rep p (X - Polynomial.C (u : ZMod p)) := by
        rw [eq_rep hg, toPoly_pair, cast_emod, Int.cast_neg, Polynomial.C_neg, sub_eq_add_neg]
      rw [this, hr]
      exact prim.detVal_flMulC _ _) s.reverse [] [1] (fun _ _ => trivial)
    (by simp [rep_one])
  unfold flProdLinC
  simpa [hI] using hr

end ZMod

end Primitives

end IntegerFactorization
