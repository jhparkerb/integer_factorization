module

public import IntegerFactorization.Sec6.FlPolyCost
public import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Arithmetic mod `(3ⁿ, f̃)` as computations (Lemma 5.2, PDF p. 43)

The Newton loop of the proof of Lemma 5.2 (PDF p. 43) works "mod `(3^{2^k}, f̃_ι)`":
"`γ_{k+1} := γ_k(2 − 2β_kγ_k) mod (3^{2^k}, f̃_ι)`,
`β_{k+1} := (β_k + (Γ_K − β_k²)γ_{k+1}) mod (3^{2^{k+1}}, f̃_ι)`". The paper states no cost for
these steps (it states only the lemma's total, p. 43, and the cost of computing `Γ̃`, p. 44), so
they are compositions of the §2.1 integer primitives (PDF p. 7: "Addition, multiplication,
division with remainder … on `n`-bit integers run deterministically in `O(n²)` bit operations and
`O(n)` space") at their §2.1 cost (docs/costs.md §C). Nothing else is charged (no length
or zero test, no loop counter, no data movement).

**Representation.** A residue mod `(3ⁿ, f)` is a list of integers (lowest degree first) with
entries in `[0, 3ⁿ)`; `f = Xᵈ + ∑_{j<d} f_j Xʲ` monic is given by the list `fl` of its `d` lower
coefficients, reduced mod `3ⁿ`. Every entry is reduced mod `3ⁿ` (one §2.1 division) right after
it is formed, so every integer handled has `O(n)` bits. The routines take the modulus `P = 3ⁿ`
itself, as a value the run has computed (Lemma 5.2's table of the powers `3^{2^k}`, `kC`), and
compute no power of `3`; their lemmas are stated at `P = 3 ^ n`.

* `mod3C`: `a mod P`; `mulMod3C`, `addMod3C`, `subMulMod3C`: `xy`, `x + y`, `s − tc` mod `3ⁿ`;
* `zRedC`: coefficientwise reduction mod `3ⁿ`;
* `zLinC`: `a − t b` mod `3ⁿ`, coefficientwise (`a` padded with zeros to the length of `b`);
* `zMulC`: schoolbook product mod `3ⁿ` (an overwrite loop over `a`, last entry first);
* `zRemC`: remainder by the monic `f` mod `3ⁿ` (an overwrite loop over `a`, last entry first;
  once the remainder so far has `d` entries, the new top coefficient `t` is cleared by
  subtracting `t f`, which needs no inverse since `f` is monic).

Each routine is proved here to return a pure value (`Comp.DetB`: on every coin sequence, that
value, time `≤ t` and space `≤ s`) whose image in `(ℤ/3ⁿ)[X]` is the ring operation
(`toPolyR (ZMod (3 ^ n))`). The bounds take one bit bound `E` for every integer handled: one
elementary step costs time `≤ U = 3 C E²` and space `≤ W = (C + 8) E`.
-/

namespace IntegerFactorization

open Polynomial
open scoped _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-- **The overwrite loop, deterministic passes, entries restricted** (`DetB.iterate` with the passes
`x ∈ xs` only): if every pass `k < K` on an entry `x ∈ xs` from a state satisfying `I k` returns
`g x s` (satisfying `I (k+1)`) in time `≤ t` and space `sp` with `bits s + sp ≤ S`, the loop
returns the fold, in time `≤ |xs| t` and space `≤ S`. -/
theorem DetB.iterate_mem {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (I : ℕ → σ → Prop) (K t S : ℕ) (ok : γ → Prop)
    (h : ∀ k x s, ok x → k < K → I k s → I (k + 1) (g x s) ∧
      ∃ sp, DetB (step x s) (g x s) t sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), (∀ x ∈ xs, ok x) → k + xs.length ≤ K → I k s →
      DetB (Comp.iterate step xs s) (xs.foldl (fun s x => g x s) s) (xs.length * t) S
  | [], k, s, _, _, _ => (detB_pure s).mono (by simp) (Nat.zero_le _)
  | x :: xs, k, s, hok, hk, hs => by
    simp only [List.length_cons] at hk
    obtain ⟨hI, sp, hd, hS⟩ := h k x s (hok x (by simp)) (by omega) hs
    have ih := DetB.iterate_mem g I K t S ok h xs (k + 1) (g x s)
      (fun y hy => hok y (by simp [hy])) (by omega) hI
    refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
    · rw [out_iterate_cons, hd.out, Option.bind_some, ih.out, List.foldl_cons]
    · rw [time_iterate_cons]
      obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some, List.length_cons]
      have := ih.time (odds ω)
      calc q.time + (Comp.iterate step xs (g x s)).time (odds ω)
          ≤ (t : ℕ∞) + ((xs.length * t : ℕ) : ℕ∞) := add_le_add hqt this
        _ = (((xs.length + 1) * t : ℕ) : ℕ∞) := by push_cast; ring
    · rw [space_iterate_cons]
      obtain ⟨q, hq, -, hqs⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      refine max_le ?_ (ih.space (odds ω))
      calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) :=
            add_le_add le_rfl hqs
        _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (S : ℕ∞) := by exact_mod_cast hS

end Comp

namespace ZPoly

open FlPoly

/-- An integer of at most `E` bits (`|a| < 2^E`). -/
def Fits (E : ℕ) (a : ℤ) : Prop := a.natAbs < 2 ^ E

/-- A list of entries in `[0, 3ⁿ)`. -/
def Red3 (n : ℕ) (l : List ℤ) : Prop := ∀ a ∈ l, 0 ≤ a ∧ a < 3 ^ n

theorem bits_le_of_fits {E : ℕ} {a : ℤ} (h : Fits E a) : Sized.bits a ≤ E + 1 :=
  LapCost.bits_int_le h

theorem ilg_le_of_fits {E : ℕ} (hE : 1 ≤ E) {a : ℤ} (h : Fits E a) : ilg a ≤ E :=
  LapCost.ilg_le_of_lt hE h

theorem three_pow_ne_zero (n : ℕ) : ((3 : ℤ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)

theorem emod_three_pow (n : ℕ) (a : ℤ) : 0 ≤ a % 3 ^ n ∧ a % 3 ^ n < 3 ^ n :=
  ⟨Int.emod_nonneg _ (three_pow_ne_zero n), Int.emod_lt_of_pos _ (by positivity)⟩

/-- Pad `a` with zeros to length `k`. -/
def pad (a : List ℤ) (k : ℕ) : List ℤ := a ++ List.replicate (k - a.length) 0

theorem length_pad (a : List ℤ) (k : ℕ) : (pad a k).length = max a.length k := by
  simp [pad]; omega

theorem toPolyR_pad {R : Type} [CommRing R] (a : List ℤ) (k : ℕ) :
    toPolyR R (pad a k) = toPolyR R a := toPolyR_append_replicate a _

/-- `s − t c` reduced mod `3ⁿ`. -/
def subMulV (n : ℕ) (t s c : ℤ) : ℤ := (s - t * c) % 3 ^ n

/-- `x + y` reduced mod `3ⁿ`. -/
def addV (n : ℕ) (x y : ℤ) : ℤ := (x + y) % 3 ^ n

/-- `x y` reduced mod `3ⁿ`. -/
def mulV (n : ℕ) (x y : ℤ) : ℤ := (x * y) % 3 ^ n

/-- The value of `zLinC`: `a − t b` coefficientwise mod `3ⁿ`. -/
def linV (n : ℕ) (t : ℤ) (a b : List ℤ) : List ℤ := zipV (subMulV n t) (pad a b.length) b

/-- One pass of the schoolbook product mod `3ⁿ`: `x b + X r`. -/
def mulPassV (n : ℕ) (b : List ℤ) (x : ℤ) (r : List ℤ) : List ℤ :=
  zipV (addV n) (b.map (mulV n x)) (0 :: r)

/-- The value of `zMulC`. -/
def polyMulV (n : ℕ) (a b : List ℤ) : List ℤ := a.reverse.foldl (fun r x => mulPassV n b x r) []

/-- One pass of the remainder by `Xᵈ + fl` mod `3ⁿ`, on the entry `x`. -/
def remPassV (n : ℕ) (fl : List ℤ) (x : ℤ) (r : List ℤ) : List ℤ :=
  if r.length = fl.length then zipV (subMulV n (r.getLastD 0)) (x :: r).dropLast fl else x :: r

/-- The value of `zRemC`. -/
def remV (n : ℕ) (fl a : List ℤ) : List ℤ := a.reverse.foldl (fun r x => remPassV n fl x r) []

end ZPoly

open ZPoly

namespace Primitives

variable (prim : Primitives)

/-- `a mod P` by the §2.1 division with remainder, for the modulus `P = 3ⁿ` the run has computed
(the test `P = 0`, never true there, is a comparison and not charged). -/
noncomputable def mod3C (P : ℤ) (a : ℤ) : Comp ℤ :=
  if h : P = 0 then Comp.pure a else (prim.divmod a P h).run >>=ᶜ fun qr => Comp.pure qr.2

/-- `x y mod 3ⁿ` (§2.1 multiplication, then division). -/
noncomputable def mulMod3C (P : ℤ) (x y : ℤ) : Comp ℤ := (prim.mul x y).run >>=ᶜ prim.mod3C P

/-- `(x + y) mod 3ⁿ` (§2.1 addition, then division). -/
noncomputable def addMod3C (P : ℤ) (x y : ℤ) : Comp ℤ := (prim.add x y).run >>=ᶜ prim.mod3C P

/-- `(s − t c) mod 3ⁿ` (§2.1 multiplication, subtraction, division). -/
noncomputable def subMulMod3C (P : ℤ) (t s c : ℤ) : Comp ℤ :=
  (prim.mul t c).run >>=ᶜ fun u => prim.subC s u >>=ᶜ prim.mod3C P

/-- Coefficientwise reduction mod `P`. -/
noncomputable def zRedC (P : ℤ) (l : List ℤ) : Comp (List ℤ) := flMapC (prim.mod3C P) l

/-- `a − t b` mod `P`, coefficientwise (`a` padded with zeros to the length of `b`). -/
@[glue_allow List.length rCount, glue_allow ZPoly.pad rMove]
noncomputable def zLinC (P : ℤ) (t : ℤ) (a b : List ℤ) : Comp (List ℤ) :=
  flZipC (prim.subMulMod3C P t) (pad a b.length) b

/-- One pass of the schoolbook product mod `P`: from the product `r` of the entries after `x`
(with `b`), `x b + X r`. -/
noncomputable def zMulPass (P : ℤ) (b : List ℤ) (x : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  flMapC (prim.mulMod3C P x) b >>=ᶜ fun xb => flZipC (prim.addMod3C P) xb (0 :: r)

/-- **Product mod `P`** (schoolbook): an overwrite loop over `a` from its last entry. -/
@[glue_allow List.reverse rMove]
noncomputable def zMulC (P : ℤ) (a b : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.zMulPass P b) a.reverse []

/-- One pass of the remainder by the monic `Xᵈ + fl` mod `P` on the entry `x`: `s = x + X r`;
if `r` has `d` entries, the top coefficient `t` of `s` is cleared by `s − t (Xᵈ + fl)` (the
length test is not charged). -/
@[glue_allow List.dropLast rMove, glue_allow List.getLastD rMove, glue_allow List.length rCount]
noncomputable def zRemPass (P : ℤ) (fl : List ℤ) (x : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  if r.length = fl.length then flZipC (prim.subMulMod3C P (r.getLastD 0)) (x :: r).dropLast fl
  else Comp.pure (x :: r)

/-- **Remainder by the monic `Xᵈ + fl` mod `P`**: an overwrite loop over `a` from its last
entry, the state the remainder of the entries seen so far. -/
@[glue_allow List.reverse rMove]
noncomputable def zRemC (P : ℤ) (fl a : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.zRemPass P fl) a.reverse []

/-! ### Costs of the elementary steps -/

variable {E : ℕ}

/-- One elementary step's time `U = 3 C E²`. -/
def zU (E : ℕ) : ℕ := 3 * prim.C * E ^ 2

/-- One elementary step's space `W = (C + 8) E`. -/
def zW (E : ℕ) : ℕ := (prim.C + 8) * E

theorem detB_prim2 {α : Type} [Sized α] {v : α} {a b : ℤ} (hE : 1 ≤ E) (ha : Fits E a)
    (hb : Fits E b)
    (k : DetCost v (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b))) :
    Comp.DetB k.run v (prim.C * E ^ 2) (prim.C * E) := by
  have hm : max (ilg a) (ilg b) ≤ E := max_le (ilg_le_of_fits hE ha) (ilg_le_of_fits hE hb)
  exact (k.detB).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2))
    (Nat.mul_le_mul_left _ hm)

/-- **`mul` on operands that fit in `E` bits**: the §2.1 charge `prim.C * E ^ 2`, `prim.C * E`.
The field `mul` is charged the unbalanced `prim.C * ilg a * ilg b`, so this is `detB_prim2`
applied to `prim.mulSq` (`mulCost_le_sq`); it is stated for `(prim.mul a b).run`, the computation
the steps actually run, so that composing it needs no unfolding. -/
theorem detB_prim2_mul {a b : ℤ} (hE : 1 ≤ E) (ha : Fits E a) (hb : Fits E b) :
    Comp.DetB (prim.mul a b).run (a * b) (prim.C * E ^ 2) (prim.C * E) :=
  prim.detB_prim2 hE ha hb (prim.mulSq a b)

theorem detB_mod3C (n : ℕ) {a : ℤ} (hE : 1 ≤ E) (ha : Fits E a) (h3 : Fits E (3 ^ n)) :
    Comp.DetB (prim.mod3C (3 ^ n) a) (a % 3 ^ n) (prim.C * E ^ 2) (prim.C * E + 2 * (E + 1)) := by
  have hq : Fits E (a / 3 ^ n) := by
    unfold Fits at *
    have := Int.natAbs_ediv_le_natAbs a (3 ^ n)
    omega
  have hr : Fits E (a % 3 ^ n) := by
    unfold Fits at *
    have h1 := emod_three_pow n a
    have : (a % 3 ^ n).natAbs < ((3 : ℤ) ^ n).natAbs := by omega
    omega
  unfold mod3C
  rw [dite_eq_right (three_pow_ne_zero n)]
  refine ((prim.detB_prim2 hE ha h3 (prim.divmod a (3 ^ n) (three_pow_ne_zero n))).bind
    (f := fun qr : ℤ × ℤ => Comp.pure qr.2) (Comp.detB_pure _)).mono (le_of_eq (add_zero _)) ?_
  have h1 := bits_le_of_fits hq
  have h2 := bits_le_of_fits hr
  show max (prim.C * E) (Sized.bits (a / 3 ^ n) + Sized.bits (a % 3 ^ n) + 0) ≤ _
  omega

theorem fits_mod {n : ℕ} (h3 : Fits E (3 ^ n)) (a : ℤ) : Fits E (a % 3 ^ n) := by
  unfold Fits at *
  have h1 := emod_three_pow n a
  omega

theorem detB_mulMod3C (n : ℕ) {x y : ℤ} (hE : 1 ≤ E) (hx : Fits E x) (hy : Fits E y)
    (hxy : Fits E (x * y)) (h3 : Fits E (3 ^ n)) :
    Comp.DetB (prim.mulMod3C (3 ^ n) x y) (mulV n x y) (prim.zU E) (prim.zW E) := by
  refine ((prim.detB_prim2_mul hE hx hy).bind
    (prim.detB_mod3C n hE hxy h3)).mono ?_ ?_
  · unfold zU; nlinarith
  · have := bits_le_of_fits hxy
    unfold zW
    refine max_le (by nlinarith) ?_
    nlinarith

theorem detB_addMod3C (n : ℕ) {x y : ℤ} (hE : 1 ≤ E) (hx : Fits E x) (hy : Fits E y)
    (hxy : Fits E (x + y)) (h3 : Fits E (3 ^ n)) :
    Comp.DetB (prim.addMod3C (3 ^ n) x y) (addV n x y) (prim.zU E) (prim.zW E) := by
  refine ((prim.detB_prim2 hE hx hy (prim.addSq x y)).bind
    (prim.detB_mod3C n hE hxy h3)).mono ?_ ?_
  · unfold zU; nlinarith
  · have := bits_le_of_fits hxy
    unfold zW
    refine max_le (by nlinarith) ?_
    nlinarith

theorem detB_subMulMod3C (n : ℕ) {t s c : ℤ} (hE : 1 ≤ E) (ht : Fits E t) (hs : Fits E s)
    (hc : Fits E c) (htc : Fits E (t * c)) (hd : Fits E (s - t * c)) (h3 : Fits E (3 ^ n)) :
    Comp.DetB (prim.subMulMod3C (3 ^ n) t s c) (subMulV n t s c) (prim.zU E) (prim.zW E) := by
  have hn : Fits E (-(t * c)) := by unfold Fits at *; rwa [Int.natAbs_neg]
  have hsub : Comp.DetB (prim.subC s (t * c)) (s - t * c) (prim.C * E ^ 2) (prim.C * E) := by
    exact prim.detB_prim2 hE hs hn (prim.addSq s (-(t * c)))
  refine ((prim.detB_prim2_mul hE ht hc).bind
    (hsub.bind (prim.detB_mod3C n hE hd h3))).mono ?_ ?_
  · unfold zU; nlinarith
  · have h1 := bits_le_of_fits htc
    have h2 := bits_le_of_fits hd
    have e : (prim.C + 8) * E = prim.C * E + 8 * E := by ring
    unfold zW
    rw [e]
    refine max_le (by omega) ?_
    have : max (prim.C * E) (Sized.bits (s - t * c) + (prim.C * E + 2 * (E + 1))) ≤
        prim.C * E + 3 * E + 3 := max_le (by omega) (by omega)
    omega

end Primitives

/-! ### Values in `(ℤ/3ⁿ)[X]` -/

namespace ZPoly

open FlPoly

/-- A list read in `(ℤ/3ⁿ)[X]`. -/
noncomputable def zp (n : ℕ) (l : List ℤ) : (ZMod (3 ^ n))[X] := toPolyR (ZMod (3 ^ n)) l

@[simp] theorem zp_nil (n : ℕ) : zp n [] = 0 := rfl

@[simp] theorem zp_cons (n : ℕ) (a : ℤ) (l : List ℤ) :
    zp n (a :: l) = C (a : ZMod (3 ^ n)) + X * zp n l := rfl

theorem zp_append_single (n : ℕ) (y : ℤ) (l : List ℤ) :
    zp n (l ++ [y]) = zp n l + C (y : ZMod (3 ^ n)) * X ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, zp_cons, ih, List.length_cons]; ring

theorem degree_zp_lt (n : ℕ) (l : List ℤ) : (zp n l).degree < l.length := degree_toPolyR_lt l

theorem cast_emod3 (n : ℕ) (a : ℤ) : ((a % 3 ^ n : ℤ) : ZMod (3 ^ n)) = (a : ZMod (3 ^ n)) := by
  have := ZMod.intCast_mod a (3 ^ n)
  push_cast at this
  exact this

theorem zp_zipV_sub (n : ℕ) (t : ℤ) : ∀ a b : List ℤ, b.length ≤ a.length →
    zp n (zipV (subMulV n t) a b) = zp n a - C (t : ZMod (3 ^ n)) * zp n b
  | [], [], _ => by simp [zipV]
  | [], _ :: _, h => by simp at h
  | x :: a, [], _ => by simp [zipV]
  | x :: a, y :: b, h => by
    simp only [zipV, zp_cons, subMulV, cast_emod3]
    rw [zp_zipV_sub n t a b (by simpa using h)]
    push_cast; simp only [map_sub, map_mul]; ring

theorem zp_zipV_add (n : ℕ) : ∀ a b : List ℤ, zp n (zipV (addV n) a b) = zp n a + zp n b
  | [], b => by simp [zipV]
  | x :: a, [] => by simp [zipV]
  | x :: a, y :: b => by
    simp only [zipV, zp_cons, addV, cast_emod3]
    rw [zp_zipV_add n a b]
    push_cast; simp only [map_add]; ring

theorem zp_map_mul (n : ℕ) (x : ℤ) : ∀ b : List ℤ,
    zp n (b.map (mulV n x)) = C (x : ZMod (3 ^ n)) * zp n b
  | [] => by simp
  | y :: b => by
    simp only [List.map_cons, zp_cons, mulV, cast_emod3, zp_map_mul n x b]
    push_cast; simp only [map_mul]; ring

theorem red3_zipV {n : ℕ} {g : ℤ → ℤ → ℤ} (hg : ∀ x y, 0 ≤ g x y ∧ g x y < 3 ^ n) :
    ∀ a b : List ℤ, Red3 n a → Red3 n b → Red3 n (zipV g a b)
  | [], b, _, hb => by simpa [zipV] using hb
  | x :: a, [], ha, _ => by simpa [zipV] using ha
  | x :: a, y :: b, ha, hb => by
    intro z hz
    simp only [zipV, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hg x y
    · exact red3_zipV hg a b (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
        z hz

theorem foldl_reverse_cons {σ : Type} (f : σ → ℤ → σ) (s : σ) (x : ℤ) (a : List ℤ) :
    (x :: a).reverse.foldl f s = f (a.reverse.foldl f s) x := by simp

/-- **The product mod `3ⁿ`**: `zMulC`'s value reads as the product in `(ℤ/3ⁿ)[X]`, with entries
in `[0, 3ⁿ)` (for `b` reduced) and length `≤ |a| + |b|`. -/
theorem polyMulV_spec (n : ℕ) (b : List ℤ) (hb : Red3 n b) : ∀ a : List ℤ,
    zp n (polyMulV n a b) = zp n a * zp n b ∧ Red3 n (polyMulV n a b) ∧
      (polyMulV n a b).length ≤ a.length + b.length
  | [] => ⟨by simp [polyMulV], by simp [polyMulV, Red3], by simp [polyMulV]⟩
  | x :: a => by
    obtain ⟨h1, h2, h3⟩ := polyMulV_spec n b hb a
    have e : polyMulV n (x :: a) b = mulPassV n b x (polyMulV n a b) := foldl_reverse_cons _ _ _ _
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · rw [mulPassV, zp_zipV_add, zp_map_mul, zp_cons, h1, zp_cons]
      simp only [Int.cast_zero, map_zero, zero_add]; ring
    · refine red3_zipV (fun x y => emod_three_pow n _) _ _ ?_ ?_
      · intro z hz
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        exact emod_three_pow n _
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨le_rfl, by positivity⟩
        · exact h2 z hz
    · rw [mulPassV, Primitives.zipV_eq_zip]
      simp only [List.length_append, List.length_map, List.length_zip, List.length_drop,
        List.length_cons]
      omega

theorem toPolyR_append_single {R : Type} [CommRing R] (y : ℤ) : ∀ l : List ℤ,
    toPolyR R (l ++ [y]) = toPolyR R l + C (y : R) * X ^ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.cons_append, toPolyR_cons, toPolyR_append_single y l, List.length_cons]
    ring

/-- The monic `Xᵈ + fl` in `(ℤ/3ⁿ)[X]`. -/
noncomputable def fz (n : ℕ) (fl : List ℤ) : (ZMod (3 ^ n))[X] := X ^ fl.length + zp n fl

theorem fz_monic (n : ℕ) (fl : List ℤ) : (fz n fl).Monic := by
  unfold fz
  exact monic_X_pow_add (degree_toPolyR_lt fl)

/-- One pass of the remainder keeps "`r` has `≤ d` entries and `r ≡ (the entries seen) mod f`". -/
theorem remPassV_spec (n : ℕ) (fl : List ℤ) (x : ℤ) (r : List ℤ) (hr : r.length ≤ fl.length) :
    (remPassV n fl x r).length ≤ fl.length ∧
      fz n fl ∣ (C (x : ZMod (3 ^ n)) + X * zp n r) - zp n (remPassV n fl x r) := by
  unfold remPassV
  split_ifs with h
  · have hs : x :: r = (x :: r).dropLast ++ [(x :: r).getLast (by simp)] :=
      (List.dropLast_append_getLast _).symm
    have hlen : ((x :: r).dropLast).length = fl.length := by simp [h]
    refine ⟨?_, ?_⟩
    · rw [Primitives.zipV_eq_zip]; simp [List.length_zip, hlen]
    · rw [zp_zipV_sub n _ _ _ hlen.ge]
      have e1 : C (x : ZMod (3 ^ n)) + X * zp n r = zp n (x :: r) := by simp
      rw [e1]
      have e2 : zp n (x :: r) = zp n ((x :: r).dropLast) +
          C (((x :: r).getLast (by simp) : ℤ) : ZMod (3 ^ n)) * X ^ fl.length := by
        conv_lhs => rw [hs]
        rw [zp_append_single, hlen]
      rw [e2]
      rcases r.eq_nil_or_concat with hr0 | ⟨r', y, rfl⟩
      · subst hr0
        have hfl : fl = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
        subst hfl
        refine ⟨C (x : ZMod (3 ^ n)), ?_⟩
        simp [fz]
      · have hl : ∀ hne, (x :: r'.concat y).getLast hne = y := fun _ => by simp
        have hd : (r'.concat y).getLastD 0 = y := by simp
        rw [hl, hd]
        exact ⟨C (y : ZMod (3 ^ n)), by unfold fz; ring⟩
  · refine ⟨?_, ⟨0, by simp⟩⟩
    simp only [List.length_cons]; omega

/-- **The remainder by `Xᵈ + fl` mod `3ⁿ`**: `zRemC`'s value has `≤ d` entries and reads as
`a mod (Xᵈ + fl)` in `(ℤ/3ⁿ)[X]`. -/
theorem remV_spec (n : ℕ) (fl : List ℤ) : ∀ a : List ℤ,
    (remV n fl a).length ≤ fl.length ∧ fz n fl ∣ zp n a - zp n (remV n fl a)
  | [] => ⟨by simp [remV], ⟨0, by simp [remV]⟩⟩
  | x :: a => by
    obtain ⟨h1, h2⟩ := remV_spec n fl a
    have e : remV n fl (x :: a) = remPassV n fl x (remV n fl a) := foldl_reverse_cons _ _ _ _
    rw [e]
    obtain ⟨g1, g2⟩ := remPassV_spec n fl x (remV n fl a) h1
    refine ⟨g1, ?_⟩
    have : zp n (x :: a) - zp n (remPassV n fl x (remV n fl a)) =
        X * (zp n a - zp n (remV n fl a)) +
          ((C (x : ZMod (3 ^ n)) + X * zp n (remV n fl a)) -
            zp n (remPassV n fl x (remV n fl a))) := by simp; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) g2

theorem remV_eq_modByMonic (n : ℕ) (fl a : List ℤ) :
    zp n (remV n fl a) = zp n a %ₘ fz n fl := by
  obtain ⟨h1, h2⟩ := remV_spec n fl a
  have hm := fz_monic n fl
  rcases subsingleton_or_nontrivial (ZMod (3 ^ n)) with hs | hs
  · exact Subsingleton.elim _ _
  have hdeg : (zp n (remV n fl a)).degree < (fz n fl).degree := by
    have hx : (X ^ fl.length : (ZMod (3 ^ n))[X]).degree = fl.length := degree_X_pow _
    rw [fz, degree_add_eq_left_of_degree_lt (by rw [hx]; exact degree_zp_lt n fl), hx]
    exact (degree_zp_lt n _).trans_le (by exact_mod_cast h1)
  rw [modByMonic_eq_of_dvd_sub hm h2, (modByMonic_eq_self_iff hm).2 hdeg]

end ZPoly

end IntegerFactorization
