module

public import IntegerFactorization.Sec6.ZPolyCost
public import IntegerFactorization.Sec5.Lemma52Alg
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Integer polynomial arithmetic for the final test of Lemma 5.2 (PDF p. 44)

The last step of the proof of Lemma 5.2 (PDF p. 44): "Let `β̂(X) = ∑_{j=0}^{d−1} b̂_j X^j` be the
balanced representative of `β_K` with `|b̂_j| ≤ (3^{2^K} − 1)/2`. … Finally, compute `Γ̃(X)`
sequentially in `ℤ[X]/(f̃_ι)` and test `|b̂_j| ≤ 2^{B_bit}` and `β̂(X)² ≡ Γ̃(X) (mod f̃_ι)`". The
paper states no cost for forming `β̂`, `β̂²` or its remainder by `f̃_ι` (docs/costs.md §C),
so they are compositions of the §2.1 integer primitives (PDF p. 7) at their §2.1 cost, over `ℤ`
(no reduction):

* `balListC P l`: the balanced representative mod `P = 3^N`, the modulus the run has computed
  (`a ↦ a − P` when `2a > P`; one subtraction, the comparison not charged);
* `zMulZC a b`: the schoolbook product over `ℤ` (an overwrite loop over `a`, last entry first);
* `zRemZC fl a`: the remainder by the monic `Xᵈ + fl` over `ℤ` (as `zRemC`, without reduction).

Values: `toPolyR ℤ` of the result is the balanced representative, the product, the remainder
(`modByMonic`). Costs (`Comp.DetB`): a count of §2.1 calls times `C E²`, for a bit bound `E` of
every integer handled.
-/

namespace IntegerFactorization

open Polynomial FlPoly ZPoly
open scoped _root_.IntegerFactorization.Comp

namespace ZPoly

/-- One pass of the schoolbook product over `ℤ`: `x b + X r`. -/
def mulZPassV (b : List ℤ) (x : ℤ) (r : List ℤ) : List ℤ := zipV (· + ·) (b.map (x * ·)) (0 :: r)

/-- The value of `zMulZC`. -/
def mulZV (a b : List ℤ) : List ℤ := a.reverse.foldl (fun r x => mulZPassV b x r) []

/-- One pass of the remainder by `Xᵈ + fl` over `ℤ`, on the entry `x`. -/
def remZPassV (fl : List ℤ) (x : ℤ) (r : List ℤ) : List ℤ :=
  if r.length = fl.length then zipV (fun s c => s - r.getLastD 0 * c) (x :: r).dropLast fl
  else x :: r

/-- The value of `zRemZC`. -/
def remZV (fl a : List ℤ) : List ℤ := a.reverse.foldl (fun r x => remZPassV fl x r) []

/-- The balanced representative of one entry: `a − 3^N` when `2a > 3^N`. -/
def balZ (N : ℕ) (a : ℤ) : ℤ := if 3 ^ N < 2 * a then a - 3 ^ N else a

/-- A list read in `ℤ[X]`. -/
local notation "tz" => toPolyR ℤ

theorem tz_zipV_add : ∀ a b : List ℤ, tz (zipV (· + ·) a b) = tz a + tz b
  | [], b => by simp [zipV]
  | x :: a, [] => by simp [zipV]
  | x :: a, y :: b => by
    simp only [zipV, toPolyR_cons, tz_zipV_add a b]
    simp only [Int.cast_id, map_add]; ring

theorem tz_map_mul (x : ℤ) : ∀ b : List ℤ, tz (b.map (x * ·)) = C x * tz b
  | [] => by simp
  | y :: b => by
    simp only [List.map_cons, toPolyR_cons, tz_map_mul x b]
    simp only [Int.cast_id, map_mul]; ring

theorem tz_zipV_sub (t : ℤ) : ∀ a b : List ℤ, b.length ≤ a.length →
    tz (zipV (fun s c => s - t * c) a b) = tz a - C t * tz b
  | [], [], _ => by simp [zipV]
  | [], _ :: _, h => by simp at h
  | x :: a, [], _ => by simp [zipV]
  | x :: a, y :: b, h => by
    simp only [zipV, toPolyR_cons]
    rw [tz_zipV_sub t a b (by simpa using h)]
    simp only [Int.cast_id, map_sub, map_mul]; ring

theorem length_mulZPassV (b r : List ℤ) (x : ℤ) :
    (mulZPassV b x r).length = max b.length (r.length + 1) := by
  rw [mulZPassV, Primitives.zipV_eq_zip]
  simp only [List.length_append, List.length_map, List.length_zip, List.length_drop,
    List.length_cons]
  omega

/-- **The product over `ℤ`.** -/
theorem mulZV_spec (b : List ℤ) : ∀ a : List ℤ,
    tz (mulZV a b) = tz a * tz b ∧ (mulZV a b).length ≤ a.length + b.length
  | [] => ⟨by simp [mulZV], by simp [mulZV]⟩
  | x :: a => by
    obtain ⟨h1, h3⟩ := mulZV_spec b a
    have e : mulZV (x :: a) b = mulZPassV b x (mulZV a b) := foldl_reverse_cons _ _ _ _
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [mulZPassV, tz_zipV_add, tz_map_mul, toPolyR_cons, h1, toPolyR_cons]
      simp only [Int.cast_zero, map_zero, zero_add, Int.cast_id]; ring
    · rw [length_mulZPassV]; simp only [List.length_cons]; omega

theorem toPolyR_int_append_single (y : ℤ) : ∀ l : List ℤ,
    tz (l ++ [y]) = tz l + C y * X ^ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.cons_append, toPolyR_cons, toPolyR_int_append_single y l, List.length_cons]
    simp only [Int.cast_id]; ring

/-- The monic `Xᵈ + fl` in `ℤ[X]`. -/
noncomputable def fZ (fl : List ℤ) : ℤ[X] := X ^ fl.length + tz fl

theorem fZ_monic (fl : List ℤ) : (fZ fl).Monic :=
  monic_X_pow_add (degree_toPolyR_lt fl)

theorem remZPassV_spec (fl : List ℤ) (x : ℤ) (r : List ℤ) (hr : r.length ≤ fl.length) :
    (remZPassV fl x r).length ≤ fl.length ∧
      fZ fl ∣ (C x + X * tz r) - tz (remZPassV fl x r) := by
  unfold remZPassV
  split_ifs with h
  · have hs : x :: r = (x :: r).dropLast ++ [(x :: r).getLast (by simp)] :=
      (List.dropLast_append_getLast _).symm
    have hlen : ((x :: r).dropLast).length = fl.length := by simp [h]
    refine ⟨?_, ?_⟩
    · rw [Primitives.zipV_eq_zip]; simp [List.length_zip, hlen]
    · rw [tz_zipV_sub _ _ _ hlen.ge]
      have e1 : C x + X * tz r = tz (x :: r) := by simp
      rw [e1]
      have e2 : tz (x :: r) = tz ((x :: r).dropLast) +
          C ((x :: r).getLast (by simp)) * X ^ fl.length := by
        conv_lhs => rw [hs]
        rw [toPolyR_int_append_single, hlen]
      rw [e2]
      rcases r.eq_nil_or_concat with hr0 | ⟨r', y, rfl⟩
      · subst hr0
        have hfl : fl = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
        subst hfl
        exact ⟨C x, by simp [fZ]⟩
      · have hl : ∀ hne, (x :: r'.concat y).getLast hne = y := fun _ => by simp
        have hd : (r'.concat y).getLastD 0 = y := by simp
        rw [hl, hd]
        exact ⟨C y, by unfold fZ; ring⟩
  · refine ⟨?_, ⟨0, by simp⟩⟩
    simp only [List.length_cons]; omega

theorem remZV_spec (fl : List ℤ) : ∀ a : List ℤ,
    (remZV fl a).length ≤ fl.length ∧ fZ fl ∣ tz a - tz (remZV fl a)
  | [] => ⟨by simp [remZV], ⟨0, by simp [remZV]⟩⟩
  | x :: a => by
    obtain ⟨h1, h2⟩ := remZV_spec fl a
    have e : remZV fl (x :: a) = remZPassV fl x (remZV fl a) := foldl_reverse_cons _ _ _ _
    rw [e]
    obtain ⟨g1, g2⟩ := remZPassV_spec fl x (remZV fl a) h1
    refine ⟨g1, ?_⟩
    have : tz (x :: a) - tz (remZPassV fl x (remZV fl a)) =
        X * (tz a - tz (remZV fl a)) +
          ((C x + X * tz (remZV fl a)) - tz (remZPassV fl x (remZV fl a))) := by simp; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) g2

/-- **The remainder by `Xᵈ + fl` over `ℤ`.** -/
theorem remZV_eq_modByMonic (fl a : List ℤ) : tz (remZV fl a) = tz a %ₘ fZ fl := by
  obtain ⟨h1, h2⟩ := remZV_spec fl a
  have hm := fZ_monic fl
  have hdeg : (tz (remZV fl a)).degree < (fZ fl).degree := by
    have hx : (X ^ fl.length : ℤ[X]).degree = fl.length := degree_X_pow _
    rw [fZ, degree_add_eq_left_of_degree_lt (by rw [hx]; exact degree_toPolyR_lt fl), hx]
    exact (degree_toPolyR_lt _).trans_le (by exact_mod_cast h1)
  rw [modByMonic_eq_of_dvd_sub hm h2, (modByMonic_eq_self_iff hm).2 hdeg]

theorem tz_map_balZ (N : ℕ) (l : List ℤ) : tz (l.map (balZ N)) = HenselSqrt.coeffBal N (tz l) := by
  ext j
  rw [coeff_toPolyR, HenselSqrt.coeffBal, HenselSqrt.coeff_mapCoeff, coeff_toPolyR]
  have h0 : balZ N 0 = 0 := by simp [balZ]
  simp only [Int.cast_id]
  rw [← h0, List.getD_map, h0]
  rfl

/-- Entries of `zipV g a b`: entries of `a`, of `b`, or values `g x y`. -/
theorem mem_zipV {a b : List ℤ} {g : ℤ → ℤ → ℤ} {P : ℤ → Prop} (hg : ∀ x ∈ a, ∀ y ∈ b, P (g x y))
    (ha : ∀ x ∈ a, P x) (hb : ∀ y ∈ b, P y) : ∀ z ∈ zipV g a b, P z := by
  intro z hz
  rw [Primitives.zipV_eq_zip] at hz
  rcases List.mem_append.1 hz with hz | hz
  · rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hz
      exact hg _ (List.of_mem_zip hxy).1 _ (List.of_mem_zip hxy).2
    · exact ha z (List.mem_of_mem_drop hz)
  · exact hb z (List.mem_of_mem_drop hz)

end ZPoly

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- `s − t c` over `ℤ` (§2.1 multiplication and subtraction). -/
noncomputable def subMulC (t s c : ℤ) : Comp ℤ := (prim.mul t c).run >>=ᶜ fun u => prim.subC s u

/-- One pass of the schoolbook product over `ℤ`: `x b + X r`. -/
noncomputable def zMulZPass (b : List ℤ) (x : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  flMapC (fun y => (prim.mul x y).run) b >>=ᶜ fun xb =>
    flZipC (fun u v => (prim.add u v).run) xb (0 :: r)

/-- **Product over `ℤ`** (schoolbook): an overwrite loop over `a` from its last entry. -/
@[glue_allow List.reverse rMove]
noncomputable def zMulZC (a b : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.zMulZPass b) a.reverse []

/-- One pass of the remainder by `Xᵈ + fl` over `ℤ` (the length test is not charged). -/
@[glue_allow List.dropLast rMove, glue_allow List.getLastD rMove, glue_allow List.length rCount]
noncomputable def zRemZPass (fl : List ℤ) (x : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  if r.length = fl.length then flZipC (prim.subMulC (r.getLastD 0)) (x :: r).dropLast fl
  else Comp.pure (x :: r)

/-- **Remainder by the monic `Xᵈ + fl` over `ℤ`**: an overwrite loop over `a` from its last
entry. -/
@[glue_allow List.reverse rMove]
noncomputable def zRemZC (fl a : List ℤ) : Comp (List ℤ) :=
  Comp.iterate (prim.zRemZPass fl) a.reverse []

/-- One entry of the balanced representative mod `P = 3^N` (the modulus the run has computed):
`a − P` (§2.1 subtraction) when `2a > P` (the comparison is not charged). -/
@[glue_allow HMul.hMul@Int rLin]
noncomputable def balStepC (P : ℤ) (a : ℤ) : Comp ℤ :=
  if P < 2 * a then prim.subC a P else Comp.pure a

/-- **The balanced representative** of a residue mod `P = 3^N`. -/
noncomputable def balListC (P : ℤ) (l : List ℤ) : Comp (List ℤ) := flMapC (prim.balStepC P) l

/-! ### Reading no coins -/

/-! ### Costs -/

/-- **The balanced representative** (entries in `[0, 3^N)`, `3^N` of `≤ E` bits): one
subtraction per entry. -/
theorem detB_balListC (N : ℕ) {E : ℕ} (hE : 1 ≤ E) (h3 : Fits E (3 ^ N)) {l : List ℤ}
    (hl : Red3 N l) :
    DetB (prim.balListC (3 ^ N) l) (l.map (balZ N)) (l.length * (prim.C * E ^ 2))
      ((l.length + 1) * (E + 1) + prim.C * E) := by
  refine detB_flMapC l fun a ha => ⟨?_, ?_⟩
  · have hfa : Fits E a := fits_of_le h3 (red3_le hl ha)
    unfold balStepC balZ
    split_ifs
    · have hn : Fits E (-(3 ^ N : ℤ)) := by unfold Fits at *; rwa [Int.natAbs_neg]
      exact prim.detB_prim2 hE hfa hn (prim.addSq a (-(3 ^ N)))
    · exact (detB_pure a).mono (Nat.zero_le _) (Nat.zero_le _)
  · have h0 := hl a ha
    unfold balZ Fits at *
    have h3' : ((3 : ℤ) ^ N).natAbs = 3 ^ N := by rw [Int.natAbs_pow]; rfl
    rw [h3'] at h3
    split_ifs with h
    · have : (a - 3 ^ N).natAbs ≤ 3 ^ N := by
        have : (a - 3 ^ N).natAbs = ((3 : ℤ) ^ N - a).natAbs := by
          rw [← Int.natAbs_neg]; ring_nf
        rw [this]
        have h4 : ((3 : ℤ) ^ N - a).natAbs ≤ ((3 : ℤ) ^ N).natAbs := by omega
        rwa [h3'] at h4
      omega
    · have : a.natAbs < 3 ^ N := red3_natAbs hl ha
      omega

theorem detB_prim2_of_natAbs_le {α : Type} [Sized α] {v : α} {a b : ℤ} {E A : ℕ} (hE : 1 ≤ E)
    (hA : A < 2 ^ E) (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ A)
    (k : DetCost v (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b))) :
    DetB k.run v (prim.C * E ^ 2) (prim.C * E) :=
  prim.detB_prim2 hE (fits_of_le hA ha) (fits_of_le hA hb) k

/-- **`mul` on operands with `|a|, |b| ≤ A < 2^E`** (`detB_prim2_mul` through `fits_of_le`). -/
theorem detB_prim2_mul_of_natAbs_le {a b : ℤ} {E A : ℕ} (hE : 1 ≤ E) (hA : A < 2 ^ E)
    (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ A) :
    DetB (prim.mul a b).run (a * b) (prim.C * E ^ 2) (prim.C * E) :=
  prim.detB_prim2_mul hE (fits_of_le hA ha) (fits_of_le hA hb)

/-- **`subC` on operands with `|a|, |b| ≤ A < 2^E`**: the §2.1 charge `prim.C * E ^ 2`,
`prim.C * E`. The field `add` is charged the linear `prim.C * max (ilg a) (ilg b)`, so this is
`detB_prim2_of_natAbs_le` applied to `prim.addSq` (`addCost_le_sq`); it is stated for
`prim.subC a b`, the computation the steps actually run, so that composing it needs no
unfolding. -/
theorem detB_prim2_subC_of_natAbs_le {a b : ℤ} {E A : ℕ} (hE : 1 ≤ E) (hA : A < 2 ^ E)
    (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ A) :
    DetB (prim.subC a b) (a - b) (prim.C * E ^ 2) (prim.C * E) :=
  (prim.detB_prim2_of_natAbs_le hE hA ha (by rwa [Int.natAbs_neg] : (-b).natAbs ≤ A)
    (prim.addSq a (-b))).of_out (prim.out_subC a b)

/-- **`mul` on operands of different sizes** (`docs/DEVIATIONS.md` (mul-charge)): `|a| < 2^E`,
`|b| < 2^e` with `e ≤ E`, charged the field's unbalanced bound, so time `C E e` and space `C E`.
This is the form the sequential `Γ̃` schedule of PDF p. 44 needs (`Primitives.detB_gamC`), where
each product is a `B_bit`-sized coefficient by a short `O(ln N + d ln M)`-bit integer: charged the
balanced `detB_prim2_mul` instead, one update would cost `C E²` per product and the `M_fac`
updates would exceed the `O(d³B²_bit)` of the paper's count. -/
theorem detB_mul_unbal {a b : ℤ} {E e : ℕ} (hE : 1 ≤ E) (he : 1 ≤ e)
    (ha : Fits E a) (hb : Fits e b) :
    DetB (prim.mul a b).run (a * b) (prim.C * E * e) (prim.C * max E e) :=
  (prim.mul a b).detB.mono
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ilg_le_of_fits hE ha)) (ilg_le_of_fits he hb))
    (Nat.mul_le_mul_left _ (max_le_max (ilg_le_of_fits hE ha) (ilg_le_of_fits he hb)))

/-- **`add` charged its linear bound** (`docs/DEVIATIONS.md` (add-charge)): `|a|, |b| < 2^E`,
so time and space `C E`. -/
theorem detB_add_lin {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : Fits E a) (hb : Fits E b) :
    DetB (prim.add a b).run (a + b) (prim.C * E) (prim.C * E) :=
  have hm : max (ilg a) (ilg b) ≤ E := max_le (ilg_le_of_fits hE ha) (ilg_le_of_fits hE hb)
  (prim.add a b).detB.mono (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ hm)

/-- **`subC` charged `add`'s linear bound** (`docs/DEVIATIONS.md` (add-charge)), stated for
`prim.subC a b` itself so that composing it needs no unfolding. -/
theorem detB_subC_lin {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : Fits E a) (hb : Fits E b) :
    DetB (prim.subC a b) (a - b) (prim.C * E) (prim.C * E) :=
  (prim.detB_add_lin hE ha (by unfold Fits at *; rwa [Int.natAbs_neg])).of_out
    (prim.out_subC a b)

/-- **`s − t c` with a short multiplier** (`|t|, |s|, |t c| < 2^E`, `|c| < 2^e`, `e ≤ E`): one
unbalanced product and one linear subtraction, against `detB_subMulC`'s two balanced calls. -/
theorem detB_subMulC_unbal {t s c : ℤ} {E e : ℕ} (hE : 1 ≤ E) (he : 1 ≤ e) (heE : e ≤ E)
    (ht : Fits E t) (hs : Fits E s) (hc : Fits e c) (htc : Fits E (t * c)) :
    DetB (prim.subMulC t s c) (s - t * c) (prim.C * E * e + prim.C * E) (E + 1 + prim.C * E) := by
  refine (((prim.detB_mul_unbal hE he ht hc).mono le_rfl
    (Nat.mul_le_mul_left _ (max_le le_rfl heE))).bind
    (prim.detB_subC_lin hE hs htc)).mono le_rfl ?_
  have := bits_le_of_fits htc
  exact max_le (by omega) (by omega)

/-- **Product over `ℤ`** of lists of `≤ L` entries of absolute value `≤ A`, with
`L A² < 2^E`: `|a|` passes of `≤ 3L` calls. -/
theorem detB_zMulZC {a b : List ℤ} {L A E : ℕ} (hE : 1 ≤ E) (hL1 : 1 ≤ L)
    (hAE : L * A ^ 2 < 2 ^ E) (ha : ∀ x ∈ a, x.natAbs ≤ A) (hb : ∀ y ∈ b, y.natAbs ≤ A)
    (hL : a.length ≤ L ∧ b.length ≤ L) :
    DetB (prim.zMulZC a b) (mulZV a b) (L * (3 * L * (prim.C * E ^ 2)))
      ((5 * L + 2) * (E + 1) + 3 + prim.C * E) := by
  have hAA : A ≤ L * A ^ 2 := by
    rcases Nat.eq_zero_or_pos A with h | h
    · simp [h]
    · nlinarith
  have hit := DetB.iterate_mem (step := prim.zMulZPass b) (fun x r => mulZPassV b x r)
    (fun j r => (∀ y ∈ r, y.natAbs ≤ j * A ^ 2) ∧ r.length ≤ j + b.length) L
    (3 * L * (prim.C * E ^ 2)) ((5 * L + 2) * (E + 1) + 3 + prim.C * E)
    (fun x => x.natAbs ≤ A)
    (fun j x r hx hj hI => by
      have hxb : ∀ u ∈ b.map (x * ·), u.natAbs ≤ A ^ 2 := by
        intro u hu; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
        rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hx (hb y hy)
      have hr0 : ∀ v ∈ 0 :: r, v.natAbs ≤ j * A ^ 2 := by
        intro v hv; simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · simp
        · exact hI.1 v hv
      have hjL : (j + 1) * A ^ 2 ≤ L * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨mem_zipV (fun u hu v hv => by
          have := Int.natAbs_add_le u v; have := hxb u hu; have := hr0 v hv; nlinarith)
          (fun u hu => (hxb u hu).trans (by nlinarith)) (fun v hv => (hr0 v hv).trans
            (by nlinarith)), by rw [length_mulZPassV]; omega⟩,
        (3 * L + 2) * (E + 1) + 2 + prim.C * E, ?_, ?_⟩
      · have h1 := detB_flMapC (E := E) (g := (x * ·)) b fun y hy =>
          ⟨prim.detB_prim2_mul_of_natAbs_le hE (lt_of_le_of_lt hAA hAE) hx (hb y hy),
            fits_of_le hAE (by
              rw [Int.natAbs_mul]
              calc x.natAbs * y.natAbs ≤ A * A := Nat.mul_le_mul hx (hb y hy)
                _ = A ^ 2 := (sq A).symm
                _ ≤ L * A ^ 2 := Nat.le_mul_of_pos_left _ hL1)⟩
        have h2 := detB_flZipC (n := 2 * L) (E := E) (f := fun u v => (prim.add u v).run)
          (g := (· + ·)) (a := b.map (x * ·)) (b := 0 :: r)
          (fun u hu v hv => by
            have hu' := hxb u hu
            have hv' := hr0 v hv
            have hs := Int.natAbs_add_le u v
            refine ⟨prim.detB_prim2_of_natAbs_le hE hAE (by nlinarith) (by nlinarith)
                (prim.addSq u v),
              fits_of_le hAE (by nlinarith)⟩)
          ⟨by simp; omega, by simp; omega⟩
        have hbits := bits_list_fits (E := E) (l := b.map (x * ·)) fun u hu =>
          fits_of_le hAE ((hxb u hu).trans (by nlinarith))
        simp only [List.length_map] at hbits
        refine (h1.bind h2).mono ?_ ?_
        · have := Nat.mul_le_mul_right (prim.C * E ^ 2) hL.2
          nlinarith
        · have h3 : (b.length + 1) * (E + 1) ≤ (L + 1) * (E + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have h4 : b.length * (E + 1) ≤ L * (E + 1) := Nat.mul_le_mul_right _ hL.2
          refine max_le (by nlinarith) (by nlinarith)
      · have hbits := bits_list_fits (E := E) (l := r) fun v hv =>
          fits_of_le hAE ((hI.1 v hv).trans (Nat.mul_le_mul_right _ (by omega)))
        have h4 : r.length * (E + 1) ≤ (2 * L) * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
    a.reverse 0 [] (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp; omega)
    ⟨fun _ h => by simp at h, by simp⟩
  refine hit.mono ?_ le_rfl
  simp only [List.length_reverse]
  exact Nat.mul_le_mul_right _ hL.1

theorem detB_subMulC {t s c : ℤ} {E A : ℕ} (hE : 1 ≤ E) (hA : A < 2 ^ E) (ht : t.natAbs ≤ A)
    (hs : s.natAbs ≤ A) (hc : c.natAbs ≤ A) (htc : (t * c).natAbs ≤ A) :
    DetB (prim.subMulC t s c) (s - t * c) (2 * (prim.C * E ^ 2)) (2 * (E + 1) + prim.C * E) := by
  have h2 : DetB (prim.subC s (t * c)) (s - t * c) (prim.C * E ^ 2) (prim.C * E) :=
    prim.detB_prim2_subC_of_natAbs_le hE hA hs htc
  refine ((prim.detB_prim2_mul_of_natAbs_le hE hA ht hc).bind h2).mono (by omega) ?_
  have := bits_le_of_fits (fits_of_le hA htc)
  exact max_le (by omega) (by omega)

/-- **Remainder by `Xᵈ + fl` over `ℤ`**: entries of `a` of absolute value `≤ h` (`h ≥ 1`), of `fl`
`≤ H`, `|a| ≤ L`, `|fl| ≤ d`, `h (1+H)^L < 2^E`: `|a|` passes of `≤ d` steps of two calls. -/
theorem detB_zRemZC {fl a : List ℤ} {L d h H E : ℕ} (hE : 1 ≤ E) (hh : 1 ≤ h)
    (hhE : h * (1 + H) ^ L < 2 ^ E)
    (ha : ∀ x ∈ a, x.natAbs ≤ h) (hfl : ∀ c ∈ fl, c.natAbs ≤ H) (hL : a.length ≤ L)
    (hd : fl.length ≤ d) :
    DetB (prim.zRemZC fl a) (remZV fl a) (L * (d * (2 * (prim.C * E ^ 2))))
      ((2 * d + 1) * (E + 1) + 2 + 2 * (E + 1) + prim.C * E) := by
  have hpow : ∀ j ≤ L, h * (1 + H) ^ j < 2 ^ E := fun j hj =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)) hhE
  have hit := DetB.iterate_mem (step := prim.zRemZPass fl) (fun x r => remZPassV fl x r)
    (fun j r => (∀ y ∈ r, y.natAbs ≤ h * (1 + H) ^ j) ∧ r.length ≤ fl.length) L
    (d * (2 * (prim.C * E ^ 2))) ((2 * d + 1) * (E + 1) + 2 + 2 * (E + 1) + prim.C * E)
    (fun x => x.natAbs ≤ h)
    (fun j x r hx hj hI => by
      have hpj : h * (1 + H) ^ j ≤ h * (1 + H) ^ (j + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hH : H ≤ h * (1 + H) ^ (j + 1) := by
        have h1 : 1 + H ≤ (1 + H) ^ (j + 1) := by
          calc 1 + H = (1 + H) ^ 1 := (pow_one _).symm
            _ ≤ (1 + H) ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : (1 + H) ^ (j + 1) ≤ h * (1 + H) ^ (j + 1) := Nat.le_mul_of_pos_left _ hh
        omega
      have hxr : ∀ y ∈ x :: r, y.natAbs ≤ h * (1 + H) ^ j := by
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
        · exact hI.1 y hy
      have ht : (r.getLastD 0).natAbs ≤ h * (1 + H) ^ j := by
        rcases r.eq_nil_or_concat with h0 | ⟨r', y, rfl⟩
        · simp [h0]
        · rw [show (r'.concat y).getLastD 0 = y by simp]
          exact hI.1 y (by simp)
      have hstep : ∀ s ∈ (x :: r).dropLast, ∀ c ∈ fl,
          (r.getLastD 0 * c).natAbs ≤ h * (1 + H) ^ (j + 1) ∧
            (s - r.getLastD 0 * c).natAbs ≤ h * (1 + H) ^ (j + 1) := by
        intro s hs c hc
        have hs' := hxr s (List.mem_of_mem_dropLast hs)
        have hc' := hfl c hc
        have h1 : (r.getLastD 0 * c).natAbs ≤ h * (1 + H) ^ j * H := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul ht hc'
        have e : h * (1 + H) ^ (j + 1) = h * (1 + H) ^ j + h * (1 + H) ^ j * H := by ring
        have h2 := Int.natAbs_sub_le s (r.getLastD 0 * c)
        constructor <;> omega
      refine ⟨⟨?_, (remZPassV_spec fl x r hI.2).1⟩, (d + 1) * (E + 1) + 1 + 2 * (E + 1) +
        prim.C * E, ?_, ?_⟩
      · unfold remZPassV
        split_ifs
        · exact mem_zipV (fun s hs c hc => (hstep s hs c hc).2)
            (fun s hs => (hxr s (List.mem_of_mem_dropLast hs)).trans hpj)
            (fun c hc => (hfl c hc).trans hH)
        · exact fun y hy => (hxr y hy).trans hpj
      · unfold zRemZPass remZPassV
        split_ifs with hlen
        · have hA := hpow (j + 1) (by omega)
          refine (detB_flZipC (n := d) (E := E) (f := prim.subMulC (r.getLastD 0))
            (g := fun s c => s - r.getLastD 0 * c) (fun s hs c hc =>
            ⟨prim.detB_subMulC hE hA (ht.trans hpj)
              ((hxr s (List.mem_of_mem_dropLast hs)).trans hpj) ((hfl c hc).trans hH)
              (hstep s hs c hc).1,
            fits_of_le hA (hstep s hs c hc).2⟩) ⟨by simp; omega, hd⟩).mono le_rfl (by omega)
        · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      · have hbits := bits_list_fits (E := E) (l := r) fun v hv =>
          fits_of_le (hpow j (by omega)) (hI.1 v hv)
        have h4 : r.length * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
    a.reverse 0 [] (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp; omega)
    ⟨fun _ h => by simp at h, by simp⟩
  refine hit.mono ?_ le_rfl
  simp only [List.length_reverse]
  exact Nat.mul_le_mul_right _ hL

end Primitives

end IntegerFactorization
