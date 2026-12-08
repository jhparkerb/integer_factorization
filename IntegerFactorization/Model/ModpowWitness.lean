module

public import IntegerFactorization.PrimSteps
public import IntegerFactorization.Model.PrimitivesWitness

@[expose] public section

/-!
# `modpow` derived from the core primitives `mul` and `divmod`

`DetPrimitives.modpow` (modular exponentiation `aᵉ mod m`, §2.1) is a field of `DetPrimitives`,
and the witness `detPrimitives` realizes it as one oracle charge. This file shows that the field
is not an independent assumption: `DetPrimitives.modpowSqC` computes `aᵉ mod m` by
square-and-multiply, using only the two core primitives `mul` and `divmod` (plus free loop
control on the exponent: `rem % 2`, `rem / 2`), and `DetPrimitives.detB_modpowSqC` proves its cost,
`O(lg e · (lg m)²)` time and `O(lg e + lg m)` space, the §2.1 shape.

The state is `(acc, base, rem)`; one pass multiplies `acc` by `base` modulo `m` when the low bit
of `rem` is set, squares `base` modulo `m`, and halves `rem`. A pass is two modular products,
each one `mul` and one `divmod` (`modMulC`). The loop runs `lg e` passes, which exhausts `e`
(`e < 2 ^ lg e`). Time per pass is `≤ 10 C (lg m)²`; the space is the state (`≤ 2 lg m + lg e + 3`
bits) plus one pass (`≤ 4 C lg m`). The constant `C` is at least `2` (`two_le_C`), since the
result `1 * 1` of `mul 1 1` already needs `2` bits.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace DetPrimitives

variable (prim : DetPrimitives)

/-- Every `O(·)` of §2.1 has constant `C ≥ 2`: `mul 1 1` must fit its result (`2` bits) in
`C · max (ilg 1) (ilg 1) = C` cells. -/
theorem two_le_C : 2 ≤ prim.C := by
  have h := (prim.mul 1 1).fits
  simpa [Sized.bits, ilg, lg] using h

/-- `x · y mod M` by `mul` then `divmod` (the remainder). -/
noncomputable def modMulC (M : ℤ) (hM : M ≠ 0) (x y : ℤ) : Comp ℤ :=
  (prim.mul x y).run >>=ᶜ fun p => (prim.divmod p M hM).run >>=ᶜ fun qr => Comp.pure qr.2

theorem bits_le_of_lt {x : ℤ} {m : ℕ} (h0 : 0 ≤ x) (h : x < m) : Sized.bits x ≤ 2 * lg m := by
  show x.natAbs.size + 1 ≤ _
  have h1 : x.natAbs ≤ m := by omega
  have := (Nat.size_le_size h1).trans (le_max_right 1 m.size)
  have := one_le_lg m
  unfold lg at *
  omega

theorem ilg_le_of_lt {x : ℤ} {m : ℕ} (h0 : 0 ≤ x) (h : x < m) : ilg x ≤ lg m :=
  lg_mono (by omega)

/-- `x · y mod m` for residues `x, y ∈ [0, m)`: time `≤ 5 C (lg m)²`, space `≤ 3 C lg m`. -/
theorem detB_modMulC {x y : ℤ} {m : ℕ} (hm : 2 ≤ m) (hx0 : 0 ≤ x) (hx : x < m) (hy0 : 0 ≤ y)
    (hy : y < m) :
    Comp.DetB (prim.modMulC (m : ℤ) (by omega) x y) ((x * y) % (m : ℤ))
      (5 * prim.C * lg m ^ 2) (3 * prim.C * lg m) := by
  have hM : (m : ℤ) ≠ 0 := by omega
  have hxl := ilg_le_of_lt hx0 hx
  have hyl := ilg_le_of_lt hy0 hy
  have hMl : ilg (m : ℤ) = lg m := ilg_natCast m
  have hp : ilg (x * y) ≤ 2 * lg m := by
    have h1 : (x * y).natAbs ≤ m ^ 2 := by
      rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact (lg_mono h1).trans (lg_sq_le m)
  have hmax : max (ilg (x * y)) (ilg (m : ℤ)) ≤ 2 * lg m := by
    rw [hMl]; exact max_le hp (by have := one_le_lg m; omega)
  have h1 := (prim.mul x y).detB
  have h2 := (prim.divmod (x * y) (m : ℤ) hM).detB
  have hf1 := (prim.mul x y).fits
  have hf2 := (prim.divmod (x * y) (m : ℤ) hM).fits
  have hm1 : max (ilg x) (ilg y) ≤ lg m := max_le hxl hyl
  have hmulS : prim.C * max (ilg x) (ilg y) ≤ prim.C * lg m := Nat.mul_le_mul_left _ hm1
  have hdivS : prim.C * max (ilg (x * y)) (ilg (m : ℤ)) ≤ prim.C * (2 * lg m) :=
    Nat.mul_le_mul_left _ hmax
  have hdivT : prim.C * max (ilg (x * y)) (ilg (m : ℤ)) ^ 2 ≤ prim.C * (2 * lg m) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax 2)
  have h3 : Comp.DetB ((prim.divmod (x * y) (m : ℤ) hM).run >>=ᶜ fun qr => Comp.pure qr.2)
      ((x * y) % (m : ℤ)) (prim.C * (2 * lg m) ^ 2) (prim.C * (2 * lg m)) :=
    h2.bind_le (f := fun qr => Comp.pure qr.2) (Comp.detB_pure _) (by simpa using hdivT)
      (max_le hdivS (by simpa using hf2.trans hdivS))
  refine h1.bind_le (f := fun p => (prim.divmod p (m : ℤ) hM).run >>=ᶜ fun qr => Comp.pure qr.2)
    h3 ?_ ?_
  · have : prim.C * ilg x * ilg y ≤ prim.C * lg m * lg m := by
      rw [mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hxl hyl)
    nlinarith
  · refine max_le (by nlinarith) ?_
    have : Sized.bits (x * y) ≤ prim.C * lg m := hf1.trans hmulS
    nlinarith

/-- The residue update of one pass: the product `acc * base mod M` if the low bit of `rem` is
set, `acc` otherwise. -/
def accV (M : ℤ) (s : ℤ × ℤ × ℕ) : ℤ := if s.2.2 % 2 = 1 then (s.1 * s.2.1) % M else s.1

/-- One pass of square-and-multiply on `(acc, base, rem)`, as a pure value. -/
def modpowG (M : ℤ) (_ : Unit) (s : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ :=
  (accV M s, (s.2.1 * s.2.1) % M, s.2.2 / 2)

/-- One pass of square-and-multiply: `acc ← acc · base mod M` if `rem` is odd, then
`base ← base² mod M`, `rem ← rem / 2`. Only the residue arithmetic is a primitive; the parity
test and the halving of the loop counter `rem` are free control. -/
noncomputable def modpowStep (M : ℤ) (hM : M ≠ 0) (_ : Unit) (s : ℤ × ℤ × ℕ) :
    Comp (ℤ × ℤ × ℕ) :=
  (if s.2.2 % 2 = 1 then prim.modMulC M hM s.1 s.2.1 else Comp.pure s.1) >>=ᶜ fun acc' =>
  prim.modMulC M hM s.2.1 s.2.1 >>=ᶜ fun base' => Comp.pure (acc', base', s.2.2 / 2)

/-- `aᵉ mod m` by square-and-multiply: `lg e` passes of `modpowStep` from `(1, a, e)`, built from
`mul` and `divmod` only. -/
noncomputable def modpowSqC (a e m : ℕ) (hm : 2 ≤ m) (_ham : a < m) : Comp ℤ :=
  Comp.iterate (prim.modpowStep (m : ℤ) (by omega)) (List.replicate (lg e) ())
    (1, (a : ℤ), e) >>=ᶜ fun s => Comp.pure s.1

/-- The loop invariant after `k` passes. -/
def ModpowInv (a e m k : ℕ) (s : ℤ × ℤ × ℕ) : Prop :=
  s.2.2 = e / 2 ^ k ∧ (s.1 * s.2.1 ^ s.2.2) % (m : ℤ) = ((a : ℤ) ^ e) % (m : ℤ) ∧
    0 ≤ s.1 ∧ s.1 < m ∧ 0 ≤ s.2.1 ∧ s.2.1 < m

theorem modpowInv_step {a e m k : ℕ} (hm : 2 ≤ m) {s : ℤ × ℤ × ℕ} (h : ModpowInv a e m k s) :
    ModpowInv a e m (k + 1) (modpowG (m : ℤ) () s) := by
  obtain ⟨acc, base, rem⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  have hM : (0 : ℤ) < m := by omega
  have hb : (base * base) % (m : ℤ) ≡ base * base [ZMOD m] := Int.mod_modEq _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [modpowG]
    rw [h1, Nat.div_div_eq_div_mul, pow_succ]
  · simp only [modpowG, accV]
    have e2 : rem = 2 * (rem / 2) + rem % 2 := (Nat.div_add_mod' rem 2).symm ▸ by omega
    have hbp := hb.pow (rem / 2)
    split_ifs with hodd
    · have ha : (acc * base) % (m : ℤ) ≡ acc * base [ZMOD m] := Int.mod_modEq _ _
      have h7 := ha.mul hbp
      have h8 : acc * base * (base * base) ^ (rem / 2) = acc * base ^ rem := by
        conv_rhs => rw [e2, hodd, pow_succ, pow_mul]
        ring
      rw [h8] at h7
      exact h7.trans h2
    · have hev : rem % 2 = 0 := by omega
      have h7 := (Int.ModEq.refl acc).mul hbp
      have h8 : acc * (base * base) ^ (rem / 2) = acc * base ^ rem := by
        conv_rhs => rw [e2, hev, add_zero, pow_mul]
        ring
      rw [h8] at h7
      exact h7.trans h2
  · simp only [modpowG, accV]
    split_ifs
    · exact Int.emod_nonneg _ (by omega)
    · exact h3
  · simp only [modpowG, accV]
    split_ifs
    · exact Int.emod_lt_of_pos _ hM
    · exact h4
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hM

theorem modpowInv_foldl {a e m : ℕ} (hm : 2 ≤ m) :
    ∀ (n k : ℕ) (s : ℤ × ℤ × ℕ), ModpowInv a e m k s →
      ModpowInv a e m (k + n) ((List.replicate n ()).foldl (fun s x => modpowG (m : ℤ) x s) s)
  | 0, k, s, h => h
  | n + 1, k, s, h => by
    rw [List.replicate_succ, List.foldl_cons]
    have := modpowInv_foldl hm n (k + 1) _ (modpowInv_step hm h)
    rwa [Nat.add_right_comm] at this

theorem modpowInv_bits {a e m k : ℕ} (hm : 2 ≤ m) {s : ℤ × ℤ × ℕ} (h : ModpowInv a e m k s) :
    Sized.bits s ≤ 2 * lg m + lg e + 3 := by
  obtain ⟨acc, base, rem⟩ := s
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := h
  simp only at h1 h3 h4 h5 h6
  have a1 : acc.natAbs.size ≤ lg m :=
    (Nat.size_le_size (by omega : acc.natAbs ≤ m)).trans (le_max_right 1 m.size)
  have a2 : base.natAbs.size ≤ lg m :=
    (Nat.size_le_size (by omega : base.natAbs ≤ m)).trans (le_max_right 1 m.size)
  have a3 : rem.size ≤ lg e :=
    ((Nat.size_le_size (h1 ▸ Nat.div_le_self e _)).trans (le_max_right 1 e.size))
  have a4 := one_le_lg m
  show (acc.natAbs.size + 1) + ((base.natAbs.size + 1) + (rem.size + 1)) ≤ _
  omega

theorem detB_modpowStep {a e m k : ℕ} (hm : 2 ≤ m) {s : ℤ × ℤ × ℕ} (h : ModpowInv a e m k s) :
    Comp.DetB (prim.modpowStep (m : ℤ) (by omega) () s) (modpowG (m : ℤ) () s)
      (10 * prim.C * lg m ^ 2) (4 * prim.C * lg m) := by
  obtain ⟨acc, base, rem⟩ := s
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := h
  simp only at h1 h3 h4 h5 h6
  have hC := prim.two_le_C
  have hL := one_le_lg m
  have hCL : 2 * lg m ≤ prim.C * lg m := Nat.mul_le_mul_right _ hC
  have hacc : Comp.DetB (if rem % 2 = 1 then prim.modMulC (m : ℤ) (by omega) acc base
      else Comp.pure acc) (accV (m : ℤ) (acc, base, rem)) (5 * prim.C * lg m ^ 2)
      (3 * prim.C * lg m) := by
    simp only [accV]
    split_ifs
    · exact prim.detB_modMulC hm h3 h4 h5 h6
    · exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  have hbase := prim.detB_modMulC hm h5 h6 h5 h6
  have hbits1 := bits_le_of_lt (Int.emod_nonneg (base * base) (by omega : (m : ℤ) ≠ 0))
    (Int.emod_lt_of_pos (base * base) (by omega : (0 : ℤ) < m))
  have hbits2 : Sized.bits (accV (m : ℤ) (acc, base, rem)) ≤ 2 * lg m := by
    simp only [accV]
    split_ifs
    · exact bits_le_of_lt (Int.emod_nonneg _ (by omega : (m : ℤ) ≠ 0))
        (Int.emod_lt_of_pos _ (by omega : (0 : ℤ) < m))
    · exact bits_le_of_lt h3 h4
  have hin : Comp.DetB (prim.modMulC (m : ℤ) (by omega) base base >>=ᶜ fun base' =>
      Comp.pure (accV (m : ℤ) (acc, base, rem), base', rem / 2))
      (modpowG (m : ℤ) () (acc, base, rem)) (5 * prim.C * lg m ^ 2) (3 * prim.C * lg m) :=
    hbase.bind_le (f := fun base' => Comp.pure (accV (m : ℤ) (acc, base, rem), base', rem / 2))
      (Comp.detB_pure _) (by simp)
      (max_le le_rfl (by simp only [add_zero]; nlinarith [hbits1, hCL]))
  refine hacc.bind_le (f := fun acc' => prim.modMulC (m : ℤ) (by omega) base base >>=ᶜ
    fun base' => Comp.pure (acc', base', rem / 2)) hin (by nlinarith) ?_
  refine max_le (by nlinarith) ?_
  nlinarith

theorem detB_modpowSqC (a e m : ℕ) (hm : 2 ≤ m) (ham : a < m) :
    Comp.DetB (prim.modpowSqC a e m hm ham) (((a ^ e % m : ℕ) : ℤ))
      (10 * prim.C * lg e * lg m ^ 2) (7 * prim.C * (lg e + lg m)) := by
  have hC := prim.two_le_C
  have hL := one_le_lg m
  have hE := one_le_lg e
  have hCL : 2 * lg m ≤ prim.C * lg m := Nat.mul_le_mul_right _ hC
  have hCE : lg e ≤ prim.C * lg e := Nat.le_mul_of_pos_left _ (by omega)
  have hS : ∀ s : ℤ × ℤ × ℕ, ∀ k, ModpowInv a e m k s →
      Sized.bits s + 4 * prim.C * lg m ≤ 7 * prim.C * (lg e + lg m) := by
    intro s k hs
    have := modpowInv_bits hm hs
    nlinarith
  have hinit : ModpowInv a e m 0 (1, (a : ℤ), e) :=
    ⟨by simp, by simp, by norm_num, by show (1 : ℤ) < m; omega, by show (0 : ℤ) ≤ a; omega,
      by show (a : ℤ) < m; exact_mod_cast ham⟩
  have hit := Comp.DetB.iterate (step := prim.modpowStep (m : ℤ) (by omega))
    (modpowG (m : ℤ)) (ModpowInv a e m) (lg e) (10 * prim.C * lg m ^ 2)
    (7 * prim.C * (lg e + lg m))
    (fun k x s _ hI => ⟨modpowInv_step hm hI, 4 * prim.C * lg m, detB_modpowStep prim hm hI,
      hS s k hI⟩)
    (List.replicate (lg e) ()) 0 (1, (a : ℤ), e) (by simp)
    hinit
  have hfin := modpowInv_foldl (a := a) (e := e) hm (lg e) 0 (1, (a : ℤ), e)
    hinit
  set v := (List.replicate (lg e) ()).foldl (fun s x => modpowG (m : ℤ) x s) (1, (a : ℤ), e)
    with hv
  have hfin' := hfin
  obtain ⟨hr, hmod, hv0, hv1, -, -⟩ := hfin
  have hr0 : v.2.2 = 0 := by
    rw [hr, zero_add]
    apply Nat.div_eq_of_lt
    calc e < 2 ^ e.size := Nat.lt_size_self e
      _ ≤ 2 ^ lg e := Nat.pow_le_pow_right (by norm_num) (le_max_right 1 e.size)
  rw [hr0, pow_zero, mul_one] at hmod
  have hval : v.1 = ((a ^ e % m : ℕ) : ℤ) := by
    have : v.1 = v.1 % (m : ℤ) := (Int.emod_eq_of_lt hv0 hv1).symm
    rw [this, hmod]
    push_cast
    rfl
  have hfin2 : Comp.DetB (Comp.iterate (prim.modpowStep (m : ℤ) (by omega))
      (List.replicate (lg e) ()) (1, (a : ℤ), e) >>=ᶜ fun s => Comp.pure s.1) v.1
      (lg e * (10 * prim.C * lg m ^ 2)) (7 * prim.C * (lg e + lg m)) := by
    refine hit.bind_le (f := fun s => Comp.pure s.1) (Comp.detB_pure _)
      (t := lg e * (10 * prim.C * lg m ^ 2)) (by simp) ?_
    refine max_le le_rfl ?_
    have := modpowInv_bits hm hfin'
    nlinarith
  exact (hfin2.of_eq hval).mono (le_of_eq (by ring)) le_rfl

end DetPrimitives

end IntegerFactorization
