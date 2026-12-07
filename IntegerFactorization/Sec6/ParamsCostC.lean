module

public import IntegerFactorization.Sec6.ParamBase
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The cost of `paramsCoreC` (Lemma 2.8's `(ln N)^{O(1)}`, PDF p. 13)

`Primitives.paramsCoreC N` (Sec6/ParamBase.lean) computes the whole record `Params.ofN N` from
the §2.1 primitives. This file bounds its cost for `N₂ = N` above the threshold of Lemma 2.8 and
below `2^E`, with the one operand exponent `BE E = 2^{22} E³` of `Sec6/ParamBComp.lean`.

Every piece is bounded by the same coarse budget (`Tp`, `Sp`, `Bp`): time `2^{62} (C E⁸)`,
space `2^{30} ((C+1) E³)`, and the bits of the value it returns at most `2^{24} E³`
(`PB`). The telescope over the pieces is `DetB.bind_bits`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp LapCost
open Real FixedPoint ParamsVal

namespace ParamB

/-- `N` above `N_alg = 2^{10000}` and below `2^E` forces `E > 10000`. -/
theorem big_E {N E : ℕ} (h : BOK N E) : 10000 < E := by
  have h1 : (2 : ℕ) ^ 10000 < 2 ^ E := lt_trans h.hN h.hNE
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1

/-- A polynomial of degree `≤ 3` in `E ≥ 10^4` with small coefficients is below `BE E`. -/
theorem lt_BE_big {E X a b c d : ℕ} (hE : 10000 ≤ E)
    (hX : X ≤ a * E ^ 3 + b * E ^ 2 + c * E + d)
    (hs : 10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d < 10 ^ 12 * 2 ^ 22) : X < BE E := by
  have h2 : 10 ^ 4 * E ^ 2 ≤ E ^ 3 := by
    calc 10 ^ 4 * E ^ 2 ≤ E * E ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = E ^ 3 := by ring
  have h1 : 10 ^ 8 * E ≤ E ^ 3 := by
    have : 10 ^ 8 ≤ E ^ 2 := by nlinarith
    calc 10 ^ 8 * E ≤ E ^ 2 * E := Nat.mul_le_mul_right _ this
      _ = E ^ 3 := by ring
  have h0 : 10 ^ 12 ≤ E ^ 3 := by
    have : 10 ^ 12 ≤ E ^ 2 * E ^ 2 := by nlinarith
    nlinarith
  have hb : 10 ^ 8 * b * E ^ 2 * 10 ^ 4 ≤ 10 ^ 8 * b * E ^ 3 := by
    have := Nat.mul_le_mul_left (10 ^ 8 * b) h2
    nlinarith
  have hc : 10 ^ 4 * c * E * 10 ^ 8 ≤ 10 ^ 4 * c * E ^ 3 := by
    have := Nat.mul_le_mul_left (10 ^ 4 * c) h1
    nlinarith
  have hd : d * 10 ^ 12 ≤ d * E ^ 3 := Nat.mul_le_mul_left d h0
  have hlt : (10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d) * E ^ 3
      < 10 ^ 12 * 2 ^ 22 * E ^ 3 := mul_lt_mul_of_pos_right hs (by positivity)
  have hX12 : 10 ^ 12 * X ≤ (10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d) * E ^ 3 := by
    calc 10 ^ 12 * X ≤ 10 ^ 12 * (a * E ^ 3 + b * E ^ 2 + c * E + d) :=
          Nat.mul_le_mul_left _ hX
      _ = 10 ^ 12 * a * E ^ 3 + 10 ^ 8 * b * E ^ 2 * 10 ^ 4 + 10 ^ 4 * c * E * 10 ^ 8
          + d * 10 ^ 12 := by ring
      _ ≤ 10 ^ 12 * a * E ^ 3 + 10 ^ 8 * b * E ^ 3 + 10 ^ 4 * c * E ^ 3 + d * E ^ 3 := by omega
      _ = _ := by ring
  have : 10 ^ 12 * X < 10 ^ 12 * BE E := by
    unfold BE
    calc 10 ^ 12 * X < 10 ^ 12 * 2 ^ 22 * E ^ 3 := lt_of_le_of_lt hX12 hlt
      _ = 10 ^ 12 * (2 ^ 22 * E ^ 3) := by ring
  exact lt_of_mul_lt_mul_left this (by positivity)

end ParamB

namespace Primitives

variable (prim : Primitives)

open ParamB

/-- The time budget of one exponential series (a building block of a piece). -/
def Tq (E : ℕ) : ℕ := 2 ^ 62 * (prim.C * E ^ 8)

/-- The space budget of one exponential series. -/
def Sq (E : ℕ) : ℕ := 2 ^ 29 * ((prim.C + 1) * E ^ 3)

/-- The time budget of one piece (at most four series). -/
def Tp (E : ℕ) : ℕ := 2 ^ 64 * (prim.C * E ^ 8)

/-- The space budget of one piece. -/
def Sp (E : ℕ) : ℕ := 2 ^ 31 * ((prim.C + 1) * E ^ 3)

theorem Tq_le_Tp (E : ℕ) : 4 * prim.Tq E ≤ prim.Tp E := by unfold Tq Tp; omega

theorem Sq_le_Sp (E : ℕ) : 4 * prim.Sq E ≤ prim.Sp E := by unfold Sq Sp; omega

/-- The bit budget of one value a piece returns. -/
def Bp (E : ℕ) : ℕ := 2 ^ 24 * E ^ 3

/-- **One piece within budget**: `c` returns `v` within `Tp` time and `Sp` space, and `v` has at
most `Bp` bits (so the later pieces may hold it). -/
def PB {α : Type} [Sized α] (E : ℕ) (c : Comp α) (v : α) : Prop :=
  DetB c v (prim.Tp E) (prim.Sp E) ∧ Sized.bits v ≤ Bp E

theorem PB.bind {α β : Type} [Sized α] {E : ℕ} {c : Comp α} {f : α → Comp β} {v : α} {w : β}
    {t s : ℕ} (hc : prim.PB E c v) (hf : DetB (f v) w t s) :
    DetB (c >>=ᶜ f) w (prim.Tp E + t) (max (prim.Sp E) (Bp E + s)) :=
  hc.1.bind_bits hc.2 hf

/-- The value of a piece is determined by its output. -/
theorem PB.of_out {α : Type} [Sized α] {E : ℕ} {c : Comp α} {v w : α} (h : prim.PB E c v)
    (hw : ∀ ω, c.out ω = some w) : prim.PB E c w := by
  have hvw : v = w :=
    Option.some.inj ((h.1.out fun _ => false).symm.trans (hw fun _ => false))
  subst hvw; exact h

theorem PB.of_ex {α : Type} [Sized α] {E : ℕ} {c : Comp α} {w : α}
    (h : ∃ v, prim.PB E c v) (hw : ∀ ω, c.out ω = some w) : prim.PB E c w :=
  h.elim fun _ hv => hv.of_out prim hw

theorem BE_sq (E : ℕ) : BE E ^ 2 = 2 ^ 44 * E ^ 6 := by unfold BE; ring

/-- `x` primitive charges of `C (BE E)²` fit the series budget when `x ≤ 2^{18} E²`. -/
theorem unitTq {x E : ℕ} (hE : 1 ≤ E) (hx : x ≤ 2 ^ 18 * E ^ 2) :
    x * (prim.C * BE E ^ 2) ≤ prim.Tq E := by
  rw [BE_sq]
  unfold Tq
  calc x * (prim.C * (2 ^ 44 * E ^ 6)) ≤ 2 ^ 18 * E ^ 2 * (prim.C * (2 ^ 44 * E ^ 6)) :=
        Nat.mul_le_mul_right _ hx
    _ = 2 ^ 62 * (prim.C * E ^ 8) := by ring

theorem unitT {x E : ℕ} (hE : 1 ≤ E) (hx : x ≤ 2 ^ 18 * E ^ 2) :
    x * (prim.C * BE E ^ 2) ≤ prim.Tp E := by
  have := prim.unitTq hE hx
  have := prim.Tq_le_Tp E
  omega

/-- The same for charges at a smaller exponent `X ≤ BE E`. -/
theorem unitT' {x X E : ℕ} (hE : 1 ≤ E) (hX : X ≤ BE E) (hx : x ≤ 2 ^ 18 * E ^ 2) :
    x * (prim.C * X ^ 2) ≤ prim.Tp E :=
  le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 2)))
    (prim.unitT hE hx)

/-- `a (X + 1) + C X` cells fit the series space budget for `a ≤ 2^6`, `X ≤ BE E`. -/
theorem unitSq {a X E : ℕ} (hE : 1 ≤ E) (hX : X ≤ BE E) (ha : a ≤ 2 ^ 6) :
    a * (X + 1) + prim.C * X ≤ prim.Sq E := by
  have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  have hB : BE E = 2 ^ 22 * E ^ 3 := rfl
  unfold Sq
  have h1 : a * (X + 1) ≤ 2 ^ 6 * (2 ^ 22 * E ^ 3 + E ^ 3) :=
    Nat.mul_le_mul ha (by rw [hB] at hX; omega)
  have h2 : prim.C * X ≤ prim.C * (2 ^ 22 * E ^ 3) :=
    Nat.mul_le_mul_left _ (by rw [hB] at hX; exact hX)
  nlinarith [h1, h2, Nat.zero_le (prim.C * E ^ 3)]

theorem unitS {a X E : ℕ} (hE : 1 ≤ E) (hX : X ≤ BE E) (ha : a ≤ 2 ^ 6) :
    a * (X + 1) + prim.C * X ≤ prim.Sp E := by
  have := prim.unitSq (a := a) hE hX ha
  have := prim.Sq_le_Sp E
  omega

theorem bits_le_Bp {z : ℤ} {E : ℕ} (hE : 1 ≤ E) (h : z.natAbs < 2 ^ BE E) :
    Sized.bits z ≤ Bp E := by
  have := LapCost.bits_int_le h
  have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  unfold Bp BE at *
  omega

/-- A multiplication of two operands below `2^{BE E}` with product below `2^{BE E}`. -/
theorem pb_mul {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ BE E)
    (hb : b.natAbs < 2 ^ BE E) (hab : (a * b).natAbs < 2 ^ BE E) :
    prim.PB E (prim.mul a b).run (a * b) := by
  have hX1 : 1 ≤ BE E := by unfold BE; have := Nat.one_le_pow 3 E hE; omega
  refine ⟨(prim.detB_mul hX1 ha hb).mono ?_ ?_, bits_le_Bp hE hab⟩
  · simpa using prim.unitT (x := 1) hE (by nlinarith [Nat.one_le_pow 2 E hE])
  · simpa using prim.unitS (a := 0) (X := BE E) hE le_rfl (by norm_num)

theorem pb_add {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ BE E)
    (hb : b.natAbs < 2 ^ BE E) (hab : (a + b).natAbs < 2 ^ BE E) :
    prim.PB E (prim.add a b).run (a + b) := by
  have hX1 : 1 ≤ BE E := by unfold BE; have := Nat.one_le_pow 3 E hE; omega
  refine ⟨(prim.detB_add hX1 ha hb).mono ?_ ?_, bits_le_Bp hE hab⟩
  · simpa using prim.unitT (x := 1) hE (by nlinarith [Nat.one_le_pow 2 E hE])
  · simpa using prim.unitS (a := 0) (X := BE E) hE le_rfl (by norm_num)

/-- `divmod` of `a` by `b ≠ 0`, both below `2^{BE E}`. -/
theorem pb_divmod {a b : ℤ} (hb0 : b ≠ 0) {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ BE E)
    (hb : b.natAbs < 2 ^ BE E) :
    prim.PB E (prim.divmod a b hb0).run (a / b, a % b) := by
  have hX1 : 1 ≤ BE E := by unfold BE; have := Nat.one_le_pow 3 E hE; omega
  refine ⟨(prim.detB_divmod hb0 hX1 ha hb).mono ?_ ?_, ?_⟩
  · simpa using prim.unitT (x := 1) hE (by nlinarith [Nat.one_le_pow 2 E hE])
  · simpa using prim.unitS (a := 0) (X := BE E) hE le_rfl (by norm_num)
  · have := LapCost.bits_ediv_emod_le ha hb
    have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
    unfold Bp BE at *
    omega

theorem pb_pow2C {k E : ℕ} (hE : 1 ≤ E) (hk : k ≤ 2 ^ 14 * E ^ 2) :
    prim.PB E (prim.pow2C k) ((2 : ℤ) ^ k) := by
  have h2 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE (by norm_num)
  have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  have hkB : k + 2 ≤ BE E := by unfold BE; nlinarith
  refine ⟨(prim.detB_pow2C k (E := BE E) hkB).mono ?_ ?_, ?_⟩
  · exact prim.unitT (x := k) hE (by nlinarith)
  · exact prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num) |> fun h => by
      have := h; omega
  · have : ((2 : ℤ) ^ k).natAbs < 2 ^ BE E := by
      rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact bits_le_Bp hE this

end Primitives

/-! ### Sharp size bounds of the base quantities -/

namespace ParamB

/-- The cube-root search returns at most `2^{31} K` when the radicand is below `2^{3P+3} K³`. -/
theorem cuberoot_le {A : ℤ} {P K : ℕ} (hP : 30 ≤ P) (hA : A ≤ 2 ^ (3 * P + 3) * (K : ℤ) ^ 3) :
    rootFloor 3 (A / 2 ^ (3 * P - 90)).toNat ≤ 2 ^ 31 * K := by
  have hD : (0 : ℤ) < 2 ^ (3 * P - 90) := by positivity
  have he : (2 : ℤ) ^ (3 * P + 3) = 2 ^ 93 * 2 ^ (3 * P - 90) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : A / 2 ^ (3 * P - 90) ≤ 2 ^ 93 * (K : ℤ) ^ 3 := by
    have hkey : A ≤ 2 ^ 93 * (K : ℤ) ^ 3 * 2 ^ (3 * P - 90) := by
      rw [show (2 : ℤ) ^ 93 * (K : ℤ) ^ 3 * 2 ^ (3 * P - 90)
        = 2 ^ (3 * P + 3) * (K : ℤ) ^ 3 by rw [he]; ring]
      exact hA
    calc A / 2 ^ (3 * P - 90)
        ≤ (2 ^ 93 * (K : ℤ) ^ 3 * 2 ^ (3 * P - 90)) / 2 ^ (3 * P - 90) :=
          Int.ediv_le_ediv hD hkey
      _ = 2 ^ 93 * (K : ℤ) ^ 3 := Int.mul_ediv_cancel _ (by positivity)
  have hnat : (A / 2 ^ (3 * P - 90)).toNat ≤ 2 ^ 93 * K ^ 3 := by
    rw [Int.toNat_le]
    push_cast
    exact hdiv
  obtain ⟨hc1, -⟩ := rootFloor_spec (k := 3) (by norm_num) ((A / 2 ^ (3 * P - 90)).toNat)
  have hcube : rootFloor 3 (A / 2 ^ (3 * P - 90)).toNat ^ 3 ≤ 2 ^ 93 * K ^ 3 := le_trans hc1 hnat
  have heq : (2 ^ 31 * K) ^ 3 = 2 ^ 93 * K ^ 3 := by ring
  by_contra hcon
  push_neg at hcon
  have hlt := Nat.pow_lt_pow_left hcon (n := 3) (by omega)
  omega

theorem rt23_le {N E : ℕ} (h : BOK N E) : rt23 N ≤ 2 ^ 31 * (3 * E + 7) := by
  have h1 := cuberoot_le (P := P0 N) (by have := P0_ge N; omega) (Anum23_le h)
  have := m_le h
  have := m2_le h
  exact le_trans h1 (Nat.mul_le_mul le_rfl (by omega))

/-- `L̂₁` numerator: at most `2^{31} (E + 3)`. -/
theorem L1num_le {N E : ℕ} (h : BOK N E) : L1num N ≤ 2 ^ 31 * ((E : ℤ) + 3) := by
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (P0 N - 30) := by positivity
  have hR := R1_le_pow h
  have hm := m_le h
  have hsplit : (2 : ℤ) ^ (P0 N + 1) = 2 ^ 31 * 2 ^ (P0 N - 30) := by
    rw [← pow_add]; congr 1; omega
  have hhalf : (2 : ℤ) ^ (P0 N - 30 - 1) ≤ 2 ^ (P0 N - 30) := two_pow_le (by omega)
  have hmE : (((log2Floor N 1 : ℕ) : ℤ)) ≤ E := by exact_mod_cast hm
  have hkey : R1 N + 2 ^ (P0 N - 30 - 1) ≤ (2 ^ 31 * ((E : ℤ) + 3)) * 2 ^ (P0 N - 30) := by
    rw [hsplit] at hR
    have h1 : 2 ^ 31 * 2 ^ (P0 N - 30) * (((log2Floor N 1 : ℕ) : ℤ) + 2)
        ≤ 2 ^ 31 * 2 ^ (P0 N - 30) * ((E : ℤ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [hR, hhalf, h1, hD]
  unfold L1num
  exact (Int.ediv_le_iff_le_mul hD).2 (by nlinarith [hkey])

theorem rtL1q_le {N E : ℕ} (h : BOK N E) : rtL1q N ≤ 2 ^ 31 * (E + 3) := by
  have hL := L1num_le h
  have hL0 := L1num_nonneg N
  obtain ⟨hc1, -⟩ := rootFloor_spec (k := 4) (by norm_num) ((L1sc N / 2 ^ (120 - 30 * 4)).toNat)
  rw [show 120 - 30 * 4 = 0 from rfl, pow_zero, Int.ediv_one] at hc1
  have hsc : L1sc N ≤ 2 ^ 90 * (2 ^ 31 * ((E : ℤ) + 3)) := by
    unfold L1sc; nlinarith [hL]
  have hnat : (L1sc N).toNat ≤ 2 ^ 90 * (2 ^ 31 * (E + 3)) := by
    rw [Int.toNat_le]; push_cast; exact hsc
  unfold rtL1q
  rw [show 120 - 30 * 4 = 0 from rfl, pow_zero, Int.ediv_one]
  set r := rootFloor 4 (L1sc N).toNat with hr
  have h4 : r ^ 4 ≤ 2 ^ 90 * (2 ^ 31 * (E + 3)) := le_trans hc1 hnat
  by_contra hcon
  push_neg at hcon
  have hlt := Nat.pow_lt_pow_left hcon (n := 4) (by omega)
  have hE3 : E + 3 ≤ (E + 3) ^ 4 := Nat.le_self_pow (by omega) _
  have : (2 ^ 31 * (E + 3)) ^ 4 = 2 ^ 124 * (E + 3) ^ 4 := by ring
  have h5 : 2 ^ 90 * (2 ^ 31 * (E + 3)) = 2 ^ 121 * (E + 3) := by ring
  nlinarith [Nat.zero_le (E + 3)]

/-- `Υ̂`'s numerator is at most the quotient it is the cube root of. -/
theorem rtU_le {N E : ℕ} (h : BOK N E) : rtU N < 2 ^ (lg N + 92) := by
  have hq := qUps_lt h
  have hq0 := qUps_nonneg N
  obtain ⟨hc1, -⟩ := rootFloor_spec (k := 3) (by norm_num) ((qUps N / 2 ^ (90 - 30 * 3)).toNat)
  rw [show 90 - 30 * 3 = 0 from rfl, pow_zero, Int.ediv_one] at hc1
  have hnat : (qUps N).toNat < 2 ^ (lg N + 92) := by
    have hq' : qUps N < ((2 ^ (lg N + 92) : ℕ) : ℤ) := by push_cast; exact hq
    exact (Int.toNat_lt hq0).2 hq'
  unfold rtU
  rw [show 90 - 30 * 3 = 0 from rfl, pow_zero, Int.ediv_one]
  set r := rootFloor 3 (qUps N).toNat
  have : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
  omega

theorem L2num_le_E {N E : ℕ} (h : BOK N E) : L2num N ≤ 2 ^ 31 * (2 * (E : ℤ) + 5) := by
  have h1 := L2num_le_m2 h
  have h2 := m2_le h
  have : (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ)) ≤ 2 * (E : ℤ) + 3 := by exact_mod_cast h2
  nlinarith

theorem Plog_le_E {N E : ℕ} (h : BOK N E) : Plog N ≤ 1000 * E ^ 2 := by
  have h1 := Plog_le h
  have hE := big_E h
  nlinarith

end ParamB

/-! ### The exponential series within budget -/

namespace ParamB

/-- The exponent at which the series operands are kept (half of `BE E`). -/
def EX (E : ℕ) : ℕ := 2 ^ 21 * E ^ 3

theorem EX_le_BE (E : ℕ) : EX E ≤ BE E := by unfold EX BE; omega

theorem lt_EX_big {E X a b c d : ℕ} (hE : 10000 ≤ E)
    (hX : X ≤ a * E ^ 3 + b * E ^ 2 + c * E + d)
    (hs : 10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d < 10 ^ 12 * 2 ^ 21) : X < EX E := by
  have h2 : 10 ^ 4 * E ^ 2 ≤ E ^ 3 := by
    calc 10 ^ 4 * E ^ 2 ≤ E * E ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = E ^ 3 := by ring
  have h1 : 10 ^ 8 * E ≤ E ^ 3 := by
    have : 10 ^ 8 ≤ E ^ 2 := by nlinarith
    calc 10 ^ 8 * E ≤ E ^ 2 * E := Nat.mul_le_mul_right _ this
      _ = E ^ 3 := by ring
  have h0 : 10 ^ 12 ≤ E ^ 3 := by
    have : 10 ^ 12 ≤ E ^ 2 * E ^ 2 := by nlinarith
    nlinarith
  have hb : 10 ^ 8 * b * E ^ 2 * 10 ^ 4 ≤ 10 ^ 8 * b * E ^ 3 := by
    have := Nat.mul_le_mul_left (10 ^ 8 * b) h2
    nlinarith
  have hc : 10 ^ 4 * c * E * 10 ^ 8 ≤ 10 ^ 4 * c * E ^ 3 := by
    have := Nat.mul_le_mul_left (10 ^ 4 * c) h1
    nlinarith
  have hd : d * 10 ^ 12 ≤ d * E ^ 3 := Nat.mul_le_mul_left d h0
  have hlt : (10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d) * E ^ 3
      < 10 ^ 12 * 2 ^ 21 * E ^ 3 := mul_lt_mul_of_pos_right hs (by positivity)
  have hX12 : 10 ^ 12 * X ≤ (10 ^ 12 * a + 10 ^ 8 * b + 10 ^ 4 * c + d) * E ^ 3 := by
    calc 10 ^ 12 * X ≤ 10 ^ 12 * (a * E ^ 3 + b * E ^ 2 + c * E + d) :=
          Nat.mul_le_mul_left _ hX
      _ = 10 ^ 12 * a * E ^ 3 + 10 ^ 8 * b * E ^ 2 * 10 ^ 4 + 10 ^ 4 * c * E * 10 ^ 8
          + d * 10 ^ 12 := by ring
      _ ≤ 10 ^ 12 * a * E ^ 3 + 10 ^ 8 * b * E ^ 3 + 10 ^ 4 * c * E ^ 3 + d * E ^ 3 := by omega
      _ = _ := by ring
  have : 10 ^ 12 * X < 10 ^ 12 * EX E := by
    unfold EX
    calc 10 ^ 12 * X < 10 ^ 12 * 2 ^ 21 * E ^ 3 := lt_of_le_of_lt hX12 hlt
      _ = 10 ^ 12 * (2 ^ 21 * E ^ 3) := by ring
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- **The operand bound of every `expCeilC`/`expSumC` of the parameter record**: precision
`P_log ≤ 1000 E²`, `m ≤ 8000 E²` terms to start contracting, numerator below `2^{3E+80}` and
denominator at most `2^{60}`: every operand of the series stays below `2^{EX E}`. -/
theorem expBound_gen {Pl m c d E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hm : m ≤ 8000 * E ^ 2) (hd1 : 1 ≤ d) (hdb : d + 1 ≤ 2 ^ 61)
    (hcb : c + 1 ≤ 2 ^ (3 * E + 80)) :
    Primitives.ExpBound (2 * Pl + m + 8) c d (m + (2 * Pl + m + 8) + 2) (EX E) := by
  have hE1 : 1 ≤ E := by omega
  have hE2 : E ≤ E ^ 2 := Nat.le_self_pow (by omega) E
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hEsq : E ^ 2 ≤ 2 ^ (2 * E) := by
    calc E ^ 2 ≤ (2 ^ E) ^ 2 := Nat.pow_le_pow_left (le_two_pow E) 2
      _ = 2 ^ (2 * E) := by rw [← pow_mul, Nat.mul_comm]
  set W := 2 * Pl + m + 8 with hW
  set n := m + W + 2 with hn
  have hWb : W ≤ 10008 * E ^ 2 := by rw [hW]; nlinarith
  have hnb : n ≤ 20000 * E ^ 2 := by rw [hn]; nlinarith
  have hnb2 : n ≤ 2 ^ (2 * E + 15) := by
    calc n ≤ 20000 * E ^ 2 := hnb
      _ ≤ 2 ^ 15 * 2 ^ (2 * E) := Nat.mul_le_mul (by norm_num) hEsq
      _ = 2 ^ (2 * E + 15) := by rw [← pow_add]; congr 1; omega
  have hd2 : d < 2 ^ 61 := by omega
  have hc2 : c < 2 ^ (3 * E + 80) := by omega
  refine { hd := hd1, hW := ?_, cE := ?_, dE := ?_, num := ?_, den := ?_ }
  · have := lt_EX_big hE (X := W + 2) (a := 0) (b := 10010) (c := 0) (d := 0) (by nlinarith)
      (by norm_num)
    omega
  · refine lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold EX; nlinarith
  · refine lt_of_lt_of_le hd2 (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold EX; nlinarith
  · refine mul_lt_two_pow₃ (a := 2 ^ W) (x := W) le_rfl
      (pow_le_two_pow (x := 3 * E + 80) hcb n) (le_two_pow (n + 1)) ?_
    refine lt_EX_big hE (a := 60000) (b := 1700000) (c := 0) (d := 10) ?_ (by norm_num)
    have hmul : (3 * E + 80) * n ≤ (3 * E + 80) * (20000 * E ^ 2) := Nat.mul_le_mul le_rfl hnb
    have he : (3 * E + 80) * (20000 * E ^ 2) = 60000 * E ^ 3 + 1600000 * E ^ 2 := by ring
    omega
  · refine mul_lt_two_pow₃ (pow_le_two_pow (x := 61) hdb n) (y := (2 * E + 15) * n) ?_
      (le_two_pow (n + 1)) ?_
    · calc n.factorial ≤ n ^ n := Nat.factorial_le_pow _
        _ ≤ 2 ^ ((2 * E + 15) * n) := pow_le_two_pow hnb2 n
    · refine lt_EX_big hE (a := 40000) (b := 1600000) (c := 0) (d := 10) ?_ (by norm_num)
      have hmul : (2 * E + 77) * n ≤ (2 * E + 77) * (20000 * E ^ 2) := Nat.mul_le_mul le_rfl hnb
      have he : (2 * E + 77) * (20000 * E ^ 2) = 40000 * E ^ 3 + 1540000 * E ^ 2 := by ring
      have hsplit : 61 * n + (2 * E + 15) * n + (n + 1) = (2 * E + 77) * n + 1 := by ring
      rw [hsplit]
      linarith [hmul, he, Nat.zero_le (E ^ 2)]

end ParamB

/-! ### `paramExpC` within budget -/

namespace Primitives

variable (prim : Primitives)

open ParamB

theorem natAbs_lt_BE_of_lt {z : ℤ} {k E : ℕ} (hE : 1 ≤ E) (h0 : 0 ≤ z) (hz : z < 2 ^ k)
    (hk : k ≤ BE E) : z.natAbs < 2 ^ BE E :=
  natAbs_lt_of_nonneg h0 (lt_of_lt_of_le hz (two_pow_le hk))

theorem unitS_le {a X E : ℕ} (hE : 1 ≤ E) (hX : X ≤ BE E) (ha : a ≤ 2 ^ 6) {s : ℕ}
    (hs : s ≤ a * (X + 1) + prim.C * X) : s ≤ prim.Sp E :=
  le_trans hs (prim.unitS hE hX ha)

/-- `⌈S/2^W⌉` of a natural `S < 2^k` is a natural below `2^k`. -/
theorem ceilDiv_nonneg (S W : ℕ) : 0 ≤ -((-(S : ℤ)) / 2 ^ W) := by
  have := (negDiv_bounds (p := (S : ℤ)) (by positivity) (D := 2 ^ W) (by positivity)).2
  omega

theorem ceilDiv_le (S W : ℕ) : -((-(S : ℤ)) / 2 ^ W) ≤ S := by
  have := (negDiv_bounds (p := (S : ℤ)) (by positivity) (D := 2 ^ W) (by positivity)).1
  omega

theorem ceilDiv_natAbs_lt {S W k : ℕ} (h : S < 2 ^ k) :
    (-((-(S : ℤ)) / 2 ^ W)).natAbs < 2 ^ k := by
  have h0 := ceilDiv_nonneg S W
  have h1 := ceilDiv_le S W
  omega

theorem ceilDiv_toNat_lt {S W k : ℕ} (h : S < 2 ^ k) :
    (-((-(S : ℤ)) / 2 ^ W)).toNat < 2 ^ k := by
  have h0 := ceilDiv_nonneg S W
  have h1 := ceilDiv_le S W
  omega

theorem bits_nat_le_Bp {v E : ℕ} (hE : 1 ≤ E) (h : v < 2 ^ EX E) : Sized.bits v ≤ Bp E := by
  have h1 : v.size ≤ EX E := Nat.size_le.2 h
  have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  show v.size + 1 ≤ Bp E
  unfold EX at h1
  unfold Bp
  omega

theorem pb_paramExpC {Pl : ℕ} {c d : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hc0 : 0 ≤ c) (hd0 : 0 < d) (hcb : c + 1 ≤ 2 ^ (3 * E + 80)) (hdb : d + 1 ≤ 2 ^ 61)
    (hm : 2 * c ≤ 8000 * (E : ℤ) ^ 2 * d) :
    ∃ v, DetB (prim.paramExpC Pl c d) v (prim.Tq E) (prim.Sq E) ∧ v < 2 ^ EX E := by
  lift c to ℕ using hc0
  lift d to ℕ using hd0.le
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have h61 : 61 ≤ BE E := by unfold BE; nlinarith
  have hcB : (((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega) h3E
  have hdB : (((d : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega : ((d : ℕ) : ℤ) < 2 ^ 61) h61
  have h2B : ((2 : ℤ)).natAbs < 2 ^ BE E := by
    have : (2 : ℕ) < 2 ^ 61 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h61)
  have h2cB : (2 * ((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by
      have : (2 : ℤ) * (c : ℤ) < 2 ^ (3 * E + 81) := by
        rw [pow_succ]; nlinarith
      exact this) (by unfold BE; nlinarith)
  have hnegB : ((-(2 * ((c : ℕ) : ℤ)))).natAbs < 2 ^ BE E := by rwa [Int.natAbs_neg]
  set m := (-((-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ))).toNat with hmdef
  have hmb : m ≤ 8000 * E ^ 2 := by
    have hd0' : (0 : ℤ) < ((d : ℕ) : ℤ) := by exact_mod_cast hd0
    have h1 : -(8000 * (E : ℤ) ^ 2) ≤ (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hd0']
      nlinarith
    have h2 : (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) ≤ 0 :=
      (negDiv_bounds (p := 2 * ((c : ℕ) : ℤ)) (by positivity) hd0').2
    have : (m : ℤ) ≤ 8000 * (E : ℤ) ^ 2 := by omega
    exact_mod_cast this
  have hEB := expBound_gen (m := m) (c := c) (d := d) hE hPl hmb hd1 (by exact_mod_cast hdb)
    (by exact_mod_cast hcb)
  set W := 2 * Pl + m + 8 with hW
  set n := m + W + 2 with hn
  have hWb : W ≤ 10008 * E ^ 2 := by rw [hW]; nlinarith
  have hnb : n ≤ 20000 * E ^ 2 := by rw [hn]; nlinarith
  have h1 := prim.detB_mul hX1 h2B hcB
  have hb1 := LapCost.bits_int_le h2cB
  have h2 := prim.detB_divmod hdne hX1 hnegB hdB
  have hb2 := LapCost.bits_ediv_emod_le hnegB hdB
  have h3 := prim.detB_expCeilC hEB
  obtain ⟨-, -, hS, -⟩ := hEB.state_lt (le_refl n)
  have hBz := ceilDiv_natAbs_lt (W := W) hS
  have hb3 := LapCost.bits_int_le hBz
  have hchain : DetB (prim.paramExpC Pl c d) (-(-(expSum W c d n : ℤ) / 2 ^ W)).toNat
      (prim.C * BE E ^ 2 + (prim.C * BE E ^ 2 +
        ((2 * W + 6 * n + 1) * (prim.C * EX E ^ 2) + 0)))
      (max (prim.C * BE E) (BE E + 1 + max (prim.C * BE E) (2 * (BE E + 1) +
        max (15 * (EX E + 1) + prim.C * EX E) (EX E + 1 + 0)))) := by
    rw [paramExpC]
    refine h1.bind_bits hb1 ?_
    try dsimp only
    rw [dif_neg hdne]
    refine h2.bind_bits hb2 ?_
    try dsimp only
    exact h3.bind_bits hb3 (detB_pure _)
  have hT : prim.C * BE E ^ 2 + (prim.C * BE E ^ 2 +
        ((2 * W + 6 * n + 1) * (prim.C * EX E ^ 2) + 0)) ≤ prim.Tq E := by
    have hu := prim.unitTq (x := 2 * W + 6 * n + 3) hE1 (by nlinarith)
    have hX : (2 * W + 6 * n + 1) * (prim.C * EX E ^ 2)
        ≤ (2 * W + 6 * n + 1) * (prim.C * BE E ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (EX_le_BE E) 2))
    have e : (2 * W + 6 * n + 3) * (prim.C * BE E ^ 2)
        = (2 * W + 6 * n + 1) * (prim.C * BE E ^ 2) + (prim.C * BE E ^ 2 + prim.C * BE E ^ 2) := by
      ring
    rw [e] at hu
    omega
  have hS' : (max (prim.C * BE E) (BE E + 1 + max (prim.C * BE E) (2 * (BE E + 1) +
        max (15 * (EX E + 1) + prim.C * EX E) (EX E + 1 + 0)))) ≤ prim.Sq E := by
    have hu := prim.unitSq (a := 20) (X := BE E) hE1 le_rfl (by norm_num)
    have hCX : prim.C * EX E ≤ prim.C * BE E := Nat.mul_le_mul_left _ (EX_le_BE E)
    have hEXB := EX_le_BE E
    omega
  have hb : (-(-(expSum W c d n : ℤ) / 2 ^ W)).toNat < 2 ^ EX E := ceilDiv_toNat_lt hS
  exact ⟨_, hchain.mono hT hS', hb⟩

/-! ### The four builders of the `expCeil` fields -/

theorem two_pow_pos_int (s : ℕ) : (0 : ℤ) < 2 ^ s := by positivity

theorem two_pow_succ_le {s : ℕ} (hs : s ≤ 60) : (2 : ℤ) ^ s + 1 ≤ 2 ^ 61 := by
  have h : (2 : ℤ) ^ s ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hs
  have : (2 : ℤ) ^ 61 = 2 * 2 ^ 60 := by norm_num
  have h1 : (1 : ℤ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
  omega

theorem fitsBE_two_pow {s E : ℕ} (hs : s + 2 ≤ BE E) : ((2 : ℤ) ^ s).natAbs < 2 ^ BE E := by
  rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem pb_paramExpOverPowC {Pl : ℕ} {x : ℤ} {s E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hs : s ≤ 60) (hx0 : 0 ≤ x) (hxb : x + 1 ≤ 2 ^ (3 * E + 80))
    (hm : 2 * x ≤ 8000 * (E : ℤ) ^ 2 * 2 ^ s) :
    ∃ v, DetB (prim.paramExpOverPowC Pl x s) v (2 * prim.Tq E) (2 * prim.Sq E) ∧
      v < 2 ^ EX E := by
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have h60 : 62 ≤ BE E := by unfold BE; nlinarith
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpC (c := x) (d := 2 ^ s) hE hPl hx0 (two_pow_pos_int s)
    hxb (two_pow_succ_le hs) hm
  refine ⟨v, ?_, hvb⟩
  have h1 := prim.detB_pow2C s (E := BE E) (by omega)
  have hb1 := LapCost.bits_int_le (fitsBE_two_pow (E := E) (s := s) (by omega))
  rw [paramExpOverPowC]
  refine (h1.bind_bits hb1 hv).mono ?_ ?_
  · have hu := prim.unitTq (x := s) hE1 (by nlinarith)
    omega
  · have hu := prim.unitSq (a := 1) (X := BE E) hE1 le_rfl (by norm_num)
    omega

theorem pb_paramExpMulC {Pl : ℕ} {k x : ℤ} {s E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hs : s ≤ 60) (hk0 : 0 ≤ k) (hk : k ≤ 2 ^ 10) (hx0 : 0 ≤ x) (hxb : x < 2 ^ (3 * E + 60))
    (hm : 2 * (k * x) ≤ 8000 * (E : ℤ) ^ 2 * 2 ^ s) :
    ∃ v, DetB (prim.paramExpMulC Pl k s x) v (3 * prim.Tq E) (3 * prim.Sq E) ∧
      v < 2 ^ EX E := by
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have hkx0 : 0 ≤ k * x := mul_nonneg hk0 hx0
  have hkx : k * x < 2 ^ (3 * E + 70) := by
    calc k * x ≤ 2 ^ 10 * x := mul_le_mul_of_nonneg_right hk hx0
      _ < 2 ^ 10 * 2 ^ (3 * E + 60) := by
        have : (0 : ℤ) < 2 ^ 10 := by norm_num
        exact mul_lt_mul_of_pos_left hxb this
      _ = 2 ^ (3 * E + 70) := by rw [← pow_add]; congr 1; omega
  have hkx' : k * x + 1 ≤ 2 ^ (3 * E + 80) := by
    have : (2 : ℤ) ^ (3 * E + 80) = 2 ^ 10 * 2 ^ (3 * E + 70) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (1 : ℤ) ≤ 2 ^ (3 * E + 70) := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpOverPowC (x := k * x) (s := s) hE hPl hs hkx0 hkx' hm
  refine ⟨v, ?_, hvb⟩
  have h2B : (2 : ℤ) ^ 0 ≤ 2 ^ 0 := le_rfl
  have hkB : k.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hk0 (lt_of_le_of_lt hk (by norm_num : (2 : ℤ) ^ 10 < 2 ^ 11))
      (by omega)
  have hxB : x.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hx0 hxb (by omega)
  have hkxB : (k * x).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hkx0 hkx (by omega)
  have h1 := prim.detB_mul hX1 hkB hxB
  have hb1 := LapCost.bits_int_le hkxB
  rw [paramExpMulC]
  refine (h1.bind_bits hb1 hv).mono ?_ ?_
  · have hu := prim.unitTq (x := 1) hE1 (by nlinarith)
    omega
  · have hu := prim.unitSq (a := 1) (X := BE E) hE1 le_rfl (by norm_num)
    omega

theorem pb_paramExpFracC {Pl : ℕ} {k q x : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hk0 : 0 ≤ k) (hk : k ≤ 2 ^ 10) (hq0 : 0 < q) (hq : q ≤ 2 ^ 10) (hx0 : 0 ≤ x)
    (hxb : x < 2 ^ (3 * E + 60)) (hm : 2 * (k * x) ≤ 8000 * (E : ℤ) ^ 2 * (q * 2 ^ 30)) :
    ∃ v, DetB (prim.paramExpFracC Pl k q x) v (2 * prim.Tq E) (2 * prim.Sq E) ∧
      v < 2 ^ EX E := by
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have h60 : 62 ≤ BE E := by unfold BE; nlinarith
  have hkx0 : 0 ≤ k * x := mul_nonneg hk0 hx0
  have hkx : k * x < 2 ^ (3 * E + 70) := by
    calc k * x ≤ 2 ^ 10 * x := mul_le_mul_of_nonneg_right hk hx0
      _ < 2 ^ 10 * 2 ^ (3 * E + 60) := mul_lt_mul_of_pos_left hxb (by norm_num)
      _ = 2 ^ (3 * E + 70) := by rw [← pow_add]; congr 1; omega
  have hkx' : k * x + 1 ≤ 2 ^ (3 * E + 80) := by
    have : (2 : ℤ) ^ (3 * E + 80) = 2 ^ 10 * 2 ^ (3 * E + 70) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (1 : ℤ) ≤ 2 ^ (3 * E + 70) := one_le_pow₀ (by norm_num)
    nlinarith
  have hqD0 : 0 < q * 2 ^ 30 := by positivity
  have hqD : q * 2 ^ 30 + 1 ≤ 2 ^ 61 := by
    have : q * 2 ^ 30 ≤ 2 ^ 10 * 2 ^ 30 := mul_le_mul_of_nonneg_right hq (by positivity)
    have h40 : (2 : ℤ) ^ 10 * 2 ^ 30 = 2 ^ 40 := by norm_num
    have : (2 : ℤ) ^ 40 + 1 ≤ 2 ^ 61 := by norm_num
    omega
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpC (c := k * x) (d := q * 2 ^ 30) hE hPl hkx0 hqD0 hkx'
    hqD hm
  refine ⟨v, ?_, hvb⟩
  have hkB : k.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hk0 (lt_of_le_of_lt hk (by norm_num : (2 : ℤ) ^ 10 < 2 ^ 11))
      (by omega)
  have hqB : q.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hq0.le (lt_of_le_of_lt hq (by norm_num : (2 : ℤ) ^ 10 < 2 ^ 11))
      (by omega)
  have hxB : x.natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hx0 hxb (by omega)
  have hkxB : (k * x).natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hkx0 hkx (by omega)
  have hDB : ((2 : ℤ) ^ 30).natAbs < 2 ^ BE E := fitsBE_two_pow (by omega)
  have hqDB : (q * 2 ^ 30).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt (k := 61) hE1 hqD0.le (by omega) (by omega)
  have h1 := prim.detB_mul hX1 hkB hxB
  have hb1 := LapCost.bits_int_le hkxB
  have h2 := prim.detB_pow2C 30 (E := BE E) (by omega)
  have hb2 := LapCost.bits_int_le hDB
  have h3 := prim.detB_mul hX1 hqB hDB
  have hb3 := LapCost.bits_int_le hqDB
  rw [paramExpFracC]
  refine (h1.bind_bits hb1 (h2.bind_bits hb2 (h3.bind_bits hb3 hv))).mono ?_ ?_
  · have hu := prim.unitTq (x := 32) hE1 (by nlinarith)
    omega
  · have hu := prim.unitSq (a := 4) (X := BE E) hE1 le_rfl (by norm_num)
    omega

theorem pb_paramExpSqC {Pl : ℕ} {k L : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hk0 : 0 ≤ k) (hk : k ≤ 160) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 31 * (2 * (E : ℤ) + 5)) :
    ∃ v, DetB (prim.paramExpSqC Pl k L) v (4 * prim.Tq E) (4 * prim.Sq E) ∧
      v < 2 ^ EX E := by
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have hEz : (10000 : ℤ) ≤ E := by exact_mod_cast hE
  have hEsq : (E : ℤ) ^ 2 ≤ 2 ^ (2 * E) := by
    have : E ^ 2 ≤ 2 ^ (2 * E) := by
      calc E ^ 2 ≤ (2 ^ E) ^ 2 := Nat.pow_le_pow_left (le_two_pow E) 2
        _ = 2 ^ (2 * E) := by rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast this
  have hLL0 : 0 ≤ L * L := mul_nonneg hL0 hL0
  have hLL : L * L ≤ 2 ^ 62 * (5 * (E : ℤ) ^ 2) := by
    have h1 : L * L ≤ (2 ^ 31 * (2 * (E : ℤ) + 5)) * (2 ^ 31 * (2 * (E : ℤ) + 5)) :=
      mul_le_mul hL hL hL0 (by positivity)
    have h2 : (2 * (E : ℤ) + 5) * (2 * (E : ℤ) + 5) ≤ 5 * (E : ℤ) ^ 2 := by nlinarith
    calc L * L ≤ _ := h1
      _ = 2 ^ 62 * ((2 * (E : ℤ) + 5) * (2 * (E : ℤ) + 5)) := by ring
      _ ≤ 2 ^ 62 * (5 * (E : ℤ) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hLLb : L * L < 2 ^ (3 * E + 60) := by
    have h5 : (5 : ℤ) * E ^ 2 ≤ 2 ^ 3 * 2 ^ (2 * E) := by
      have : (5 : ℤ) ≤ 2 ^ 3 := by norm_num
      nlinarith [hEsq]
    calc L * L ≤ 2 ^ 62 * (5 * (E : ℤ) ^ 2) := hLL
      _ ≤ 2 ^ 62 * (2 ^ 3 * 2 ^ (2 * E)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 ^ (2 * E + 65) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ < 2 ^ (3 * E + 60) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hm : 2 * (k * (L * L)) ≤ 8000 * (E : ℤ) ^ 2 * 2 ^ 60 := by
    have h1 : k * (L * L) ≤ 160 * (2 ^ 62 * (5 * (E : ℤ) ^ 2)) :=
      mul_le_mul hk hLL hLL0 (by norm_num)
    have : (2 : ℤ) ^ 62 = 4 * 2 ^ 60 := by norm_num
    nlinarith [sq_nonneg (E : ℤ), (by positivity : (0 : ℤ) ≤ 2 ^ 60)]
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpMulC (k := k) (x := L * L) (s := 60) hE hPl le_rfl hk0
    (by linarith) hLL0 hLLb hm
  refine ⟨v, ?_, hvb⟩
  have hLB : L.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hL0 (lt_of_le_of_lt hL (by
      have : (2 : ℤ) ^ 31 * (2 * (E : ℤ) + 5) < 2 ^ 31 * 2 ^ (E + 3) := by
        have h : (2 * (E : ℤ) + 5) < 2 ^ (E + 3) := by
          have h0 : E < 2 ^ E := Nat.lt_two_pow_self
          have h2 : (E : ℤ) < 2 ^ E := by exact_mod_cast h0
          have h3 : (2 : ℤ) ^ (E + 3) = 8 * 2 ^ E := by rw [pow_add]; ring
          rw [h3]
          linarith
        exact mul_lt_mul_of_pos_left h (by positivity)
      calc (2 : ℤ) ^ 31 * (2 * (E : ℤ) + 5) < 2 ^ 31 * 2 ^ (E + 3) := this
        _ = 2 ^ (E + 34) := by rw [← pow_add]; congr 1; omega)) (by unfold BE; nlinarith)
  have hLLB : (L * L).natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hLL0 hLLb (by omega)
  have h1 := prim.detB_mul hX1 hLB hLB
  have hb1 := LapCost.bits_int_le hLLB
  rw [paramExpSqC]
  refine (h1.bind_bits hb1 hv).mono ?_ ?_
  · have hu := prim.unitTq (x := 1) hE1 (by nlinarith)
    omega
  · have hu := prim.unitSq (a := 1) (X := BE E) hE1 le_rfl (by norm_num)
    omega

/-- **A step of a telescope with the budgets passed down**: the rest runs in what is left. -/
theorem DetB.chain {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} {v : α} {w : β}
    {t₁ s₁ b T S : ℕ} (hc : DetB c v t₁ s₁) (hb : Sized.bits v ≤ b)
    (hf : DetB (f v) w (T - t₁) (S - b)) (ht : t₁ ≤ T) (hs : s₁ ≤ S) (hbS : b ≤ S) :
    DetB (c >>=ᶜ f) w T S :=
  (hc.bind_bits hb hf).mono (by omega) (by omega)

/-- The last step: a value returned for free. -/
theorem DetB.pure_le {α : Type} (a : α) (T S : ℕ) : DetB (Comp.pure a) a T S :=
  (detB_pure a).mono (Nat.zero_le _) (Nat.zero_le _)

/-! ### The ceilings of `k exp(±t)` -/

theorem ceilDivZ_toNat_lt {p D : ℤ} {k : ℕ} (hp : 0 ≤ p) (hD : 0 < D) (h : p < 2 ^ k) :
    (-((-p) / D)).toNat < 2 ^ k := by
  obtain ⟨h1, h2⟩ := negDiv_bounds hp hD
  have : -((-p) / D) < ((2 ^ k : ℕ) : ℤ) := by push_cast; omega
  exact (Int.toNat_lt (by omega)).2 this

theorem ceilDivZ_natAbs_lt {p D : ℤ} {k : ℕ} (hp : 0 ≤ p) (hD : 0 < D) (h : p < 2 ^ k) :
    (-((-p) / D)).natAbs < 2 ^ k := by
  obtain ⟨h1, h2⟩ := negDiv_bounds hp hD
  have h3 : p < ((2 ^ k : ℕ) : ℤ) := by push_cast; exact h
  omega

theorem bits_nat_le_Bp' {v E : ℕ} (hE : 1 ≤ E) (h : v < 2 ^ BE E) : Sized.bits v ≤ Bp E := by
  have h1 : v.size ≤ BE E := Nat.size_le.2 h
  have h3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  show v.size + 1 ≤ Bp E
  unfold BE at h1
  unfold Bp
  omega

set_option maxHeartbeats 1600000 in
theorem pb_paramExpKC {Pl : ℕ} {k c d : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hk0 : 0 ≤ k) (hk : k ≤ 2 ^ 10) (hc0 : 0 ≤ c) (hd0 : 0 < d)
    (hcb : c + 1 ≤ 2 ^ (3 * E + 80)) (hdb : d + 1 ≤ 2 ^ 61)
    (hm : 2 * c ≤ 8000 * (E : ℤ) ^ 2 * d) :
    ∃ v, DetB (prim.paramExpKC Pl k c d) v (prim.Tq E) (prim.Sq E) ∧ v < 2 ^ BE E := by
  lift c to ℕ using hc0
  lift d to ℕ using hd0.le
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have h61 : 61 ≤ BE E := by unfold BE; nlinarith
  have hcB : (((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega) h3E
  have hdB : (((d : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega : ((d : ℕ) : ℤ) < 2 ^ 61) h61
  have h2B : ((2 : ℤ)).natAbs < 2 ^ BE E := by
    have : (2 : ℕ) < 2 ^ 61 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h61)
  have h2cB : (2 * ((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by
      have : (2 : ℤ) * (c : ℤ) < 2 ^ (3 * E + 81) := by
        rw [pow_succ]; nlinarith
      exact this) (by unfold BE; nlinarith)
  have hnegB : ((-(2 * ((c : ℕ) : ℤ)))).natAbs < 2 ^ BE E := by rwa [Int.natAbs_neg]
  set m := (-((-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ))).toNat with hmdef
  have hmb : m ≤ 8000 * E ^ 2 := by
    have hd0' : (0 : ℤ) < ((d : ℕ) : ℤ) := by exact_mod_cast hd0
    have h1 : -(8000 * (E : ℤ) ^ 2) ≤ (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hd0']
      nlinarith
    have h2 : (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) ≤ 0 :=
      (negDiv_bounds (p := 2 * ((c : ℕ) : ℤ)) (by positivity) hd0').2
    have : (m : ℤ) ≤ 8000 * (E : ℤ) ^ 2 := by omega
    exact_mod_cast this
  have hEB := expBound_gen (m := m) (c := c) (d := d) hE hPl hmb hd1 (by exact_mod_cast hdb)
    (by exact_mod_cast hcb)
  set W := 2 * Pl + m + 8 with hW
  set n := m + W + 2 with hn
  have hWb : W ≤ 10008 * E ^ 2 := by rw [hW]; nlinarith
  have hnb : n ≤ 20000 * E ^ 2 := by rw [hn]; nlinarith
  have hWB : W + 2 ≤ BE E := by unfold BE; nlinarith
  obtain ⟨-, -, hS, -⟩ := hEB.state_lt (le_refl n)
  have hSz : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ EX E := by simpa using hS
  have hSB : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    lt_of_lt_of_le hSz (Nat.pow_le_pow_right (by norm_num) (EX_le_BE E))
  have hDB : ((2 : ℤ) ^ W).natAbs < 2 ^ BE E := fitsBE_two_pow hWB
  have hkB : k.natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hk0 (lt_of_le_of_lt hk (by norm_num : (2 : ℤ) ^ 10 < 2 ^ 11))
      (by omega)
  have hkS0 : 0 ≤ k * ((expSum W c d n : ℕ) : ℤ) := mul_nonneg hk0 (by positivity)
  have hkS : k * ((expSum W c d n : ℕ) : ℤ) < 2 ^ (EX E + 10) := by
    have hS' : ((expSum W c d n : ℕ) : ℤ) < 2 ^ EX E := by exact_mod_cast hS
    calc k * ((expSum W c d n : ℕ) : ℤ) ≤ 2 ^ 10 * ((expSum W c d n : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ < 2 ^ 10 * 2 ^ EX E := mul_lt_mul_of_pos_left hS' (by norm_num)
      _ = 2 ^ (EX E + 10) := by rw [← pow_add, add_comm]
  have hEX10 : EX E + 10 ≤ BE E := by unfold EX BE; nlinarith
  have hkSB : (k * ((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hkS0 hkS hEX10
  have hnkSB : (-(k * ((expSum W c d n : ℕ) : ℤ))).natAbs < 2 ^ BE E := by rwa [Int.natAbs_neg]
  have hD0 : ((2 : ℤ) ^ W) ≠ 0 := by positivity
  have h1 := prim.detB_mul hX1 h2B hcB
  have hb1 := LapCost.bits_int_le h2cB
  have h2 := prim.detB_divmod hdne hX1 hnegB hdB
  have hb2 := LapCost.bits_ediv_emod_le hnegB hdB
  have h3 := prim.detB_expSumC hEB
  have hb3 := LapCost.bits_int_le hSz
  have h4 := prim.detB_pow2C W (E := BE E) hWB
  have hb4 := LapCost.bits_int_le hDB
  have h5 := prim.detB_mul hX1 hkB hSB
  have hb5 := LapCost.bits_int_le hkSB
  have h6 := prim.detB_divmod hD0 hX1 hnkSB hDB
  have hb6 := LapCost.bits_ediv_emod_le hnkSB hDB
  have hu := prim.unitTq (x := 2 * W + 6 * n + 4) hE1 (by nlinarith)
  have hX : (W + 6 * n) * (prim.C * EX E ^ 2) ≤ (W + 6 * n) * (prim.C * BE E ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (EX_le_BE E) 2))
  have e : (2 * W + 6 * n + 4) * (prim.C * BE E ^ 2)
      = (W + 6 * n) * (prim.C * BE E ^ 2) + W * (prim.C * BE E ^ 2) +
        4 * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hv := prim.unitSq (a := 24) (X := BE E) hE1 le_rfl (by norm_num)
  have hCX : prim.C * EX E ≤ prim.C * BE E := Nat.mul_le_mul_left _ (EX_le_BE E)
  have hEXB := EX_le_BE E
  have hchain : DetB (prim.paramExpKC Pl k c d)
      (-((-(k * ((expSum W c d n : ℕ) : ℤ))) / 2 ^ W)).toNat (prim.Tq E) (prim.Sq E) := by
    rw [paramExpKC]
    refine DetB.chain h1 hb1 ?_ ?_ ?_ ?_
    try dsimp only
    rw [dif_neg hdne]
    refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
    try dsimp only
    refine DetB.chain h3 hb3 ?_ ?_ ?_ ?_
    refine DetB.chain h4 hb4 ?_ ?_ ?_ ?_
    refine DetB.chain h5 hb5 ?_ ?_ ?_ ?_
    try dsimp only
    rw [dif_neg hD0]
    refine DetB.chain h6 hb6 ?_ ?_ ?_ ?_
    exact DetB.pure_le _ _ _
    all_goals omega
  refine ⟨_, hchain, ?_⟩
  exact lt_of_lt_of_le (ceilDivZ_toNat_lt hkS0 (by positivity) hkS)
    (Nat.pow_le_pow_right (by norm_num) hEX10)

set_option maxHeartbeats 1600000 in
theorem pb_paramExpNegKC {Pl : ℕ} {k c d : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hPl : Pl ≤ 1000 * E ^ 2)
    (hk0 : 0 ≤ k) (hk : k < 2 ^ EX E) (hc0 : 0 ≤ c) (hd0 : 0 < d)
    (hcb : c + 1 ≤ 2 ^ (3 * E + 80)) (hdb : d + 1 ≤ 2 ^ 61)
    (hm : 2 * c ≤ 8000 * (E : ℤ) ^ 2 * d) :
    ∃ v, DetB (prim.paramExpNegKC Pl k c d) v (prim.Tq E) (prim.Sq E) ∧ v < 2 ^ BE E := by
  lift c to ℕ using hc0
  lift d to ℕ using hd0.le
  have hE1 : 1 ≤ E := by omega
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by omega
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith
  have h61 : 61 ≤ BE E := by unfold BE; nlinarith
  have hcB : (((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega) h3E
  have hdB : (((d : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by omega : ((d : ℕ) : ℤ) < 2 ^ 61) h61
  have h2B : ((2 : ℤ)).natAbs < 2 ^ BE E := by
    have : (2 : ℕ) < 2 ^ 61 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h61)
  have h2cB : (2 * ((c : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 (by positivity) (by
      have : (2 : ℤ) * (c : ℤ) < 2 ^ (3 * E + 81) := by
        rw [pow_succ]; nlinarith
      exact this) (by unfold BE; nlinarith)
  have hnegB : ((-(2 * ((c : ℕ) : ℤ)))).natAbs < 2 ^ BE E := by rwa [Int.natAbs_neg]
  set m := (-((-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ))).toNat with hmdef
  have hmb : m ≤ 8000 * E ^ 2 := by
    have hd0' : (0 : ℤ) < ((d : ℕ) : ℤ) := by exact_mod_cast hd0
    have h1 : -(8000 * (E : ℤ) ^ 2) ≤ (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hd0']
      nlinarith
    have h2 : (-(2 * ((c : ℕ) : ℤ))) / ((d : ℕ) : ℤ) ≤ 0 :=
      (negDiv_bounds (p := 2 * ((c : ℕ) : ℤ)) (by positivity) hd0').2
    have : (m : ℤ) ≤ 8000 * (E : ℤ) ^ 2 := by omega
    exact_mod_cast this
  have hEB := expBound_gen (m := m) (c := c) (d := d) hE hPl hmb hd1 (by exact_mod_cast hdb)
    (by exact_mod_cast hcb)
  set W := 2 * Pl + m + 8 with hW
  set n := m + W + 2 with hn
  have hWb : W ≤ 10008 * E ^ 2 := by rw [hW]; nlinarith
  have hnb : n ≤ 20000 * E ^ 2 := by rw [hn]; nlinarith
  have hWB : W + 2 ≤ BE E := by unfold BE; nlinarith
  obtain ⟨-, -, hS, -⟩ := hEB.state_lt (le_refl n)
  have hSz : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ EX E := by simpa using hS
  have hSB : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    lt_of_lt_of_le hSz (Nat.pow_le_pow_right (by norm_num) (EX_le_BE E))
  have hDB : ((2 : ℤ) ^ W).natAbs < 2 ^ BE E := fitsBE_two_pow hWB
  have hEXB' : EX E ≤ BE E := EX_le_BE E
  have hkB : k.natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hk0 hk hEXB'
  have hkD0 : 0 ≤ k * (2 : ℤ) ^ W := mul_nonneg hk0 (by positivity)
  have hEXW : EX E + W ≤ BE E := by unfold EX BE; nlinarith
  have hkD : k * (2 : ℤ) ^ W < 2 ^ BE E := by
    calc k * (2 : ℤ) ^ W < 2 ^ EX E * 2 ^ W :=
          mul_lt_mul_of_pos_right hk (by positivity)
      _ = 2 ^ (EX E + W) := by rw [← pow_add]
      _ ≤ 2 ^ BE E := pow_le_pow_right₀ (by norm_num) hEXW
  have hkDB : (k * (2 : ℤ) ^ W).natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hkD0 hkD le_rfl
  have hnkDB : (-(k * (2 : ℤ) ^ W)).natAbs < 2 ^ BE E := by rwa [Int.natAbs_neg]
  have hn1 : 1 ≤ n := by rw [hn]; omega
  have hSne : ((expSum W c d n : ℕ) : ℤ) ≠ 0 := by
    have := expSum_pos W c d n hn1
    exact_mod_cast this.ne'
  have h1 := prim.detB_mul hX1 h2B hcB
  have hb1 := LapCost.bits_int_le h2cB
  have h2 := prim.detB_divmod hdne hX1 hnegB hdB
  have hb2 := LapCost.bits_ediv_emod_le hnegB hdB
  have h3 := prim.detB_expSumC hEB
  have hb3 := LapCost.bits_int_le hSz
  have h4 := prim.detB_pow2C W (E := BE E) hWB
  have hb4 := LapCost.bits_int_le hDB
  have h5 := prim.detB_mul hX1 hkB hDB
  have hb5 := LapCost.bits_int_le hkDB
  have h6 := prim.detB_divmod hSne hX1 hnkDB hSB
  have hb6 := LapCost.bits_ediv_emod_le hnkDB hSB
  have hu := prim.unitTq (x := 2 * W + 6 * n + 4) hE1 (by nlinarith)
  have hX : (W + 6 * n) * (prim.C * EX E ^ 2) ≤ (W + 6 * n) * (prim.C * BE E ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (EX_le_BE E) 2))
  have e : (2 * W + 6 * n + 4) * (prim.C * BE E ^ 2)
      = (W + 6 * n) * (prim.C * BE E ^ 2) + W * (prim.C * BE E ^ 2) +
        4 * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hv := prim.unitSq (a := 24) (X := BE E) hE1 le_rfl (by norm_num)
  have hCX : prim.C * EX E ≤ prim.C * BE E := Nat.mul_le_mul_left _ (EX_le_BE E)
  have hEXB := EX_le_BE E
  have hchain : DetB (prim.paramExpNegKC Pl k c d)
      (-((-(k * (2 : ℤ) ^ W)) / ((expSum W c d n : ℕ) : ℤ))).toNat (prim.Tq E) (prim.Sq E) := by
    rw [paramExpNegKC]
    refine DetB.chain h1 hb1 ?_ ?_ ?_ ?_
    try dsimp only
    rw [dif_neg hdne]
    refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
    try dsimp only
    refine DetB.chain h3 hb3 ?_ ?_ ?_ ?_
    refine DetB.chain h4 hb4 ?_ ?_ ?_ ?_
    refine DetB.chain h5 hb5 ?_ ?_ ?_ ?_
    try dsimp only
    rw [dif_neg hSne]
    refine DetB.chain h6 hb6 ?_ ?_ ?_ ?_
    exact DetB.pure_le _ _ _
    all_goals omega
  refine ⟨_, hchain, ?_⟩
  exact ceilDivZ_toNat_lt hkD0 (by have := expSum_pos W c d n hn1; exact_mod_cast this) hkD

/-! ### The twelve `expCeil` pieces within budget -/

theorem pb_of_builder {E a : ℕ} {c : Comp ℕ} {w : ℕ} (hE : 1 ≤ E) (ha : a ≤ 4)
    (h : ∃ v, DetB c v (a * prim.Tq E) (a * prim.Sq E) ∧ v < 2 ^ EX E)
    (hw : ∀ ω, c.out ω = some w) : prim.PB E c w ∧ w < 2 ^ EX E := by
  obtain ⟨v, hv, hb⟩ := h
  have hvw : v = w :=
    Option.some.inj ((hv.out fun _ => false).symm.trans (hw fun _ => false))
  subst hvw
  have h1 := prim.Tq_le_Tp E
  have h2 := prim.Sq_le_Sp E
  have h3 : a * prim.Tq E ≤ 4 * prim.Tq E := Nat.mul_le_mul_right _ ha
  have h4 : a * prim.Sq E ≤ 4 * prim.Sq E := Nat.mul_le_mul_right _ ha
  exact ⟨⟨hv.mono (by omega) (by omega), bits_nat_le_Bp hE hb⟩, hb⟩

theorem lin_lt {x : ℤ} {E : ℕ} (hx : x ≤ 2 ^ 31 * (3 * (E : ℤ) + 7)) :
    x < 2 ^ (3 * E + 60) := by
  have h0 : 3 * E + 7 < 2 ^ (3 * E + 8) := by
    have := (Nat.lt_two_pow_self : 3 * E + 8 < 2 ^ (3 * E + 8)); omega
  have h1 : (3 * (E : ℤ) + 7) < 2 ^ (3 * E + 8) := by exact_mod_cast h0
  calc x ≤ 2 ^ 31 * (3 * (E : ℤ) + 7) := hx
    _ < 2 ^ 31 * 2 ^ (3 * E + 8) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 2 ^ (3 * E + 39) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (3 * E + 60) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem lin_hm {k x d : ℤ} {E : ℕ} (hE : 10000 ≤ E) (hk0 : 0 ≤ k) (hk : k ≤ 100) (hx0 : 0 ≤ x)
    (hx : x ≤ 2 ^ 31 * (3 * (E : ℤ) + 7)) (hd : 2 ^ 30 ≤ d) :
    2 * (k * x) ≤ 8000 * (E : ℤ) ^ 2 * d := by
  have hEz : (10000 : ℤ) ≤ E := by exact_mod_cast hE
  have h1 : k * x ≤ 100 * (2 ^ 31 * (3 * (E : ℤ) + 7)) := mul_le_mul hk hx hx0 (by norm_num)
  have h2 : (2 : ℤ) ^ 31 = 2 * 2 ^ 30 := by norm_num
  have h3 : (0 : ℤ) < 2 ^ 30 := by positivity
  have h4 : 8000 * (E : ℤ) ^ 2 * 2 ^ 30 ≤ 8000 * (E : ℤ) ^ 2 * d :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  nlinarith

theorem rt_zle {N E : ℕ} (h : BOK N E) : ((rt N : ℕ) : ℤ) ≤ 2 ^ 31 * (3 * (E : ℤ) + 7) := by
  have := rt_le h
  exact_mod_cast this

theorem rt23_zle {N E : ℕ} (h : BOK N E) : ((rt23 N : ℕ) : ℤ) ≤ 2 ^ 31 * (3 * (E : ℤ) + 7) := by
  have := rt23_le h
  exact_mod_cast this

theorem rtL1q_zle {N E : ℕ} (h : BOK N E) :
    ((rtL1q N : ℕ) : ℤ) ≤ 2 ^ 31 * (3 * (E : ℤ) + 7) := by
  have := rtL1q_le h
  have h2 : ((rtL1q N : ℕ) : ℤ) ≤ 2 ^ 31 * ((E : ℤ) + 3) := by exact_mod_cast this
  have h3 : (0 : ℤ) ≤ E := by positivity
  nlinarith

theorem pb_paramGC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramGC (Plog N) ((rt23 N : ℕ) : ℤ)) (Params.ofN N).G ∧
      (Params.ofN N).G < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 3) (by norm_num)
    (prim.pb_paramExpMulC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (Nat.cast_nonneg _) (lin_lt (rt23_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt23_zle h)
        (by norm_num)))
    (prim.out_paramGC h.hN)

theorem pb_paramMpreC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramMpreC (Plog N) ((rt23 N : ℕ) : ℤ)) (Params.ofN N).Mpre ∧
      (Params.ofN N).Mpre < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 3) (by norm_num)
    (prim.pb_paramExpMulC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (Nat.cast_nonneg _) (lin_lt (rt23_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt23_zle h)
        (by norm_num)))
    (prim.out_paramMpreC h.hN)

theorem pb_paramToutC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramToutC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).Tout ∧
      (Params.ofN N).Tout < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 3) (by norm_num)
    (prim.pb_paramExpMulC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (Nat.cast_nonneg _) (lin_lt (rt_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h)
        (by norm_num)))
    (prim.out_paramToutC h.hN)

theorem pb_paramBC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramBC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).B ∧
      (Params.ofN N).B < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 3) (by norm_num)
    (prim.pb_paramExpMulC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (Nat.cast_nonneg _) (lin_lt (rt_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h)
        (by norm_num)))
    (prim.out_paramBC h.hN)

theorem pb_paramSskewC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramSskewC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).Sskew ∧
      (Params.ofN N).Sskew < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 2) (by norm_num)
    (prim.pb_paramExpOverPowC (big_E h).le (Plog_le_E h) (by norm_num) (Nat.cast_nonneg _)
      (by have := lin_lt (rt_zle h)
          have h2 : (2 : ℤ) ^ (3 * E + 60) ≤ 2 ^ (3 * E + 80) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega)
      (by have := lin_hm (k := 1) (x := ((rt N : ℕ) : ℤ)) (d := 2 ^ 31) (big_E h).le
            (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h) (by norm_num)
          simpa using this))
    (prim.out_paramSskewC h.hN)

theorem pb_paramEgcdC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramEgcdC (Plog N) ((rtL1q N : ℕ) : ℤ)) (Params.ofN N).Egcd ∧
      (Params.ofN N).Egcd < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 2) (by norm_num)
    (prim.pb_paramExpOverPowC (big_E h).le (Plog_le_E h) (by norm_num) (Nat.cast_nonneg _)
      (by have := lin_lt (rtL1q_zle h)
          have h2 : (2 : ℤ) ^ (3 * E + 60) ≤ 2 ^ (3 * E + 80) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega)
      (by have := lin_hm (k := 1) (x := ((rtL1q N : ℕ) : ℤ)) (d := 2 ^ 30) (big_E h).le
            (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rtL1q_zle h) (by norm_num)
          simpa using this))
    (prim.out_paramEgcdC h.hN)

theorem pb_paramMbinsC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramMbinsC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).Mbins ∧
      (Params.ofN N).Mbins < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 2) (by norm_num)
    (prim.pb_paramExpFracC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Nat.cast_nonneg _) (lin_lt (rt_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h)
        (by norm_num)))
    (prim.out_paramMbinsC h.hN)

theorem pb_paramH0C {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramH0C (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).H0 ∧
      (Params.ofN N).H0 < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 2) (by norm_num)
    (prim.pb_paramExpFracC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Nat.cast_nonneg _) (lin_lt (rt_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h)
        (by norm_num)))
    (prim.out_paramH0C h.hN)

theorem pb_paramKchC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramKchC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).Kch ∧
      (Params.ofN N).Kch < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 2) (by norm_num)
    (prim.pb_paramExpFracC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Nat.cast_nonneg _) (lin_lt (rt_zle h))
      (lin_hm (big_E h).le (by norm_num) (by norm_num) (Nat.cast_nonneg _) (rt_zle h)
        (by norm_num)))
    (prim.out_paramKchC h.hN)

theorem pb_paramKxiC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramKxiC (Plog N) (L2num N)) (Params.ofN N).Kξ ∧
      (Params.ofN N).Kξ < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 4) (by norm_num)
    (prim.pb_paramExpSqC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num)
      (L2num_nonneg N) (L2num_le_E h))
    (prim.out_paramKxiC h.hN)

theorem pb_paramMwedC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramMwedC (Plog N) (L2num N)) (Params.ofN N).Mwed ∧
      (Params.ofN N).Mwed < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 4) (by norm_num)
    (prim.pb_paramExpSqC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num)
      (L2num_nonneg N) (L2num_le_E h))
    (prim.out_paramMwedC h.hN)

theorem pb_paramK0C {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramK0C (Plog N) (L2num N)) (Params.ofN N).K0 ∧
      (Params.ofN N).K0 < 2 ^ EX E :=
  prim.pb_of_builder h.hE (a := 4) (by norm_num)
    (prim.pb_paramExpSqC (big_E h).le (Plog_le_E h) (by norm_num) (by norm_num)
      (L2num_nonneg N) (L2num_le_E h))
    (prim.out_paramK0C h.hN)

/-! ### `M_cf`, `W` and `W_cut` within budget -/

theorem pb_paramMcfC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramMcfC (Plog N) ((rt N : ℕ) : ℤ)) (Params.ofN N).Mcf := by
  have hE := big_E h
  have hE1 : 1 ≤ E := h.hE
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hEE : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) E
  have h3E : 3 * E + 80 ≤ BE E := by unfold BE; nlinarith [hEE]
  have h62 : 62 ≤ BE E := by unfold BE; nlinarith [hEE]
  have hx0 : (0 : ℤ) ≤ ((rt N : ℕ) : ℤ) := Nat.cast_nonneg _
  have hxl := lin_lt (rt_zle h)
  have hc0 : (0 : ℤ) ≤ 31 * ((rt N : ℕ) : ℤ) := by positivity
  have hcl : 31 * ((rt N : ℕ) : ℤ) < 2 ^ (3 * E + 65) := by
    calc 31 * ((rt N : ℕ) : ℤ) ≤ 2 ^ 5 * ((rt N : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hx0
      _ < 2 ^ 5 * 2 ^ (3 * E + 60) := mul_lt_mul_of_pos_left hxl (by norm_num)
      _ = 2 ^ (3 * E + 65) := by rw [← pow_add]; congr 1; omega
  have hd0 : (0 : ℤ) < 10 * 2 ^ 30 := by positivity
  have hdb : (10 : ℤ) * 2 ^ 30 + 1 ≤ 2 ^ 61 := by norm_num
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpKC (k := 16) (c := 31 * ((rt N : ℕ) : ℤ))
    (d := 10 * 2 ^ 30) hE.le (Plog_le_E h) (by norm_num) (by norm_num) hc0 hd0
    (by have : (2 : ℤ) ^ (3 * E + 65) + 1 ≤ 2 ^ (3 * E + 80) := by
          have h1 : (2 : ℤ) ^ (3 * E + 80) = 2 ^ 15 * 2 ^ (3 * E + 65) := by
            rw [← pow_add]; congr 1; omega
          have h2 : (1 : ℤ) ≤ 2 ^ (3 * E + 65) := one_le_pow₀ (by norm_num)
          nlinarith
        omega) hdb
    (lin_hm (k := 31) (d := 10 * 2 ^ 30) hE.le (by norm_num) (by norm_num) hx0 (rt_zle h)
      (by norm_num))
  have hxB : ((rt N : ℕ) : ℤ).natAbs < 2 ^ BE E := natAbs_lt_BE_of_lt hE1 hx0 hxl (by omega)
  have h31B : ((31 : ℤ)).natAbs < 2 ^ BE E := by
    have : (31 : ℕ) < 2 ^ 62 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h62)
  have hcB : (31 * ((rt N : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE1 hc0 hcl (by omega)
  have hDB : ((2 : ℤ) ^ 30).natAbs < 2 ^ BE E := fitsBE_two_pow (by omega)
  have h10B : ((10 : ℤ)).natAbs < 2 ^ BE E := by
    have : (10 : ℕ) < 2 ^ 62 := by norm_num
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h62)
  have hdB : ((10 : ℤ) * 2 ^ 30).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt (k := 61) hE1 hd0.le (by omega) (by omega)
  have h1 := prim.detB_mul hX1 h31B hxB
  have hb1 := LapCost.bits_int_le hcB
  have h2 := prim.detB_pow2C 30 (E := BE E) (by omega)
  have hb2 := LapCost.bits_int_le hDB
  have h3 := prim.detB_mul hX1 h10B hDB
  have hb3 := LapCost.bits_int_le hdB
  have hu := prim.unitTq (x := 32) hE1 (by nlinarith)
  have hs := prim.unitSq (a := 4) (X := BE E) hE1 le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hq' := prim.Sq_le_Sp E
  have hchain : DetB (prim.paramMcfC (Plog N) ((rt N : ℕ) : ℤ)) v (prim.Tp E) (prim.Sp E) := by
    rw [paramMcfC]
    refine DetB.chain h1 hb1 ?_ ?_ ?_ ?_
    refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
    refine DetB.chain h3 hb3 ?_ ?_ ?_ ?_
    exact hv.mono (by omega) (by omega)
    all_goals omega
  have hvw : v = (Params.ofN N).Mcf :=
    Option.some.inj ((hchain.out fun _ => false).symm.trans (prim.out_paramMcfC h.hN _))
  subst hvw
  exact ⟨hchain, bits_nat_le_Bp' hE1 hvb⟩

theorem pb_paramWC {a b E : ℕ} (hE : 1 ≤ E) (ha : a < 2 ^ EX E) (hb : b < 2 ^ EX E) :
    prim.PB E (prim.paramWC (a : ℤ) (b : ℤ)) ((3 * a) / (6 * b)) ∧
      (3 * a) / (6 * b) < 2 ^ EX E := by
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hEXB := EX_le_BE E
  have hEX3 : EX E + 3 ≤ BE E := by unfold EX BE; nlinarith
  have h3B : ((3 : ℤ)).natAbs < 2 ^ BE E := by
    have : (3 : ℕ) < 2 ^ (EX E + 3) := lt_of_lt_of_le (by norm_num : 3 < 2 ^ 3)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hEX3)
  have h6B : ((6 : ℤ)).natAbs < 2 ^ BE E := by
    have : (6 : ℕ) < 2 ^ (EX E + 3) := lt_of_lt_of_le (by norm_num : 6 < 2 ^ 3)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hEX3)
  have haz : (a : ℤ) < 2 ^ EX E := by exact_mod_cast ha
  have hbz : (b : ℤ) < 2 ^ EX E := by exact_mod_cast hb
  have haB : (a : ℤ).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE (by positivity) haz hEXB
  have hbB : (b : ℤ).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE (by positivity) hbz hEXB
  have h3a : 3 * (a : ℤ) < 2 ^ (EX E + 2) := by
    have : (2 : ℤ) ^ (EX E + 2) = 4 * 2 ^ EX E := by rw [pow_add]; ring
    omega
  have h6b : 6 * (b : ℤ) < 2 ^ (EX E + 3) := by
    have : (2 : ℤ) ^ (EX E + 3) = 8 * 2 ^ EX E := by rw [pow_add]; ring
    omega
  have h3aB : (3 * (a : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE (by positivity) h3a (by omega)
  have h6bB : (6 * (b : ℤ)).natAbs < 2 ^ BE E :=
    natAbs_lt_BE_of_lt hE (by positivity) h6b hEX3
  have h1 := prim.detB_mul hX1 h3B haB
  have hb1 := LapCost.bits_int_le h3aB
  have h2 := prim.detB_mul hX1 h6B hbB
  have hb2 := LapCost.bits_int_le h6bB
  have hu := prim.unitTq (x := 3) hE (by nlinarith)
  have hs := prim.unitSq (a := 4) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hq' := prim.Sq_le_Sp E
  have hW : (3 * a) / (6 * b) ≤ a := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · calc 3 * a / (6 * b) ≤ 3 * a / 6 := Nat.div_le_div_left (by omega) (by norm_num)
        _ ≤ a := by omega
  have hWlt : (3 * a) / (6 * b) < 2 ^ EX E := lt_of_le_of_lt hW ha
  refine ⟨?_, hWlt⟩
  have hv0 : 3 * a / (6 * b) < 2 ^ BE E :=
    lt_of_lt_of_le hWlt (Nat.pow_le_pow_right (by norm_num) hEXB)
  have hbitsW := bits_nat_le_Bp' hE hv0
  by_cases hb0 : b = 0
  · subst hb0
    have hden : (6 : ℤ) * ((0 : ℕ) : ℤ) = 0 := by simp
    have hch : DetB (prim.paramWC (a : ℤ) ((0 : ℕ) : ℤ)) 0 (prim.Tp E) (prim.Sp E) := by
      rw [paramWC]
      refine DetB.chain h1 hb1 ?_ ?_ ?_ ?_
      refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
      try dsimp only
      rw [dif_pos hden]
      exact DetB.pure_le _ _ _
      all_goals omega
    exact ⟨hch.of_eq (by simp), by simpa using hbitsW⟩
  · have hden : (6 : ℤ) * (b : ℤ) ≠ 0 := by
      have : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
      omega
    have h3 := prim.detB_divmod hden hX1 h3aB h6bB
    have hb3 := LapCost.bits_ediv_emod_le h3aB h6bB
    have hch : DetB (prim.paramWC (a : ℤ) (b : ℤ))
        ((3 * (a : ℤ) / (6 * (b : ℤ))).toNat) (prim.Tp E) (prim.Sp E) := by
      rw [paramWC]
      refine DetB.chain h1 hb1 ?_ ?_ ?_ ?_
      refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
      try dsimp only
      rw [dif_neg hden]
      refine DetB.chain h3 hb3 ?_ ?_ ?_ ?_
      exact DetB.pure_le _ _ _
      all_goals omega
    exact ⟨(hch.of_out (fun ω => prim.out_paramWC a b ω)), hbitsW⟩

theorem pb_paramWcutC {N E : ℕ} (h : BOK N E) (hW : (Params.ofN N).W < 2 ^ EX E) :
    prim.PB E (prim.paramWcutC (Plog N) (Params.ofN N).W ((rt23 N : ℕ) : ℤ))
      (Params.ofN N).Wcut := by
  have hE := big_E h
  have hE1 : 1 ≤ E := h.hE
  have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
  have hX1 : 1 ≤ BE E := by unfold BE; omega
  have hEE : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) E
  have h60 : 62 ≤ BE E := by unfold BE; nlinarith [hEE]
  have hx0 : (0 : ℤ) ≤ ((rt23 N : ℕ) : ℤ) := Nat.cast_nonneg _
  have hxl := lin_lt (rt23_zle h)
  have hxb : ((rt23 N : ℕ) : ℤ) + 1 ≤ 2 ^ (3 * E + 80) := by
    have h2 : (2 : ℤ) ^ (3 * E + 60) ≤ 2 ^ (3 * E + 80) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hEX1 : 1 < 2 ^ EX E := by
    have : 0 < EX E := by unfold EX; positivity
    exact Nat.one_lt_two_pow this.ne'
  have hk : (((max 1 (Params.ofN N).W : ℕ) : ℤ)) < 2 ^ EX E := by
    have : max 1 (Params.ofN N).W < 2 ^ EX E := max_lt hEX1 hW
    exact_mod_cast this
  obtain ⟨v, hv, hvb⟩ := prim.pb_paramExpNegKC (Pl := Plog N)
    (k := ((max 1 (Params.ofN N).W : ℕ) : ℤ))
    (c := ((rt23 N : ℕ) : ℤ)) (d := 2 ^ 30) hE.le (Plog_le_E h) (Nat.cast_nonneg _) hk hx0
    (by positivity) hxb (two_pow_succ_le (by norm_num))
    (by have := lin_hm (k := 1) (x := ((rt23 N : ℕ) : ℤ)) (d := 2 ^ 30) hE.le (by norm_num)
          (by norm_num) hx0 (rt23_zle h) le_rfl
        simpa using this)
  have hDB : ((2 : ℤ) ^ 30).natAbs < 2 ^ BE E := fitsBE_two_pow (by omega)
  have hb2 := LapCost.bits_int_le hDB
  have h2 := prim.detB_pow2C 30 (E := BE E) (by omega)
  have hu := prim.unitTq (x := 30) hE1 (by nlinarith)
  have hs := prim.unitSq (a := 4) (X := BE E) hE1 le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hq' := prim.Sq_le_Sp E
  have hchain : DetB (prim.paramWcutC (Plog N) (Params.ofN N).W ((rt23 N : ℕ) : ℤ)) v
      (prim.Tp E) (prim.Sp E) := by
    rw [paramWcutC]
    refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
    exact hv.mono (by omega) (by omega)
    all_goals omega
  have hvw : v = (Params.ofN N).Wcut :=
    Option.some.inj ((hchain.out fun _ => false).symm.trans (prim.out_paramWcutC h.hN _))
  subst hvw
  exact ⟨hchain, bits_nat_le_Bp' hE1 hvb⟩

/-! ### The prefix and the base pieces within budget -/

theorem fits_R1h {N E : ℕ} (h : BOK N E) :
    (R1 N + 2 ^ (P0 N - 30 - 1)).natAbs < 2 ^ BE E := by
  refine fitsXc h.hE (add_nonneg (R1_nonneg N) (by positivity)) ?_
  have h1 := R1_lt_83 h
  have h2 : (2 : ℤ) ^ (P0 N - 30 - 1) ≤ 2 ^ (3 * E + 83) :=
    two_pow_le (by have := P0_le h; omega)
  have h4 : (2 : ℤ) ^ (3 * E + 84) = 2 * 2 ^ (3 * E + 83) := by
    rw [show 3 * E + 84 = 1 + (3 * E + 83) by omega, pow_add]; ring
  have h5 : (2 : ℤ) ^ (3 * E + 84) ≤ 2 ^ Xc E :=
    two_pow_le (by unfold Xc; have := h.hE; omega)
  omega

theorem pb_paramR1C {N E : ℕ} (h : BOK N E) : prim.PB E (prim.paramR1C N) (R1 N) := by
  have hE := h.hE
  have hd : DetB (prim.paramR1C N) (R1 N)
      ((3 * lg N + 16 * lnPrec (P0 N) N 1 + 16) * (prim.C * BE E ^ 2))
      (23 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_lnDyC (P := P0 N) (U := N) (V := 1) (by norm_num) (E := BE E) le_rfl
      (lt_two_pow_lg N)
      (by have h0 := one_le_lg N
          have : (2 : ℕ) ^ 1 ≤ 2 ^ lg N := Nat.pow_le_pow_right (by norm_num) h0
          omega)
      (le_BE hE (a := 0) (b := 0) (c := 1) (d := 2) (by have := lgN_le h; omega) (by norm_num))
      (lnFixBound_one h) (lnFixRh_one h)
  refine ⟨hd.mono (prim.unitT hE ?_) (prim.unitS hE le_rfl (by norm_num)),
    bits_le_Bp hE (fits_R1 h)⟩
  have h1 := lgN_le h
  have h2 := W1_le h
  have h3 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
  nlinarith

theorem pb_paramR2C {N E : ℕ} (h : BOK N E) : prim.PB E (prim.paramR2C N (R1 N)) (R2 N) := by
  have hE := h.hE
  have hX2 : 2 ≤ BE E :=
    le_BE hE (a := 0) (b := 0) (c := 0) (d := 2) (by norm_num) (by norm_num)
  have hv1ne : ((v1 N : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_v1 N; omega)
  have hpair1 : ((strip2 (R1 N) (P0 N)).1, (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ))
      = (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ)) := by
    have e1 : ((u1 N : ℕ) : ℤ) = (strip2 (R1 N) (P0 N)).1 := u1_cast N
    have e2 : ((j1 N : ℕ) : ℤ) = (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ) := rfl
    rw [e1, e2]
  have h2 : DetB (prim.reduce2C (R1 N) (P0 N)) (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ))
      (P0 N * (3 * (prim.C * BE E ^ 2))) (6 * (BE E + 1) + prim.C * BE E) :=
    (prim.detB_reduce2C (E := BE E) (fits_R1 h)
      (lt_two_pow_BE hE (k := 2 * E + 81)
        (by have := P0_le h; have := le_two_pow (2 * E + 81); omega)
        (a := 0) (b := 0) (c := 2) (d := 81) (by omega) (by norm_num)) hX2).of_eq hpair1
  have hb2 : Sized.bits (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ)) ≤ 2 * (BE E + 1) := by
    have hu : (((u1 N : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
      fitsXc hE (by positivity) (u1_lt_Xc h)
    have := LapCost.bits_int_le hu
    have := LapCost.bits_int_le (fits_j1 h)
    show Sized.bits ((u1 N : ℕ) : ℤ) + Sized.bits ((j1 N : ℕ) : ℤ) ≤ _
    omega
  have h3 : DetB (prim.pow2C (j1 N)) (((v1 N : ℕ) : ℤ))
      (j1 N * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    (prim.detB_pow2C (j1 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82)
        (by have := j1_le N; have := P0_le h; omega) (by norm_num))).of_eq (v1_cast N).symm
  have hb3 := LapCost.bits_int_le (fits_v1 h)
  have h4 : DetB (prim.lnDyC (P0 N) ((u1 N : ℕ) : ℤ) ((v1 N : ℕ) : ℤ) hv1ne (P0 N + lg N + 3))
      (R2 N) ((3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
        * (prim.C * BE E ^ 2)) (23 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_lnDyC (P := P0 N) (U := u1 N) (V := v1 N) hv1ne (E := BE E) (one_le_v1 N)
      (lt_of_lt_of_le (u1_lt_pow h) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (lt_of_le_of_lt (v1_le N)
        (Nat.pow_lt_pow_right (by norm_num) (by have := one_le_lg N; omega)))
      (le_BE hE (a := 0) (b := 0) (c := 3) (d := 85)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
      (lnFixBound_two h) (lnFixRh_two h)
  have hx1 : P0 N * 3 + j1 N + (3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
      ≤ 2 ^ 18 * E ^ 2 := by
    have h1 := lgN_le h
    have h2 := P0_le h
    have h3 := W2_le h
    have h4 := j1_le N
    have h5 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
    nlinarith
  have hu := prim.unitT (x := P0 N * 3 + j1 N + (3 * (P0 N + lg N + 3) +
    16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)) hE hx1
  have e : (P0 N * 3 + j1 N + (3 * (P0 N + lg N + 3) +
      16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)) * (prim.C * BE E ^ 2)
      = P0 N * (3 * (prim.C * BE E ^ 2)) + j1 N * (prim.C * BE E ^ 2) +
        (3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16) *
          (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitS (a := 23) (X := BE E) hE le_rfl (by norm_num)
  have hs2 := prim.unitS (a := 6) (X := BE E) hE le_rfl (by norm_num)
  have hs3 := prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num)
  have hs4 := prim.unitS (a := 28) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  refine ⟨?_, bits_le_Bp hE (fits_R2 h)⟩
  rw [paramR2C]
  refine DetB.chain h2 hb2 ?_ ?_ ?_ ?_
  try dsimp only
  rw [Int.toNat_natCast]
  refine DetB.chain h3 hb3 ?_ ?_ ?_ ?_
  rw [dif_neg hv1ne]
  exact h4.mono (by omega) (by omega)
  all_goals omega

theorem fits_cast_lin {x : ℤ} {E : ℕ} (hE : 1 ≤ E) (hx0 : 0 ≤ x)
    (hx : x ≤ 2 ^ 31 * (3 * (E : ℤ) + 7)) : x.natAbs < 2 ^ BE E := by
  have hEE : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) E
  exact natAbs_lt_BE_of_lt hE hx0 (lin_lt hx) (by unfold BE; nlinarith [hEE])

theorem nat_lt_two_pow_BE {v E : ℕ} (hv : v ≤ BE E) : v < 2 ^ BE E :=
  lt_of_le_of_lt hv Nat.lt_two_pow_self

theorem pb_paramL2hC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramL2hC N (R2 N)) (L2num N) := by
  have hE := h.hE
  have hd : DetB (prim.paramL2hC N (R2 N)) (L2num N)
      ((2 + 2 * P0 N) * (prim.C * BE E ^ 2)) (6 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_roundDyC (P := 30) (W := P0 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82) (by have := P0_le h; omega) (by norm_num))
      (fits_R2 h) (fits_R2h h)
  refine ⟨hd.mono (prim.unitT hE ?_) (prim.unitS hE le_rfl (by norm_num)),
    bits_le_Bp hE (fits_L2num h)⟩
  have h2 := P0_le h
  have h3 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
  nlinarith

theorem fits_L1num {N E : ℕ} (h : BOK N E) : (L1num N).natAbs < 2 ^ BE E :=
  natAbs_lt_of_nonneg (L1num_nonneg N) (lt_of_lt_of_le (L1num_lt h)
    (two_pow_le (le_BE h.hE (a := 0) (b := 0) (c := 1) (d := 33)
      (by have := lgN_le h; omega) (by norm_num))))

theorem pb_paramL1hC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramL1hC N (R1 N)) (L1num N) := by
  have hE := h.hE
  have hd : DetB (prim.paramL1hC N (R1 N)) (L1num N)
      ((2 + 2 * P0 N) * (prim.C * BE E ^ 2)) (6 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_roundDyC (P := 30) (W := P0 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82) (by have := P0_le h; omega) (by norm_num))
      (fits_R1 h) (fits_R1h h)
  refine ⟨hd.mono (prim.unitT hE ?_) (prim.unitS hE le_rfl (by norm_num)),
    bits_le_Bp hE (fits_L1num h)⟩
  have h2 := P0_le h
  have h3 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
  nlinarith

theorem pb_paramPlogC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramPlogC (L2num N)) (Plog N) := by
  have hE := h.hE
  have hX1 : 1 ≤ BE E := by unfold BE; have := Nat.one_le_pow 3 E hE; omega
  have h60 : 62 ≤ BE E := by
    have hEE : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) E
    have := big_E h
    unfold BE; nlinarith
  have hp60ne : ((2 : ℤ)) ^ 60 ≠ 0 := by positivity
  have h6 : DetB (prim.mul (L2num N) (L2num N)).run (L2num N * L2num N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_L2num h) (fits_L2num h)
  have h7 : DetB (prim.mul 60 (L2num N * L2num N)).run (60 * (L2num N * L2num N))
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (by
      have : ((60 : ℤ)).natAbs < 2 ^ BE E := by
        have : (60 : ℕ) < 2 ^ 62 := by norm_num
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h60)
      exact this) (fits_L2sq h)
  have h8 : DetB (prim.pow2C 60) ((2 : ℤ) ^ 60)
      (60 * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    prim.detB_pow2C 60 (E := BE E) (by omega)
  have h9 : DetB (prim.mul 40 ((2 : ℤ) ^ 60)).run (40 * (2 : ℤ) ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (by
      have : ((40 : ℤ)).natAbs < 2 ^ BE E := by
        have : (40 : ℕ) < 2 ^ 62 := by norm_num
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h60)
      exact this) (fits_p60 hE)
  have h10 : DetB (prim.add (60 * (L2num N * L2num N)) (40 * (2 : ℤ) ^ 60)).run
      (60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_add hX1 (fits_sq60 h) (fits_c40 hE)
  have h11 : DetB (prim.divmod (-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60))
        ((2 : ℤ) ^ 60) hp60ne).run
      ((-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) / 2 ^ 60,
        (-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) % 2 ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_divmod hp60ne hX1 (by rw [Int.natAbs_neg]; exact fits_pnum h) (fits_p60 hE)
  have hb6 := LapCost.bits_int_le (fits_L2sq h)
  have hb7 := LapCost.bits_int_le (fits_sq60 h)
  have hb8 := LapCost.bits_int_le (fits_p60 hE)
  have hb9 := LapCost.bits_int_le (fits_c40 hE)
  have hb10 := LapCost.bits_int_le (fits_pnum h)
  have hb11 := LapCost.bits_ediv_emod_le (p := -(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60))
    (b := (2 : ℤ) ^ 60) (by rw [Int.natAbs_neg]; exact fits_pnum h) (fits_p60 hE)
  have hu := prim.unitT (x := 70) hE (by nlinarith)
  have e : 70 * (prim.C * BE E ^ 2) = 5 * (prim.C * BE E ^ 2) + 60 * (prim.C * BE E ^ 2) +
      5 * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitS (a := 8) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hPl : Plog N ≤ BE E := by
    have := Plog_le_E h
    have h5 := big_E h
    unfold BE
    nlinarith [Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) E,
      Nat.pow_le_pow_right (show 0 < E by omega) (show 2 ≤ 3 by norm_num)]
  refine ⟨?_, bits_nat_le_Bp' hE (nat_lt_two_pow_BE hPl)⟩
  have hch : DetB (prim.paramPlogC (L2num N))
      (-((-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) / 2 ^ 60)).toNat
      (prim.Tp E) (prim.Sp E) := by
    rw [paramPlogC]
    refine DetB.chain h6 hb6 ?_ ?_ ?_ ?_
    refine DetB.chain h7 hb7 ?_ ?_ ?_ ?_
    refine DetB.chain h8 hb8 ?_ ?_ ?_ ?_
    refine DetB.chain h9 hb9 ?_ ?_ ?_ ?_
    refine DetB.chain h10 hb10 ?_ ?_ ?_ ?_
    try dsimp only
    rw [dif_neg hp60ne]
    refine DetB.chain h11 hb11 ?_ ?_ ?_ ?_
    exact DetB.pure_le _ _ _
    all_goals omega
  exact hch.of_eq (pq_Plog N)

/-! ### The root pieces and `κ̂₀` within budget -/

theorem nat_fits_BE {v E : ℕ} (hE : 1 ≤ E) (hv : v < 2 ^ BE E) :
    (((v : ℕ) : ℤ)).natAbs < 2 ^ BE E := by simpa using hv

theorem pb_paramLam13C {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramLam13C N (R1 N) (R2 N)) ((rt N : ℕ) : ℤ) := by
  have hE := h.hE
  have hE0 := big_E h
  have hX1 : 1 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have h12 : DetB (prim.mul (R2 N) (R2 N)).run (R2 N * R2 N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_R2 h) (fits_R2 h)
  have h13 : DetB (prim.mul (R1 N) (R2 N * R2 N)).run (Anum N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    (prim.detB_mul hX1 (fits_R1 h) (fits_R2sq h)).of_eq (A_eq_Anum N)
  have h14 : DetB (prim.rootDyC 3 (Anum N) (3 * P0 N) (P0 N + 2 * lg N + 37))
      (((rt N : ℕ) : ℤ))
      ((3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2))
      (11 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_rootDyC (k := 3) (by norm_num) (Anum_nonneg N) (s := 3 * P0 N)
      (L := P0 N + 2 * lg N + 37) (E := BE E) (by have := P0_ge N; omega)
      (le_BE hE (a := 0) (b := 0) (c := 6) (d := 242) (by have := P0_le h; omega) (by norm_num))
      (fits_Anum h) (rootInput_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 12) (d := 355)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
  have hb12 := LapCost.bits_int_le (fits_R2sq h)
  have hb13 := LapCost.bits_int_le (fits_Anum h)
  have hx : 2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) ≤ 2 ^ 18 * E ^ 2 := by
    have := P0_le h; have := lgN_le h
    have h5 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
    nlinarith
  have hu := prim.unitT (x := 2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1)) hE hx
  have e : (2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1)) * (prim.C * BE E ^ 2)
      = 2 * (prim.C * BE E ^ 2) +
        (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitSq (a := 20) (X := BE E) hE le_rfl (by norm_num)
  have hq' := prim.Sq_le_Sp E
  have hs1 := prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hrt : ((rt N : ℕ) : ℤ).natAbs < 2 ^ BE E := fits_cast_lin hE (Nat.cast_nonneg _)
    (rt_zle h)
  refine ⟨?_, bits_le_Bp hE hrt⟩
  rw [paramLam13C]
  refine DetB.chain h12 hb12 ?_ ?_ ?_ ?_
  refine DetB.chain h13 hb13 ?_ ?_ ?_ ?_
  exact h14.mono (by omega) (by omega)
  all_goals omega

theorem pb_paramLam23C {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramLam23C N (R1 N) (R2 N)) ((rt23 N : ℕ) : ℤ) := by
  have hE := h.hE
  have hE0 := big_E h
  have hX1 : 1 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have hsqB : (R1 N * R1 N).natAbs < 2 ^ BE E := by
    have h1 := mul_lt_pow_add (R1_nonneg N) (R1_nonneg N) (R1_lt_83 h) (R1_lt_83 h)
    refine fitsXc hE (mul_nonneg (R1_nonneg N) (R1_nonneg N)) (lt_of_lt_of_le h1 (two_pow_le ?_))
    unfold Xc; omega
  have h12 : DetB (prim.mul (R1 N) (R1 N)).run (R1 N * R1 N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_R1 h) (fits_R1 h)
  have h13 : DetB (prim.mul (R1 N * R1 N) (R2 N)).run (Anum23 N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 hsqB (fits_R2 h)
  have h14 : DetB (prim.rootDyC 3 (Anum23 N) (3 * P0 N) (P0 N + 2 * lg N + 37))
      (((rt23 N : ℕ) : ℤ))
      ((3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2))
      (11 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_rootDyC (k := 3) (by norm_num) (Anum23_nonneg N) (s := 3 * P0 N)
      (L := P0 N + 2 * lg N + 37) (E := BE E) (by have := P0_ge N; omega)
      (le_BE hE (a := 0) (b := 0) (c := 6) (d := 242) (by have := P0_le h; omega) (by norm_num))
      (fits_Anum23 h) (rootInput23_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 12) (d := 355)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
  have hb12 := LapCost.bits_int_le hsqB
  have hb13 := LapCost.bits_int_le (fits_Anum23 h)
  have hx : 2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) ≤ 2 ^ 18 * E ^ 2 := by
    have := P0_le h; have := lgN_le h
    have h5 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
    nlinarith
  have hu := prim.unitT (x := 2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1)) hE hx
  have e : (2 * 1 + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1)) * (prim.C * BE E ^ 2)
      = 2 * (prim.C * BE E ^ 2) +
        (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitSq (a := 20) (X := BE E) hE le_rfl (by norm_num)
  have hq' := prim.Sq_le_Sp E
  have hs1 := prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hrt : ((rt23 N : ℕ) : ℤ).natAbs < 2 ^ BE E := fits_cast_lin hE (Nat.cast_nonneg _)
    (rt23_zle h)
  refine ⟨?_, bits_le_Bp hE hrt⟩
  rw [paramLam23C]
  refine DetB.chain h12 hb12 ?_ ?_ ?_ ?_
  refine DetB.chain h13 hb13 ?_ ?_ ?_ ?_
  exact h14.mono (by omega) (by omega)
  all_goals omega

theorem pb_paramUpsC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramUpsC N (R1 N) (R2 N)) ((rtU N : ℕ) : ℤ) := by
  have hE := h.hE
  have hE0 := big_E h
  have hX1 : 1 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have hR2 : R2 N ≠ 0 := (R2_pos h.hN).ne'
  have h90 : 92 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 92) (by norm_num) (by norm_num)
  have hDB : ((2 : ℤ) ^ 90).natAbs < 2 ^ BE E := fitsBE_two_pow (by omega)
  have hnB : (R1 N * 2 ^ 90).natAbs < 2 ^ BE E := by
    have h1 := mul_lt_pow_add (R1_nonneg N) (by positivity : (0 : ℤ) ≤ 2 ^ 90)
      (R1_lt_83 h) (by norm_num : (2 : ℤ) ^ 90 < 2 ^ 91)
    refine fitsXc hE (mul_nonneg (R1_nonneg N) (by positivity))
      (lt_of_lt_of_le h1 (two_pow_le ?_))
    unfold Xc; omega
  have h1' : DetB (prim.pow2C 90) ((2 : ℤ) ^ 90)
      (90 * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    prim.detB_pow2C 90 (E := BE E) (by omega)
  have h2' : DetB (prim.mul (R1 N) ((2 : ℤ) ^ 90)).run (R1 N * 2 ^ 90)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_R1 h) hDB
  have h3' : DetB (prim.divmod (R1 N * 2 ^ 90) (R2 N) hR2).run
      ((R1 N * 2 ^ 90) / R2 N, (R1 N * 2 ^ 90) % R2 N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_divmod hR2 hX1 hnB (fits_R2 h)
  have h4' : DetB (prim.rootDyC 3 (qUps N) 90 (lg N + 31)) (((rtU N : ℕ) : ℤ))
      ((90 + (lg N + 31) * (3 + 3) + 1) * (prim.C * BE E ^ 2))
      (11 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_rootDyC (k := 3) (by norm_num) (qUps_nonneg N) (s := 90)
      (L := lg N + 31) (E := BE E) (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 0) (d := 92) (by norm_num) (by norm_num))
      (fits_qUps h) (rootInputU_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 3) (d := 97) (by have := lgN_le h; omega)
        (by norm_num))
  have hb1 := LapCost.bits_int_le hDB
  have hb2 := LapCost.bits_int_le hnB
  have hb3 : Sized.bits ((R1 N * 2 ^ 90) / R2 N, (R1 N * 2 ^ 90) % R2 N) ≤ 2 * (BE E + 1) :=
    LapCost.bits_ediv_emod_le hnB (fits_R2 h)
  have hx : 90 + 2 * 1 + (90 + (lg N + 31) * (3 + 3) + 1) ≤ 2 ^ 18 * E ^ 2 := by
    have := lgN_le h
    have h5 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
    nlinarith
  have hu := prim.unitT (x := 90 + 2 * 1 + (90 + (lg N + 31) * (3 + 3) + 1)) hE hx
  have e : (90 + 2 * 1 + (90 + (lg N + 31) * (3 + 3) + 1)) * (prim.C * BE E ^ 2)
      = 90 * (prim.C * BE E ^ 2) + 2 * (prim.C * BE E ^ 2) +
        (90 + (lg N + 31) * (3 + 3) + 1) * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitSq (a := 20) (X := BE E) hE le_rfl (by norm_num)
  have hq' := prim.Sq_le_Sp E
  have hs1 := prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num)
  have hs2 := prim.unitS (a := 2) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hrt : ((rtU N : ℕ) : ℤ).natAbs < 2 ^ BE E := by
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le (rtU_le h) (Nat.pow_le_pow_right (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 1) (d := 92) (by have := lgN_le h; omega)
        (by norm_num)))
  refine ⟨?_, bits_le_Bp hE hrt⟩
  rw [paramUpsC]
  refine DetB.chain h1' hb1 ?_ ?_ ?_ ?_
  refine DetB.chain h2' hb2 ?_ ?_ ?_ ?_
  try dsimp only
  rw [dif_neg hR2]
  refine DetB.chain h3' hb3 ?_ ?_ ?_ ?_
  exact h4'.mono (by omega) (by omega)
  all_goals omega

theorem pb_paramL1qhC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.paramL1qhC N (L1num N)) ((rtL1q N : ℕ) : ℤ) := by
  have hE := h.hE
  have hE0 := big_E h
  have hX1 : 1 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have h90 : 92 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 92) (by norm_num) (by norm_num)
  have hDB : ((2 : ℤ) ^ 90).natAbs < 2 ^ BE E := fitsBE_two_pow (by omega)
  have h1' : DetB (prim.pow2C 90) ((2 : ℤ) ^ 90)
      (90 * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    prim.detB_pow2C 90 (E := BE E) (by omega)
  have h2' : DetB (prim.mul (L1num N) ((2 : ℤ) ^ 90)).run (L1sc N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_L1num h) hDB
  have h4' : DetB (prim.rootDyC 4 (L1sc N) 120 (lg N + 31)) (((rtL1q N : ℕ) : ℤ))
      ((120 + (lg N + 31) * (3 + 4) + 1) * (prim.C * BE E ^ 2))
      (11 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_rootDyC (k := 4) (by norm_num) (L1sc_nonneg N) (s := 120)
      (L := lg N + 31) (E := BE E) (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 0) (d := 122) (by norm_num) (by norm_num))
      (fits_L1sc h) (rootInputL1q_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 4) (d := 129) (by have := lgN_le h; omega)
        (by norm_num))
  have hb1 := LapCost.bits_int_le hDB
  have hb2 := LapCost.bits_int_le (fits_L1sc h)
  have hx : 90 + 1 + (120 + (lg N + 31) * (3 + 4) + 1) ≤ 2 ^ 18 * E ^ 2 := by
    have := lgN_le h
    have h5 : E ≤ E ^ 2 := Nat.le_self_pow (by norm_num) E
    nlinarith
  have hu := prim.unitT (x := 90 + 1 + (120 + (lg N + 31) * (3 + 4) + 1)) hE hx
  have e : (90 + 1 + (120 + (lg N + 31) * (3 + 4) + 1)) * (prim.C * BE E ^ 2)
      = 90 * (prim.C * BE E ^ 2) + 1 * (prim.C * BE E ^ 2) +
        (120 + (lg N + 31) * (3 + 4) + 1) * (prim.C * BE E ^ 2) := by ring
  rw [e] at hu
  have hs := prim.unitSq (a := 20) (X := BE E) hE le_rfl (by norm_num)
  have hq' := prim.Sq_le_Sp E
  have hs1 := prim.unitS (a := 1) (X := BE E) hE le_rfl (by norm_num)
  have hq := prim.Tq_le_Tp E
  have hrt : ((rtL1q N : ℕ) : ℤ).natAbs < 2 ^ BE E := fits_cast_lin hE (Nat.cast_nonneg _)
    (rtL1q_zle h)
  refine ⟨?_, bits_le_Bp hE hrt⟩
  rw [paramL1qhC]
  refine DetB.chain h1' hb1 ?_ ?_ ?_ ?_
  refine DetB.chain h2' hb2 ?_ ?_ ?_ ?_
  exact h4'.mono (by omega) (by omega)
  all_goals omega

theorem pb_halfLn2DyC {N E : ℕ} (h : BOK N E) :
    prim.PB E (prim.halfLn2DyC (Plog N)) (halfLn2Num (Plog N)) := by
  have hE := h.hE
  have hE0 := big_E h
  have hPl := Plog_le_E h
  have hEE : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) E
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE (by norm_num)
  have hlog : log2Floor 2 1 = 1 := by decide
  have hW : lnPrec (Plog N) 2 1 = 2 * Plog N + 11 := by unfold lnPrec; omega
  have hbig : 8 * lnPrec (Plog N) 2 1 + 20 < BE E := by unfold BE; rw [hW]; nlinarith
  have hlt : (2 + 2) * (2 * lnPrec (Plog N) 2 1 + 1) < BE E := by omega
  have hlf := Tuned.lnFixBound_gen (P := Plog N) (u := 2) (v := 1) (k := 2) le_rfl
    (by norm_num) (by norm_num) hlt
  have hfix : lnFix (lnPrec (Plog N) 2 1) 2 1 ≤ 2 ^ (lnPrec (Plog N) 2 1 + 1) * (1 + 1) := by
    have := lnFix_le (W := lnPrec (Plog N) 2 1) (u := 2) (v := 1) (by norm_num) (by norm_num)
    rwa [hlog] at this
  have hp2 : (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) ≤ 2 ^ (lnPrec (Plog N) 2 1 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp3 : (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 3) = 4 * 2 ^ (lnPrec (Plog N) 2 1 + 1) := by
    rw [show lnPrec (Plog N) 2 1 + 3 = (lnPrec (Plog N) 2 1 + 1) + 2 by omega, pow_add]; ring
  have hi : 0 < (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 1) := Nat.two_pow_pos _
  have hsum : lnFix (lnPrec (Plog N) 2 1) 2 1 + 2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1)
      < 2 ^ (lnPrec (Plog N) 2 1 + 3) := by omega
  have hcast : ((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
      2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) =
      ((lnFix (lnPrec (Plog N) 2 1) 2 1
        + 2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) : ℕ) : ℤ) := by
    push_cast; ring
  have hle3 : lnPrec (Plog N) 2 1 + 3 ≤ BE E := by omega
  have hRh : (((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
      2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1)).natAbs < 2 ^ BE E := by
    rw [hcast, Int.natAbs_natCast]
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num) hle3)
  have hd := prim.detB_halfLn2DyC (E := BE E) hle3 hlf hRh
  have hnum : (halfLn2Num (Plog N)).natAbs < 2 ^ BE E := by
    have h0 : 0 ≤ halfLn2Num (Plog N) := by
      unfold halfLn2Num
      exact Int.ediv_nonneg (by positivity) (by positivity)
    have h1 : halfLn2Num (Plog N) ≤ ((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
        2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) := by
      unfold halfLn2Num
      exact Int.ediv_le_self _ (by positivity)
    have h2 : (((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
        2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1)).natAbs < 2 ^ BE E := hRh
    omega
  have hx : 16 * lnPrec (Plog N) 2 1 + 24 ≤ 2 ^ 18 * E ^ 2 := by
    rw [hW]; nlinarith
  have hu := prim.unitT hE hx
  have hs := prim.unitS (a := 23) (X := BE E) hE le_rfl (by norm_num)
  exact ⟨hd.mono hu hs, bits_le_Bp hE hnum⟩

/-- A step of the telescope: the piece, then the rest, within the summed budgets. -/
theorem pbStep {α β : Type} [Sized α] {E : ℕ} {c : Comp α} {f : α → Comp β} {v : α} {w : β}
    {T S : ℕ} (hc : prim.PB E c v) (hf : DetB (f v) w T S) :
    DetB (c >>=ᶜ f) w (prim.Tp E + T) (max (prim.Sp E) (Bp E + S)) :=
  PB.bind prim hc hf

/-- The telescope step with the summed budgets: `k` pieces left, then one more. -/
theorem pbStep' {α β : Type} [Sized α] {E : ℕ} {c : Comp α} {f : α → Comp β} {v : α} {w : β}
    {k : ℕ} (hc : prim.PB E c v) (hf : DetB (f v) w (k * prim.Tp E) (prim.Sp E + k * Bp E)) :
    DetB (c >>=ᶜ f) w ((k + 1) * prim.Tp E) (prim.Sp E + (k + 1) * Bp E) :=
  (prim.pbStep hc hf).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)

open Classical in
/-- **The tail within budget**: the 23 pieces after `R₁`, `R₂`, each within `Tp`/`Sp`, hold at
most `23 Bp` bits of earlier values: time `23 Tp`, space `Sp + 23 Bp`. -/
theorem detB_paramsTailC {N E : ℕ} (h : BOK N E) :
    DetB (prim.paramsTailC N (R1 N) (R2 N)) (Params.ofN N, decide (Params.ofN N).Valid)
      (23 * prim.Tp E) (prim.Sp E + 23 * Bp E) := by
  have hMpre := prim.pb_paramMpreC h
  have hKxi := prim.pb_paramKxiC h
  have hW := (prim.pb_paramWC h.hE hMpre.2 hKxi.2)
  have hW' : prim.PB E (prim.paramWC ((Params.ofN N).Mpre : ℤ) ((Params.ofN N).Kξ : ℤ))
      (Params.ofN N).W := hW.1
  have hWcut := prim.pb_paramWcutC h (by exact hW.2)
  unfold paramsTailC
  refine prim.pbStep' (k := 22) (prim.pb_paramL2hC h) ?_
  refine prim.pbStep' (k := 21) (prim.pb_paramPlogC h) ?_
  refine prim.pbStep' (k := 20) (prim.pb_paramL1hC h) ?_
  refine prim.pbStep' (k := 19) (prim.pb_paramLam13C h) ?_
  refine prim.pbStep' (k := 18) (prim.pb_paramLam23C h) ?_
  refine prim.pbStep' (k := 17) (prim.pb_paramUpsC h) ?_
  refine prim.pbStep' (k := 16) (prim.pb_paramL1qhC h) ?_
  refine prim.pbStep' (k := 15) (prim.pb_halfLn2DyC h) ?_
  refine prim.pbStep' (k := 14) (prim.pb_paramBC h).1 ?_
  refine prim.pbStep' (k := 13) (prim.pb_paramGC h).1 ?_
  refine prim.pbStep' (k := 12) hMpre.1 ?_
  refine prim.pbStep' (k := 11) hKxi.1 ?_
  refine prim.pbStep' (k := 10) (prim.pb_paramSskewC h).1 ?_
  refine prim.pbStep' (k := 9) (prim.pb_paramMbinsC h).1 ?_
  refine prim.pbStep' (k := 8) (prim.pb_paramMwedC h).1 ?_
  refine prim.pbStep' (k := 7) (prim.pb_paramH0C h).1 ?_
  refine prim.pbStep' (k := 6) (prim.pb_paramK0C h).1 ?_
  refine prim.pbStep' (k := 5) (prim.pb_paramEgcdC h).1 ?_
  refine prim.pbStep' (k := 4) (prim.pb_paramKchC h).1 ?_
  refine prim.pbStep' (k := 3) (prim.pb_paramToutC h).1 ?_
  refine prim.pbStep' (k := 2) (prim.pb_paramMcfC h) ?_
  refine prim.pbStep' (k := 1) hW' ?_
  refine prim.pbStep' (k := 0) hWcut ?_
  rw [assemble_ofN h.hN]
  exact DetB.pure_le _ _ _

open Classical in
/-- **`paramsCoreC` within budget** (the cost of Stage 5): on `Nalg < N < 2^E`, `paramsCoreC N`
returns `(Params.ofN N, decide Valid)` in time `25 Tp(E) = 25 · 2^64 · C E⁸` and space
`Sp(E) + 25 Bp(E) = 2^31 (C+1) E³ + 25 · 2^24 E³`, and every operand it forms is below `2^{BE E}`
(`BE E = 2^22 E³`). -/
theorem detB_paramsCoreC_exact {N E : ℕ} (h : BOK N E) :
    DetB (prim.paramsCoreC N) (Params.ofN N, decide (Params.ofN N).Valid)
      (25 * prim.Tp E) (prim.Sp E + 25 * Bp E) := by
  unfold paramsCoreC
  refine prim.pbStep' (k := 24) (prim.pb_paramR1C h) ?_
  refine prim.pbStep' (k := 23) (prim.pb_paramR2C h) ?_
  exact prim.detB_paramsTailC h

open Classical in
/-- **`detB_paramsCoreC`**: `paramsCoreC` is polylogarithmic: time `2^69 · C E⁸`, space
`2^32 (C+1) E³` (the same shape as `detB_paramBCore`), with the verdict `decide Valid`. -/
theorem detB_paramsCoreC {N E : ℕ} (h : BOK N E) :
    DetB (prim.paramsCoreC N) (Params.ofN N, decide (Params.ofN N).Valid)
      (2 ^ 69 * (prim.C * E ^ 8)) (2 ^ 32 * ((prim.C + 1) * E ^ 3)) := by
  refine (prim.detB_paramsCoreC_exact h).mono ?_ ?_
  · unfold Tp; omega
  · unfold Sp Bp
    have h1 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ h.hE
    nlinarith [Nat.zero_le (prim.C * E ^ 3)]

end Primitives

end IntegerFactorization
