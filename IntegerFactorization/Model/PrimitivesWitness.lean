module

public import IntegerFactorization.CostModel
public import IntegerFactorization.Prop22Box
public import IntegerFactorization.Lattice.LLLBound

@[expose] public section

/-!
# A witness for the deterministic primitives

`detPrimitives C hC` is a `DetPrimitives` (the constant `C` and the nine deterministic fields of
`Primitives`: the eight of §2.1 and the bitwise XOR `xorVec`) for every `C ≥ 7`, so that part
of the hypothesis of `Theorem_1_1` is satisfiable (`nonempty_detPrimitives`). Each field
returns a value meeting its spec and is charged exactly its stated time and space bound
(`DetCost.full`); the only facts to prove are the specs and that each result fits in the stated
space (`DetCost.fits`). The four samplers of `Primitives` (`uniformCapped`, `uniformUncapped`,
`bernoulli`, `irredF3`) are not witnessed here.

Below, `M = max (ilg a) (ilg b) ≥ 1`. For each field: the stated bound (time; space), the
paper's page, the standard reference, the bound on the result's bits that `fits` needs, and the
`C` the `fits` proof uses. No stated bound is below the standard one cited.

* `add`: `C M`; `C M` (§2.1, PDF p. 7, whose blanket `O(n²)` is an upper bound, read at the
  standard linear cost of the reference it cites for these primitives: V. Shoup, *A Computational
  Introduction to Number Theory and Algebra*, 2nd ed., Thm 3.3(i), `O(len a + len b)`). The time
  is at most the quadratic `C M²` (`addCost_le_sq`; `DetPrimitives.addSq` is the field loosened to
  it). Bits `≤ M + 2`; `C ≥ 3` (only the space, unchanged, enters `fits`).
* `mul`: `C · ilg a · ilg b`; `C M` (§2.1, PDF p. 7, read for operands of unequal length:
  Shoup, Thm 3.3(ii), `O(len a · len b)`, which is §2.1's `O(n²)` when both operands have `n`
  bits). The time is at most the balanced `C M²` (`mulCost_le_sq`; `DetPrimitives.mulSq` is the
  field loosened to it). Bits `≤ 2M + 1`; `C ≥ 3` (only the space, unchanged, enters `fits`).
* `divmod`: `C M²`; `C M` (§2.1, PDF p. 7). Shoup, Thm 3.3(iii): `O(len b · len q)`. Bits
  `≤ 2M + 2`; `C ≥ 4`.
* `xgcd`: `C M²`; `C M` (§2.1, PDF p. 7). Shoup, Thm 4.4: `O(len a · len b)`; the coefficients
  are bounded as in Thm 4.3(vi). Bits `≤ 3M + 4`; `C ≥ 7`.
* `modpow`: `C lg e lg² m`; `C lg m` (§2.1, PDF p. 7). Shoup, §3.4, repeated squaring:
  `O(len(e) len(n)²)` (text, no theorem number). Bits `≤ 2 lg m`; `C ≥ 2`.
* `lll`: `C n⁶ lg³ B₀`; `C n³ lg B₀` (§2.1, PDF p. 7, [11, Prop. 1.26]). Lenstra–Lenstra–Lovász,
  Math. Ann. 261 (1982), Prop. 1.26 (as cited by the paper; not checked). Bits `≤ 3 n³ lg B₀`;
  `C ≥ 3`.
* `aks`: `C lg¹¹ n`; `C lg⁷ n` (§2.1, PDF pp. 7–8, [1, Thm 5.1; 2]). Agrawal–Kayal–Saxena,
  Ann. Math. 160 (2004), Thm 5.1 (p. 789): `Õ(log^{21/2} n)`, with fast multiplication (read
  against the Annals paper and confirmed exact; `O∼` is the paper's soft-O, p. 784). Bits `= 1`;
  `C ≥ 1`.
* `perfectPower`: `C lg⁴ n`; `C lg n` (§2.1, PDF p. 8). Shoup, Exercise 3.31: `O(ℓ³ len ℓ)` with
  `ℓ = len n`. Bits `≤ 5 lg n`; `C ≥ 5`.
* `xorVec`: `C n`; `C n` on two `n`-bit `𝔽₂` vectors (not in §2.1; Definition 2.1, PDF p. 7,
  counts transitions and visited cells: one pass of a multitape machine over the two inputs XORs
  them, writing the `n` result cells). Bits `= n`; `C ≥ 1`.

The Shoup numbers were checked in version 2 of the book (shoup.net). Shoup's model is a RAM, not
a multitape Turing machine; his bounds are cited as the standard values, not as proofs about
Turing machines. The `aks` bound is the one stated bound that rests on fast multiplication
(Schönhage–Strassen on a multitape machine); with schoolbook arithmetic Shoup, Thm 21.3, gives
`O(len(n)^{16.5})`. The space bound of `modpow` leaves out the exponent `e`, which is charged
where the caller holds it (`Comp.bind` charges a held value's bits). The `lll` value is the
integral LLL algorithm of `Lattice/LLLTerm.lean` (`LLL.iter`), whose output rows have
`‖b_j‖² ≤ n B₀²` (`LLL.RowsInv`), so every entry has absolute value `≤ n B₀`; that entry bound is
part of the `lll` field's postcondition (it is what the `A_adj` step needs, and the field's space
`C n³ lg B₀` is `n³` times too large to serve as one: `Primitives.detB_aadjC_of_lllV`).
-/

namespace IntegerFactorization

/-- A cost that charges exactly the stated bounds `t` and `s`. -/
def DetCost.full {α : Type} [Sized α] (v : α) (t s : ℕ) (h : Sized.bits v ≤ s) :
    DetCost v t s :=
  ⟨t, s, le_rfl, le_rfl, h⟩

namespace Witness

theorem size_le_ilg (a : ℤ) : a.natAbs.size ≤ ilg a := le_max_right _ _

theorem one_le_max_ilg (a b : ℤ) : 1 ≤ max (ilg a) (ilg b) :=
  (one_le_lg _).trans (le_max_left _ _)

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size := Nat.size_le_size h

/-- `size x ≤ k` from `x < 2 ^ k`. -/
theorem size_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : x.size ≤ k := Nat.size_le.2 h

theorem natAbs_size_le_max_left (a b : ℤ) : a.natAbs.size ≤ max (ilg a) (ilg b) :=
  (size_le_ilg a).trans (le_max_left _ _)

theorem natAbs_size_le_max_right (a b : ℤ) : b.natAbs.size ≤ max (ilg a) (ilg b) :=
  (size_le_ilg b).trans (le_max_right _ _)

/-- `|a + b|` has at most `max (ilg a) (ilg b) + 1` bits. -/
theorem natAbs_add_size_le (a b : ℤ) :
    (a + b).natAbs.size ≤ max (ilg a) (ilg b) + 1 := by
  apply size_le_of_lt_pow
  have ha := Nat.lt_size_self a.natAbs
  have hb := Nat.lt_size_self b.natAbs
  have h1 : 2 ^ a.natAbs.size ≤ 2 ^ max (ilg a) (ilg b) :=
    Nat.pow_le_pow_right (by norm_num) (natAbs_size_le_max_left a b)
  have h2 : 2 ^ b.natAbs.size ≤ 2 ^ max (ilg a) (ilg b) :=
    Nat.pow_le_pow_right (by norm_num) (natAbs_size_le_max_right a b)
  have := Int.natAbs_add_le a b
  rw [pow_succ]; omega

/-- `|a b|` has at most `2 max (ilg a) (ilg b)` bits. -/
theorem natAbs_mul_size_le (a b : ℤ) :
    (a * b).natAbs.size ≤ 2 * max (ilg a) (ilg b) := by
  apply size_le_of_lt_pow
  rw [Int.natAbs_mul, two_mul, pow_add]
  have ha := Nat.lt_size_self a.natAbs
  have hb := Nat.lt_size_self b.natAbs
  have h1 : 2 ^ a.natAbs.size ≤ 2 ^ max (ilg a) (ilg b) :=
    Nat.pow_le_pow_right (by norm_num) (natAbs_size_le_max_left a b)
  have h2 : 2 ^ b.natAbs.size ≤ 2 ^ max (ilg a) (ilg b) :=
    Nat.pow_le_pow_right (by norm_num) (natAbs_size_le_max_right a b)
  calc a.natAbs * b.natAbs < 2 ^ a.natAbs.size * 2 ^ b.natAbs.size :=
        Nat.mul_lt_mul'' ha hb
    _ ≤ _ := Nat.mul_le_mul h1 h2

/-- Addition, charged its stated bounds (`C ≥ 3`): the linear schoolbook time
`C * max (ilg a) (ilg b)`, the same space as before. -/
def add (C : ℕ) (hC : 3 ≤ C) (a b : ℤ) :
    DetCost (a + b) (C * max (ilg a) (ilg b)) (C * max (ilg a) (ilg b)) :=
  DetCost.full _ _ _ (by
    show (a + b).natAbs.size + 1 ≤ _
    have := natAbs_add_size_le a b
    have := one_le_max_ilg a b
    nlinarith)

/-- Multiplication, charged its stated bounds (`C ≥ 3`): the unbalanced schoolbook time
`C · ilg a · ilg b`, the same space as before. -/
def mul (C : ℕ) (hC : 3 ≤ C) (a b : ℤ) :
    DetCost (a * b) (C * ilg a * ilg b) (C * max (ilg a) (ilg b)) :=
  DetCost.full _ _ _ (by
    show (a * b).natAbs.size + 1 ≤ _
    have := natAbs_mul_size_le a b
    have := one_le_max_ilg a b
    nlinarith)

/-- Division with remainder, charged its stated bounds (`C ≥ 4`). -/
def divmod (C : ℕ) (hC : 4 ≤ C) (a b : ℤ) (hb : b ≠ 0) :
    DetCost (a / b, a % b) (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b)) :=
  DetCost.full _ _ _ (by
    show ((a / b).natAbs.size + 1) + ((a % b).natAbs.size + 1) ≤ _
    have hq : (a / b).natAbs ≤ a.natAbs := Int.natAbs_ediv_le_natAbs a b
    have hr : (a % b).natAbs ≤ b.natAbs := by
      have h0 := Int.emod_nonneg a hb
      have h1 := Int.emod_lt a hb
      omega
    have := (size_le_of_le hq).trans (natAbs_size_le_max_left a b)
    have := (size_le_of_le hr).trans (natAbs_size_le_max_right a b)
    have := one_le_max_ilg a b
    nlinarith)

/-- Modular exponentiation, charged its stated bounds (`C ≥ 2`). -/
def modpow (C : ℕ) (hC : 2 ≤ C) (a e m : ℕ) (hm : 2 ≤ m) (_ : a < m) :
    DetCost (a ^ e % m) (C * lg e * lg m ^ 2) (C * lg m) :=
  DetCost.full _ _ _ (by
    show (a ^ e % m).size + 1 ≤ _
    have h1 : (a ^ e % m).size ≤ lg m :=
      (size_le_of_le (Nat.mod_lt _ (by omega)).le).trans (le_max_right _ _)
    have := one_le_lg m
    nlinarith)

/-- The AKS primality test, charged its stated bounds (`C ≥ 1`). -/
def aks (C : ℕ) (hC : 1 ≤ C) (n : ℕ) (_ : 2 ≤ n) :
    DetCost (decide (Nat.Prime n)) (C * lg n ^ 11) (C * lg n ^ 7) :=
  DetCost.full _ _ _ (by
    show 1 ≤ _
    have : 1 ≤ lg n ^ 7 := Nat.one_le_pow _ _ (one_le_lg n)
    nlinarith)

/-- A perfect-power witness `(m, k)` of `n ≥ 2` has `m ≤ n` and `k < n`. -/
theorem le_of_pow_eq {m k n : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (h : m ^ k = n) : m ≤ n ∧ k < n := by
  have hm : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [zero_pow (by omega)] at h; omega
    · rw [zero_add, one_pow] at h; omega
    · omega
  refine ⟨h ▸ Nat.le_self_pow (by omega) m, ?_⟩
  calc k < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ m ^ k := Nat.pow_le_pow_left hm k
    _ = n := h

open Classical in
/-- The perfect-power check: some `(m, k)` with `k ≥ 2` and `mᵏ = n`, or `none` if there is none;
charged its stated bounds (`C ≥ 5`). -/
noncomputable def perfectPower (C : ℕ) (hC : 5 ≤ C) (n : ℕ) (hn : 2 ≤ n) :
    DetPrim (α := Option (ℕ × ℕ)) (fun v => (v = none ↔ ¬ ∃ m k, 2 ≤ k ∧ m ^ k = n) ∧
        ∀ m k, v = some (m, k) → 2 ≤ k ∧ m ^ k = n)
      (C * lg n ^ 4) (C * lg n) :=
  if h : ∃ m k, 2 ≤ k ∧ m ^ k = n then
    { val := some (h.choose, h.choose_spec.choose)
      spec := ⟨by simp [h], fun m k hv => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact h.choose_spec.choose_spec⟩
      cost := DetCost.full _ _ _ (by
        show 1 + ((h.choose.size + 1) + (h.choose_spec.choose.size + 1)) ≤ _
        obtain ⟨hk, he⟩ := h.choose_spec.choose_spec
        obtain ⟨hm, hkn⟩ := le_of_pow_eq hn hk he
        have h1 : h.choose.size ≤ lg n := (size_le_of_le hm).trans (le_max_right _ _)
        have h2 : h.choose_spec.choose.size ≤ lg n :=
          (size_le_of_le hkn.le).trans (le_max_right _ _)
        have := one_le_lg n
        nlinarith) }
  else
    { val := none
      spec := ⟨by simp [h], fun m k hv => by simp at hv⟩
      cost := DetCost.full _ _ _ (by
        show 1 + 0 ≤ _
        have := one_le_lg n
        nlinarith) }

/-- Bézout coefficients of `a, b` reduced to `0 ≤ s < |b / gcd a b|` when `b ≠ 0`: from
`Int.gcdA`, `Int.gcdB` (`s₀ a + t₀ b = g`), `s = s₀ mod (b/g)` and `t = t₀ + ⌊s₀ / (b/g)⌋ (a/g)`. -/
def xgcdVal (a b : ℤ) : ℕ × ℤ × ℤ :=
  if b = 0 then (a.natAbs, a.sign, 0)
  else (Int.gcd a b, Int.gcdA a b % (b / Int.gcd a b),
    Int.gcdB a b + Int.gcdA a b / (b / Int.gcd a b) * (a / Int.gcd a b))

theorem xgcdVal_spec (a b : ℤ) :
    (xgcdVal a b).1 = Int.gcd a b ∧
      (xgcdVal a b).2.1 * a + (xgcdVal a b).2.2 * b = (xgcdVal a b).1 := by
  unfold xgcdVal
  split_ifs with hb
  · subst hb
    refine ⟨by simp, ?_⟩
    simp
  · refine ⟨rfl, ?_⟩
    dsimp only
    set g : ℤ := ((Int.gcd a b : ℕ) : ℤ)
    set b' := b / g
    set a' := a / g
    set k := Int.gcdA a b / b'
    have hs : Int.gcdA a b % b' = Int.gcdA a b - b' * k := Int.emod_def _ _
    have ha : a = g * a' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
    have hb' : b = g * b' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
    have hbez : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    rw [hs]
    linear_combination -hbez + k * a' * hb' - k * b' * ha

/-- The extended Euclidean gcd, charged its stated bounds (`C ≥ 7`). -/
def xgcd (C : ℕ) (hC : 7 ≤ C) (a b : ℤ) :
    DetPrim (α := ℕ × ℤ × ℤ) (fun v => v.1 = Int.gcd a b ∧ v.2.1 * a + v.2.2 * b = v.1)
      (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b)) where
  val := xgcdVal a b
  spec := xgcdVal_spec a b
  cost := DetCost.full _ _ _ (by
    show ((xgcdVal a b).1.size + 1) +
      (((xgcdVal a b).2.1.natAbs.size + 1) + ((xgcdVal a b).2.2.natAbs.size + 1)) ≤ _
    have hM := one_le_max_ilg a b
    have hA := natAbs_size_le_max_left a b
    have hB := natAbs_size_le_max_right a b
    -- `|t| ≤ |a| + 1` has at most `M + 1` bits
    have hsucc : (a.natAbs + 1).size ≤ max (ilg a) (ilg b) + 1 := by
      apply size_le_of_lt_pow
      have := Nat.lt_size_self a.natAbs
      have : 2 ^ a.natAbs.size ≤ 2 ^ max (ilg a) (ilg b) := Nat.pow_le_pow_right (by norm_num) hA
      rw [pow_succ]; omega
    have hspec := (xgcdVal_spec a b).2
    unfold xgcdVal at hspec ⊢
    split_ifs at hspec ⊢ with hb
    · subst hb
      have : (a.sign).natAbs.size ≤ 1 := by
        rcases Int.sign_trichotomy a with h | h | h <;> simp [h]
      simp only [Int.natAbs_zero, Nat.size_zero]
      nlinarith
    · dsimp only
      set g : ℤ := ((Int.gcd a b : ℕ) : ℤ) with hg
      have hgpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right a hb
      have hgle : Int.gcd a b ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.2 hb)
      have hb'ne : b / g ≠ 0 := by
        intro h0
        have : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
        rw [h0, mul_zero] at this; exact hb this
      have hb'le : (b / g).natAbs ≤ b.natAbs := Int.natAbs_ediv_le_natAbs b g
      set s := Int.gcdA a b % (b / g)
      set t := Int.gcdB a b + Int.gcdA a b / (b / g) * (a / g)
      have hs0 : 0 ≤ s := Int.emod_nonneg _ hb'ne
      have hs1 : s < (b / g).natAbs := Int.emod_lt _ hb'ne
      have hsb : s.natAbs ≤ b.natAbs := by omega
      have hst : s * a + t * b = g := hspec
      have htb : |t| * |b| ≤ |b| * (|a| + 1) := by
        have e : t * b = g - s * a := by linarith
        have h1 : |t * b| ≤ |g| + |s| * |a| := by
          rw [e, ← abs_mul]; exact abs_sub _ _
        have hgb : |g| ≤ |b| := by
          rw [hg, Int.abs_natCast, Int.abs_eq_natAbs]; exact_mod_cast hgle
        have hsb' : |s| ≤ |b| := by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hsb
        rw [abs_mul] at h1
        nlinarith [abs_nonneg a]
      have ht : t.natAbs ≤ a.natAbs + 1 := by
        have hbpos : 0 < |b| := abs_pos.2 hb
        have : |t| ≤ |a| + 1 := by nlinarith
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
        omega
      have h1 : (Int.gcd a b).size ≤ max (ilg a) (ilg b) := (size_le_of_le hgle).trans hB
      have h2 : s.natAbs.size ≤ max (ilg a) (ilg b) := (size_le_of_le hsb).trans hB
      have h3 : t.natAbs.size ≤ max (ilg a) (ilg b) + 1 := (size_le_of_le ht).trans hsucc
      nlinarith)

/-! ### LLL -/

/-- `ℤ`-independent rows of a square integer matrix have nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent {n : ℕ} (w : Fin n → Fin n → ℤ)
    (hli : LinearIndependent ℤ w) : (Matrix.of w).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hv
  funext i
  refine Fintype.linearIndependent_iff.1 hli v ?_ i
  rw [← hvM]; funext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- The rows `0, …, n-1` of a row sequence, as the range of a `Fin n`-indexed family. -/
theorem range_fin_eq_image {m n : ℕ} (c : ℕ → Fin m → ℤ) :
    Set.range (fun j : Fin n => c j) = c '' Set.Iio n := by
  ext x; constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- The run stops only when no size reduction is pending. -/
theorem findSize_eq_none {m n : ℕ} {bz : ℕ → Fin m → ℤ} (h : LLL.stepO n bz = none) :
    LLL.findSize n bz = none := by
  unfold LLL.stepO at h
  cases hs : LLL.findSize n bz with
  | none => rfl
  | some p => rw [hs] at h; obtain ⟨j, i⟩ := p; simp at h

/-- The rows of `w`, padded by zero rows to a row sequence `ℕ → ℤⁿ`. -/
def padRows {n : ℕ} (w : Fin n → Fin n → ℤ) : ℕ → Fin n → ℤ :=
  fun i => if h : i < n then w ⟨i, h⟩ else 0

theorem padRows_fin {n : ℕ} (w : Fin n → Fin n → ℤ) (j : Fin n) : padRows w j = w j := by
  simp [padRows]

/-- The output of the integral LLL algorithm (`LLL.iter`, run for `LLL.stepBound` steps) on the
rows of `w`. -/
noncomputable def lllOut {n : ℕ} (w : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun j => LLL.iter n (LLL.stepBound n (LLL.pot n (padRows w)).toNat) (padRows w) j

/-- LLL reduction, charged its stated bounds (`C ≥ 3`): the value is `lllOut w`. -/
noncomputable def lll (C : ℕ) (hC : 3 ≤ C) (n : ℕ) (hn : 1 ≤ n) (w : Fin n → Fin n → ℤ)
    (hli : LinearIndependent ℤ w) (B₀ : ℕ) (hB₀ : 2 ≤ B₀)
    (hw : ∀ j, ∑ i, w j i ^ 2 ≤ (B₀ : ℤ) ^ 2) :
    DetPrim (α := Fin n → Fin n → ℤ)
      (fun b => Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range w) ∧
        ReducedBasis b ∧ ∀ j i, (b j i).natAbs ≤ n * B₀)
      (C * n ^ 6 * lg B₀ ^ 3) (C * n ^ 3 * lg B₀) := by
  have hP : LLL.Pos n (padRows w) := by
    refine LLL.Pos_of_li ?_
    have e : (fun i : Fin n => LLL.bR (padRows w) i) = fun i =>
        (WithLp.toLp 2 (fun s => (w i s : ℝ)) : EuclideanSpace ℝ (Fin n)) := by
      funext i; simp only [LLL.bR, LLL.toE, padRows_fin]
    rw [e]; exact real_li_of_det w (det_ne_zero_of_linearIndependent w hli)
  obtain ⟨hstop, -, hlat, hred⟩ := LLL.lll_correct hP
  set out := LLL.iter n (LLL.stepBound n (LLL.pot n (padRows w)).toNat) (padRows w) with hout
  -- every output row has `‖b_j‖² ≤ n B₀²`, so every entry has `|b_ji| ≤ n B₀`
  have hent : ∀ j i : Fin n, (lllOut w j i).natAbs ≤ n * B₀ := by
    have hB1 : 1 ≤ B₀ ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hrow : ∀ j < n, ‖LLL.bR (padRows w) j‖ ^ 2 ≤ ((B₀ ^ 2 : ℕ) : ℝ) := by
      intro j hj
      have e : LLL.bR (padRows w) j = LLL.toE (w ⟨j, hj⟩) := by
        simp [LLL.bR, padRows, hj]
      rw [e, EuclideanSpace.norm_sq_eq]
      have := hw ⟨j, hj⟩
      have : (∑ i, ((w ⟨j, hj⟩ i : ℤ) : ℝ) ^ 2) ≤ ((B₀ : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
      simpa [LLL.toE] using this
    have hI : LLL.Inv n (B₀ ^ 2) out :=
      LLL.iter_inv (LLL.Inv n (B₀ ^ 2)) (fun _ _ h hs => LLL.Inv_step hB1 h hs) _ _
        (LLL.Inv_init hB1 hP hrow)
    have hR := hI.rows
    simp only [LLL.RowsInv, findSize_eq_none hstop] at hR
    intro j i
    have h1 := LLL.abs_coord_le (out j) i
    have h2 := hR j j.2
    have h3 : ((lllOut w j i : ℤ) : ℝ) ^ 2 ≤ ((n * B₀ : ℕ) : ℝ) ^ 2 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have e1 : ‖LLL.bR out j‖ = ‖LLL.toE (out j)‖ := rfl
      have e2 : lllOut w j i = out j i := rfl
      rw [e1] at h2; rw [e2]
      push_cast at h2 ⊢
      have hB : (0 : ℝ) ≤ (B₀ : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have h4 := sq_le_sq.1 h3
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n * B₀ : ℕ) : ℝ))] at h4
    have : ((lllOut w j i).natAbs : ℝ) ≤ ((n * B₀ : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h4
    exact_mod_cast this
  have hsize : ∀ j i : Fin n, (lllOut w j i).natAbs.size ≤ n + lg B₀ := by
    intro j i
    apply size_le_of_lt_pow
    calc (lllOut w j i).natAbs ≤ n * B₀ := hent j i
      _ < 2 ^ n * 2 ^ lg B₀ := Nat.mul_lt_mul'' Nat.lt_two_pow_self
          ((Nat.lt_size_self B₀).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
      _ = 2 ^ (n + lg B₀) := (pow_add _ _ _).symm
  refine ⟨lllOut w, ⟨?_, hred, hent⟩, DetCost.full _ _ _ ?_⟩
  · -- the lattice is kept
    have e1 : Set.range (lllOut w) = out '' Set.Iio n := range_fin_eq_image out
    have e2 : Set.range w = padRows w '' Set.Iio n := by
      rw [← range_fin_eq_image]; congr 1; funext j; exact (padRows_fin w j).symm
    rw [e1, e2]; exact hlat
  · show ∑ j : Fin n, ∑ i : Fin n, ((lllOut w j i).natAbs.size + 1) ≤ _
    calc ∑ j : Fin n, ∑ i : Fin n, ((lllOut w j i).natAbs.size + 1)
        ≤ ∑ _j : Fin n, ∑ _i : Fin n, (n + lg B₀ + 1) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
            have := hsize j i; omega
      _ = n * (n * (n + lg B₀ + 1)) := by simp
      _ ≤ C * n ^ 3 * lg B₀ := by
        have hL := one_le_lg B₀
        have h1 : n + lg B₀ + 1 ≤ 3 * (n * lg B₀) := by nlinarith
        calc n * (n * (n + lg B₀ + 1)) ≤ n * (n * (3 * (n * lg B₀))) := by
              apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ h1
          _ = 3 * n ^ 3 * lg B₀ := by ring
          _ ≤ C * n ^ 3 * lg B₀ := by
              apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hC

/-- The bitwise XOR of two `n`-bit `𝔽₂` vectors, charged its stated bounds (`C ≥ 1`). -/
def xorVec (C : ℕ) (hC : 1 ≤ C) {n : ℕ} (u v : Fin n → ZMod 2) :
    DetCost (u + v) (C * n) (C * n) :=
  DetCost.full _ _ _ (by
    change ∑ _i : Fin n, (1 : ℕ) ≤ C * n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact Nat.le_mul_of_pos_left n hC)

end Witness

/-- The deterministic primitives (§2.1 and `xorVec`), each charged exactly its stated bounds, for
any `C ≥ 7`. -/
noncomputable def detPrimitives (C : ℕ) (hC : 7 ≤ C) : DetPrimitives where
  C := C
  add := Witness.add C (by omega)
  mul := Witness.mul C (by omega)
  divmod := Witness.divmod C (by omega)
  xgcd := Witness.xgcd C hC
  modpow := Witness.modpow C (by omega)
  lll := Witness.lll C (by omega)
  aks := Witness.aks C (by omega)
  perfectPower := Witness.perfectPower C (by omega)
  xorVec := Witness.xorVec C (by omega)

/-- The deterministic part of `Primitives` is satisfiable. -/
theorem nonempty_detPrimitives : Nonempty DetPrimitives := ⟨detPrimitives 7 le_rfl⟩

end IntegerFactorization
