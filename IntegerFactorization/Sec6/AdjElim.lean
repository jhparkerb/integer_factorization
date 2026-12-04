module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-!
# `A_adj = N B⁻¹` by exact (fraction-free) Gaussian elimination

PDF p. 30, proof of Lemma 4.2(2): "compute `A_adj := N B_lat⁻¹ ∈ ℤ^{(d+1)×(d+1)}` by exact
Gaussian elimination in deterministic `(ln N)^{O(1)}` time and `O(d³ ln N)` space".

This file is the value level of that computation: Gauss–Jordan elimination on `[B | I]` kept in
integers (fraction-free, Bareiss' form), and its correctness. The computation in the cost model
(`Primitives.aadjC`, `Sec6/LatticeDraw.lean`) runs exactly these steps with the §2.1 primitives.

## The elimination
The state is `(D, U, V)`: the last pivot `D` and the two halves of the eliminated `[B | I]`. Pass
`k` (column `k`) looks for a row `r` that is zero in the columns `< k` (a row not yet used as a
pivot) with `U r k ≠ 0`. If there is none, `det B = 0` (`det_eq_zero_of_no_pivot`) and the
elimination stops (`none`). Otherwise row `r` is kept and every other row `i` becomes
`(D' X_i − U_{ik} X_r) / D` in both halves, `D' = U_{rk}` the new pivot; the division is exact.
After the `n` passes, column `l` of `U` is `D` times a unit vector at one row `j`, and row `j` of
`V` is `±adj(B)_l` with `D = ±det B`; the readout returns `N V_{js} / D`.

## Why it is right: the pivot matrix
With `piv j = some c` when row `j` is the pivot of column `c`, let `W` be the matrix whose column
`j` is column `c` of `B` (a pivot row) or the unit vector `e_j` (a row not yet used). After pass
`k` the state is `D = det W`, `V = adj W`, `U = adj W · B` (`ElimInv`); the next pass replaces one
unit column of `W` by a column of `B`, and the row operation turns `adj W` into the adjugate of the
new `W` (`elimInv_step`). So every entry is a determinant of a matrix with entries from `B`, `0`
and `1` (Hadamard-type bound, `Matrix.det_le`): `ElimInv.natAbs_lt`. At the end `W` is `B` with its
columns permuted (`readV_of_inv`).

## Statements
* `readV_elimV`: the readout of the elimination is `N adj(B) / det B` (Lean's `Int.ediv`, `0`
  when `det B = 0`).
* `elimV_inv`: every state the elimination passes through satisfies `ElimInv` (or is `none`, with
  `det B = 0`); `ElimInv.natAbs_lt`: its entries are below `2^{n² + e n + e + n + 1}` when the
  entries of `B` are below `2^e`.
-/

namespace IntegerFactorization

namespace AdjElim

open Matrix

variable {n : ℕ}

/-- The state of the elimination: the last pivot `D` and the two halves `U`, `V` of `[B | I]`. -/
abbrev ElimSt (n : ℕ) : Type := ℤ × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)

/-- The pivot of column `k`: the first row `r` that is zero in the columns `< k` (a row not yet
used as a pivot) with `U r k ≠ 0`. -/
def pivotRow (U : Fin n → Fin n → ℤ) (k : ℕ) (hk : k < n) : Option (Fin n) :=
  (List.finRange n).find? fun r =>
    decide ((∀ c : Fin n, (c : ℕ) < k → U r c = 0) ∧ U r ⟨k, hk⟩ ≠ 0)

/-- The fraction-free row operation of one pass: row `r` kept, row `i ≠ r` replaced by
`(D' X_i − u_i X_r) / D`. -/
def rowOp (D D' : ℤ) (u : Fin n → ℤ) (r : Fin n) (X : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i c => if i = r then X r c else (D' * X i c + -(u i * X r c)) / D

/-- Pass `k` of the elimination (column `k`); `none` when no pivot exists (then `det B = 0`). -/
def passV (k : ℕ) : Option (ElimSt n) → Option (ElimSt n)
  | none => none
  | some (D, U, V) =>
    if hk : k < n then
      match pivotRow U k hk with
      | none => none
      | some r => some (U r ⟨k, hk⟩, rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r U,
          rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r V)
    else some (D, U, V)

/-- The initial state `(1, B, I)`. -/
def initSt (B : Fin n → Fin n → ℤ) : ElimSt n := (1, B, fun i j => if i = j then 1 else 0)

/-- The state after the `n` passes. -/
def elimV (B : Fin n → Fin n → ℤ) : Option (ElimSt n) :=
  (List.range n).foldl (fun s k => passV k s) (some (initSt B))

/-- The row whose entry in column `l` is nonzero (the pivot row of column `l`). -/
def readRow (U : Fin n → Fin n → ℤ) (l : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (U j l ≠ 0)

/-- The pivot row of column `l` (`l` itself if there is none). -/
def rowOf (U : Fin n → Fin n → ℤ) (l : Fin n) : Fin n := (readRow U l).getD l

/-- The sign `±1` of the pivot permutation `l ↦ rowOf U l`: the product over the pairs `i < j` of
`−1` for an inversion (comparisons and a product of signs). -/
def pivSign (U : Fin n → Fin n → ℤ) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, if rowOf U i < rowOf U j then 1 else -1

/-- The readout: row `l` of the result is `ε N V_j / (ε D)`, `j` the pivot row of column `l` and
`ε` the sign of the pivot permutation (so `ε D = det B` and `ε V_j` is row `l` of `adj B`). -/
def readV (N : ℕ) : Option (ElimSt n) → Fin n → Fin n → ℤ
  | none => fun _ _ => 0
  | some (D, U, V) => fun l => match readRow U l with
    | none => fun _ => 0
    | some j => fun s => pivSign U * ((N : ℤ) * V j s) / (pivSign U * D)

/-! ### The invariant -/

/-- The pivot matrix: column `j` is column `c` of `B` if row `j` is the pivot of column `c`,
else the unit vector `e_j`. -/
def pivMat (B : Matrix (Fin n) (Fin n) ℤ) (piv : Fin n → Option (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun s j => match piv j with
    | some c => B s c
    | none => if s = j then 1 else 0

/-- The columns `< k` have one pivot row each, and no other column has one. -/
structure PivOK (k : ℕ) (piv : Fin n → Option (Fin n)) : Prop where
  lt : ∀ j c, piv j = some c → (c : ℕ) < k
  surj : ∀ c : Fin n, (c : ℕ) < k → ∃ j, piv j = some c
  inj : ∀ j j' c, piv j = some c → piv j' = some c → j = j'

/-- The state after `k` passes: `D = det W ≠ 0`, `V = adj W`, `U = adj W · B`, `W` the pivot
matrix. -/
structure ElimInv (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (piv : Fin n → Option (Fin n))
    (st : ElimSt n) : Prop where
  pivOK : PivOK k piv
  det_eq : st.1 = (pivMat B piv).det
  det_ne : st.1 ≠ 0
  adj_eq : ∀ i j, st.2.2 i j = (pivMat B piv).adjugate i j
  mul_eq : ∀ i j, st.2.1 i j = ((pivMat B piv).adjugate * B) i j

theorem pivMat_none (B : Matrix (Fin n) (Fin n) ℤ) : pivMat B (fun _ => none) = 1 := by
  ext s j
  simp [pivMat, Matrix.one_apply]

theorem elimInv_init (B : Matrix (Fin n) (Fin n) ℤ) :
    ElimInv B 0 (fun _ => none) (initSt B) where
  pivOK := ⟨fun _ _ h => (by cases h), fun _ hc => absurd hc (Nat.not_lt_zero _),
    fun _ _ _ h => (by cases h)⟩
  det_eq := by simp [initSt, pivMat_none]
  det_ne := one_ne_zero
  adj_eq := fun i j => by simp [initSt, pivMat_none, Matrix.adjugate_one, Matrix.one_apply]
  mul_eq := fun i j => by simp [initSt, pivMat_none, Matrix.adjugate_one]

/-- Column `c` of `U` is `D e_j`, `j` the pivot row of `c`. -/
theorem ElimInv.col_pivot {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ} {piv : Fin n → Option (Fin n)}
    {st : ElimSt n} (h : ElimInv B k piv st) {j c : Fin n} (hj : piv j = some c) (i : Fin n) :
    st.2.1 i c = if i = j then st.1 else 0 := by
  rw [h.mul_eq, h.det_eq]
  have hc := congrFun (congrFun (Matrix.adjugate_mul (pivMat B piv)) i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hc ⊢
  have hcol : ∀ t, B t c = pivMat B piv t j := fun t => by simp [pivMat, hj]
  simp only [hcol, hc]
  split_ifs <;> simp

/-- A row is zero in the columns `< k` iff it is not a pivot row. -/
theorem ElimInv.free_iff {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ} {piv : Fin n → Option (Fin n)}
    {st : ElimSt n} (h : ElimInv B k piv st) (r : Fin n) :
    (∀ c : Fin n, (c : ℕ) < k → st.2.1 r c = 0) ↔ piv r = none := by
  constructor
  · intro hf
    rcases hr : piv r with _ | c
    · rfl
    · have h1 := h.col_pivot hr r
      rw [ite_eq_left rfl, hf c (h.pivOK.lt r c hr)] at h1
      exact absurd h1.symm h.det_ne
  · intro hr c hc
    obtain ⟨j, hj⟩ := h.pivOK.surj c hc
    rw [h.col_pivot hj r, ite_eq_right]
    rintro rfl
    rw [hr] at hj
    cases hj

theorem pivMat_update (B : Matrix (Fin n) (Fin n) ℤ) (piv : Fin n → Option (Fin n)) (r : Fin n)
    (c : Fin n) :
    pivMat B (Function.update piv r (some c)) = (pivMat B piv).updateCol r (fun s => B s c) := by
  ext s j
  by_cases hj : j = r
  · subst hj; simp [pivMat]
  · simp [pivMat, hj]

theorem PivOK.update {k : ℕ} {piv : Fin n → Option (Fin n)} (h : PivOK k piv) {r : Fin n}
    (hr : piv r = none) (kk : Fin n) (hkk : (kk : ℕ) = k) :
    PivOK (k + 1) (Function.update piv r (some kk)) where
  lt j c hj := by
    by_cases hjr : j = r
    · subst hjr
      rw [Function.update_self, Option.some.injEq] at hj
      subst hj; omega
    · rw [Function.update_of_ne hjr] at hj
      have := h.lt j c hj; omega
  surj c hc := by
    by_cases hck : (c : ℕ) = k
    · refine ⟨r, ?_⟩
      rw [Function.update_self, Option.some.injEq]
      exact Fin.ext (by omega)
    · obtain ⟨j, hj⟩ := h.surj c (by omega)
      have hjr : j ≠ r := by rintro rfl; rw [hr] at hj; cases hj
      exact ⟨j, by rw [Function.update_of_ne hjr]; exact hj⟩
  inj j j' c hj hj' := by
    by_cases hjr : j = r <;> by_cases hj'r : j' = r
    · rw [hjr, hj'r]
    · subst hjr
      rw [Function.update_self, Option.some.injEq] at hj
      subst hj
      rw [Function.update_of_ne hj'r] at hj'
      have := h.lt _ _ hj'; omega
    · subst hj'r
      rw [Function.update_self, Option.some.injEq] at hj'
      subst hj'
      rw [Function.update_of_ne hjr] at hj
      have := h.lt _ _ hj; omega
    · rw [Function.update_of_ne hjr] at hj
      rw [Function.update_of_ne hj'r] at hj'
      exact h.inj j j' c hj hj'

/-- **One pass keeps the invariant**: with a pivot `r` (not yet a pivot row, `U r k ≠ 0`), the
row operation gives the adjugate of the new pivot matrix, whose determinant is `U r k`. -/
theorem elimInv_step {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ} {piv : Fin n → Option (Fin n)}
    {D : ℤ} {U V : Fin n → Fin n → ℤ} (h : ElimInv B k piv (D, U, V)) (hk : k < n) {r : Fin n}
    (hr : piv r = none) (hu : U r ⟨k, hk⟩ ≠ 0) :
    ElimInv B (k + 1) (Function.update piv r (some ⟨k, hk⟩))
      (U r ⟨k, hk⟩, rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r U,
        rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r V) := by
  set kk : Fin n := ⟨k, hk⟩
  set W := pivMat B piv
  set W' := pivMat B (Function.update piv r (some kk))
  set D' := U r kk
  set u : Fin n → ℤ := fun i => U i kk
  have hW' : W' = W.updateCol r (fun s => B s kk) := pivMat_update B piv r kk
  have hD : D = W.det := h.det_eq
  have hD0 : D ≠ 0 := h.det_ne
  have hV : ∀ i j, V i j = W.adjugate i j := h.adj_eq
  have hU : ∀ i j, U i j = (W.adjugate * B) i j := h.mul_eq
  have hVW : ∀ i j, ∑ t, V i t * W t j = if i = j then D else 0 := by
    intro i j
    have := congrFun (congrFun (Matrix.adjugate_mul W) i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    simp only [hV, this, hD]
    split_ifs <;> simp
  have hVW' : ∀ i j, ∑ t, V i t * W' t j = if j = r then u i else if i = j then D else 0 := by
    intro i j
    rw [hW']
    by_cases hj : j = r
    · simp only [Matrix.updateCol_apply, hj, ite_true]
      simp only [u, hU, Matrix.mul_apply, hV]
    · simp only [Matrix.updateCol_apply, hj, ite_false]
      exact hVW i j
  have hdet' : W'.det = D' := by
    rw [hW', ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp only [Matrix.mulVec, dotProduct, D', hU, Matrix.mul_apply, kk]
  have hur : u r = D' := rfl
  -- `Z = D adj W'`, entrywise
  set Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i c =>
    if i = r then D * V r c else D' * V i c - u i * V r c
  have hZW : Z * W' = (D * D') • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp only [Matrix.mul_apply, Z, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hi : i = r
    · subst hi
      simp only [ite_true]
      rw [show ∑ t, D * V i t * W' t j = D * ∑ t, V i t * W' t j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring, hVW']
      by_cases hj : j = i
      · simp [hj, hur]
      · simp [hj, Ne.symm hj]
    · simp only [hi, ite_false]
      rw [show ∑ t, (D' * V i t - u i * V r t) * W' t j =
          D' * ∑ t, V i t * W' t j - u i * ∑ t, V r t * W' t j by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring, hVW', hVW']
      by_cases hj : j = r
      · subst hj; simp [hi, hur]; ring
      · simp only [hj, ite_false, Ne.symm hj]
        split_ifs <;> ring
  have hZ : Z = D • W'.adjugate := by
    have h1 : (Z - D • W'.adjugate) * W' = 0 := by
      rw [Matrix.sub_mul, hZW, Matrix.smul_mul, Matrix.adjugate_mul, hdet', smul_smul, sub_self]
    have h2 : D' • (Z - D • W'.adjugate) = 0 := by
      have h3 := congrArg (· * W'.adjugate) h1
      simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hdet', Matrix.zero_mul, Matrix.mul_smul,
        Matrix.mul_one] at h3
      exact h3
    rw [smul_eq_zero] at h2
    exact sub_eq_zero.1 (h2.resolve_left hu)
  have hZij : ∀ i c, Z i c = D * W'.adjugate i c := fun i c => by
    rw [hZ]; rfl
  have hadj' : ∀ i c, rowOp D D' u r V i c = W'.adjugate i c := by
    intro i c
    have h1 := hZij i c
    simp only [Z, Matrix.of_apply] at h1
    unfold rowOp
    by_cases hi : i = r
    · subst hi
      simp only [ite_true] at h1 ⊢
      exact mul_left_cancel₀ hD0 h1
    · simp only [hi, ite_false] at h1 ⊢
      rw [← sub_eq_add_neg, h1, Int.mul_ediv_cancel_left _ hD0]
  refine ⟨h.pivOK.update hr kk rfl, hdet'.symm, hu, hadj', fun i c => ?_⟩
  show rowOp D D' u r U i c = (W'.adjugate * B) i c
  have hsum : ∀ i', ∑ t, V i' t * B t c = U i' c := fun i' => by
    simp only [hU, Matrix.mul_apply, hV]
  unfold rowOp
  by_cases hi : i = r
  · subst hi
    simp only [ite_true, Matrix.mul_apply, ← hadj', rowOp, ite_true]
    exact (hsum i).symm
  · simp only [hi, ite_false]
    have key : D' * U i c + -(u i * U r c) = D * (W'.adjugate * B) i c := by
      rw [← hsum i, ← hsum r, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := hZij i t
      simp only [Z, Matrix.of_apply, hi, ite_false] at h1
      rw [← mul_assoc D, ← h1]
      ring
    rw [key, Int.mul_ediv_cancel_left _ hD0]

theorem pivotRow_some {U : Fin n → Fin n → ℤ} {k : ℕ} {hk : k < n} {r : Fin n}
    (h : pivotRow U k hk = some r) :
    (∀ c : Fin n, (c : ℕ) < k → U r c = 0) ∧ U r ⟨k, hk⟩ ≠ 0 := by
  unfold pivotRow at h
  simpa using List.find?_some h

theorem pivotRow_none {U : Fin n → Fin n → ℤ} {k : ℕ} {hk : k < n}
    (h : pivotRow U k hk = none) (r : Fin n) :
    ¬ ((∀ c : Fin n, (c : ℕ) < k → U r c = 0) ∧ U r ⟨k, hk⟩ ≠ 0) := by
  unfold pivotRow at h
  simpa using List.find?_eq_none.1 h r (List.mem_finRange r)

/-- **No pivot in column `k` means `det B = 0`**: column `k` of `B` is then a combination of the
pivot columns `< k`. -/
theorem det_eq_zero_of_no_pivot {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ}
    {piv : Fin n → Option (Fin n)} {D : ℤ} {U V : Fin n → Fin n → ℤ}
    (h : ElimInv B k piv (D, U, V)) (hk : k < n) (hno : ∀ r, piv r = none → U r ⟨k, hk⟩ = 0) :
    B.det = 0 := by
  set kk : Fin n := ⟨k, hk⟩
  set W := pivMat B piv
  set u : Fin n → ℤ := fun i => U i kk
  have hu : ∀ j, u j = ∑ t, W.adjugate j t * B t kk := fun j => by
    rw [show u j = (W.adjugate * B) j kk from h.mul_eq j kk, Matrix.mul_apply]
  have hWu : ∀ s, ∑ j, W s j * u j = D * B s kk := by
    intro s
    calc ∑ j, W s j * u j = ∑ t, (∑ j, W s j * W.adjugate j t) * B t kk := by
          simp only [hu, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ t, (if s = t then D else 0) * B t kk := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have := congrFun (congrFun (Matrix.mul_adjugate W) s) t
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
          rw [this, ← h.det_eq]
          split_ifs <;> simp
      _ = D * B s kk := by simp
  set x : Fin n → ℤ := fun c =>
    (if c = kk then D else 0) - ∑ j, (if piv j = some c then u j else 0)
  have hx0 : x ≠ 0 := by
    intro hx
    have h1 := congrFun hx kk
    have hs : ∑ j, (if piv j = some kk then u j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_right]
        intro hj
        have := h.pivOK.lt j kk hj
        simp [kk] at this
    simp only [x, hs, sub_zero, Pi.zero_apply] at h1
    exact h.det_ne h1
  have hBx : B *ᵥ x = 0 := by
    funext s
    have hj : ∀ j, ∑ c, (if piv j = some c then B s c * u j else 0) = W s j * u j := by
      intro j
      rcases hpj : piv j with _ | c0
      · simp [W, pivMat, hpj, u, hno j hpj]
      · simp [W, pivMat, hpj]
    simp only [Matrix.mulVec, dotProduct, x, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hj j, hWu]
    ring
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx0, hBx⟩

/-- **The readout after the `n` passes** is `N adj(B) / det B`: the pivot matrix is `B` with its
columns permuted. -/
theorem readV_of_inv {B : Matrix (Fin n) (Fin n) ℤ} {piv : Fin n → Option (Fin n)}
    {st : ElimSt n} (h : ElimInv B n piv st) (N : ℕ) :
    readV N (some st) = fun l s => (N : ℤ) * B.adjugate l s / B.det := by
  obtain ⟨D, U, V⟩ := st
  choose τ hτ using fun c : Fin n => h.pivOK.surj c c.2
  have hτinj : Function.Injective τ := fun c c' hcc => by
    have h1 := hτ c
    rw [hcc, hτ c'] at h1
    exact (Option.some.inj h1).symm
  set e : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)
  have he : ∀ c, e c = τ c := fun _ => rfl
  set W := pivMat B piv
  have hWB : W.submatrix id e = B := by
    ext s c
    simp [W, pivMat, he, hτ c]
  have hdet : B.det = Equiv.Perm.sign e * W.det := by
    have := Matrix.det_permute' e W
    rw [Int.cast_id, hWB] at this
    exact this
  have hadj : ∀ l s, B.adjugate l s = Equiv.Perm.sign e * W.adjugate (τ l) s := by
    intro l s
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    have hp := Matrix.det_permute' e (W.updateRow s (Pi.single (τ l) 1))
    rw [Int.cast_id] at hp
    rw [← hp]
    congr 1
    ext s' c
    simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, id, he]
    split_ifs
    · simp only [Pi.single_apply, hτinj.eq_iff]
    · rw [← hWB]; rfl
  have hread : ∀ l, readRow U l = some (τ l) := by
    intro l
    have hcol : ∀ i, U i l = if i = τ l then D else 0 := fun i => h.col_pivot (hτ l) i
    unfold readRow
    rcases hf : (List.finRange n).find? (fun j => decide (U j l ≠ 0)) with _ | j
    · have := List.find?_eq_none.1 hf (τ l) (List.mem_finRange _)
      simp [hcol, h.det_ne] at this
    · have h1 := List.find?_some hf
      simp only [hcol, ne_eq, decide_eq_true_eq] at h1
      split_ifs at h1 with hj
      · rw [hj]
      · exact absurd rfl h1
  have hsign : pivSign U = ((Equiv.Perm.sign e : ℤˣ) : ℤ) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi e, Units.coe_prod]
    unfold pivSign
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [rowOf, hread, Option.getD_some, he]
    split_ifs <;> simp
  funext l s
  simp only [readV, hread]
  rw [show V (τ l) s = W.adjugate (τ l) s from h.adj_eq _ _,
    show D = W.det from h.det_eq, hdet, hadj, hsign]
  congr 1
  ring

/-- The states the passes go through: `none` with `det B = 0`, or `ElimInv` after `k` passes. -/
def Reach (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (s : Option (ElimSt n)) : Prop :=
  (s = none ∧ B.det = 0) ∨ ∃ piv st, s = some st ∧ ElimInv B k piv st

theorem reach_passV {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ} (hk : k < n)
    {s : Option (ElimSt n)} (h : Reach B k s) : Reach B (k + 1) (passV k s) := by
  rcases h with ⟨rfl, hd⟩ | ⟨piv, ⟨D, U, V⟩, rfl, hi⟩
  · exact Or.inl ⟨rfl, hd⟩
  · simp only [passV, hk, ↓reduceDIte]
    rcases hp : pivotRow U k hk with _ | r
    · refine Or.inl ⟨rfl, det_eq_zero_of_no_pivot hi hk fun r hr => ?_⟩
      have h1 := pivotRow_none hp r
      have h2 : ∀ c : Fin n, (c : ℕ) < k → U r c = 0 := (hi.free_iff r).2 hr
      by_contra h3
      exact h1 ⟨h2, h3⟩
    · obtain ⟨h1, h2⟩ := pivotRow_some hp
      exact Or.inr ⟨_, _, rfl, elimInv_step hi hk ((hi.free_iff r).1 h1) h2⟩

theorem reach_foldl {B : Matrix (Fin n) (Fin n) ℤ} :
    ∀ (m x : ℕ) (s : Option (ElimSt n)), x + m ≤ n → Reach B x s →
      Reach B (x + m) ((List.range' x m).foldl (fun s k => passV k s) s)
  | 0, x, s, _, h => by simpa using h
  | m + 1, x, s, hm, h => by
    rw [List.range'_succ, List.foldl_cons, show x + (m + 1) = (x + 1) + m by omega]
    exact reach_foldl m (x + 1) _ (by omega) (reach_passV (by omega) h)

/-- **The elimination's states** (`elimV`): after the `n` passes, `none` with `det B = 0`, or a
state satisfying `ElimInv B n`. -/
theorem elimV_inv (B : Matrix (Fin n) (Fin n) ℤ) : Reach B n (elimV B) := by
  have := reach_foldl (B := B) n 0 (some (initSt B)) (by omega)
    (Or.inr ⟨_, _, rfl, elimInv_init B⟩)
  rw [zero_add] at this
  unfold elimV
  rwa [List.range_eq_range']

/-- **Correctness of the elimination**: its readout is `N adj(B) / det B`. -/
theorem readV_elimV (N : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    readV N (elimV B) = fun l s => (N : ℤ) * B.adjugate l s / B.det := by
  rcases elimV_inv B with ⟨h, hd⟩ | ⟨piv, st, h, hi⟩
  · rw [h, hd]
    funext l s
    simp [readV]
  · rw [h]
    exact readV_of_inv hi N

/-! ### Sizes -/

/-- The sign of the pivot permutation is `±1`. -/
theorem natAbs_pivSign (U : Fin n → Fin n → ℤ) : (pivSign U).natAbs = 1 := by
  unfold pivSign
  refine Finset.prod_induction _ (fun x : ℤ => x.natAbs = 1)
    (fun a b ha hb => by rw [Int.natAbs_mul, ha, hb]) rfl fun i _ => ?_
  refine Finset.prod_induction _ (fun x : ℤ => x.natAbs = 1)
    (fun a b ha hb => by rw [Int.natAbs_mul, ha, hb]) rfl fun j _ => ?_
  split_ifs <;> rfl

theorem natAbs_pivMat_le {B : Matrix (Fin n) (Fin n) ℤ} {e : ℕ}
    (hB : ∀ i j, (B i j).natAbs < 2 ^ e) (piv : Fin n → Option (Fin n)) (s j : Fin n) :
    |pivMat B piv s j| ≤ 2 ^ e := by
  simp only [pivMat, Matrix.of_apply]
  rcases piv j with _ | c
  · split_ifs
    · simp only [abs_one]; exact one_le_pow₀ (by norm_num)
    · simp only [abs_zero]; positivity
  · rw [Int.abs_eq_natAbs]; exact_mod_cast (hB s c).le

theorem natAbs_det_le {M : Matrix (Fin n) (Fin n) ℤ} {e : ℕ} (hM : ∀ i j, |M i j| ≤ 2 ^ e) :
    M.det.natAbs ≤ n.factorial * 2 ^ (e * n) := by
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hM
  simp only [Fintype.card_fin, AbsoluteValue.abs_apply, nsmul_eq_mul] at hdet
  have : (|M.det| : ℤ) ≤ ((n.factorial * 2 ^ (e * n) : ℕ) : ℤ) := by
    push_cast; rw [pow_mul]; exact hdet
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem natAbs_adjugate_le {M : Matrix (Fin n) (Fin n) ℤ} {e : ℕ}
    (hM : ∀ i j, |M i j| ≤ 2 ^ e) (j s : Fin n) :
    (M.adjugate j s).natAbs ≤ n.factorial * 2 ^ (e * n) := by
  rw [Matrix.adjugate_apply]
  refine natAbs_det_le fun i k => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp only [abs_one]; exact one_le_pow₀ (by norm_num)
    · simp only [abs_zero]; positivity
  · exact hM i k

/-- The bit bound `n² + e n + e + n + 1` of the elimination's entries, for entries of `B` below
`2^e`. -/
def elimExp (n e : ℕ) : ℕ := n * n + e * n + e + n + 1

theorem factorial_mul_lt {n e : ℕ} : n.factorial * 2 ^ (e * n) < 2 ^ (n * n + e * n + 1) := by
  have hfac : n.factorial ≤ 2 ^ (n * n) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  calc n.factorial * 2 ^ (e * n) ≤ 2 ^ (n * n) * 2 ^ (e * n) := Nat.mul_le_mul_right _ hfac
    _ < 2 ^ (n * n) * 2 ^ (e * n) * 2 := by
        have : 0 < 2 ^ (n * n) * 2 ^ (e * n) := by positivity
        omega
    _ = 2 ^ (n * n + e * n + 1) := by rw [pow_succ, pow_add]

/-- **The entries of a state are below `2^{elimExp n e}`** when the entries of `B` are below
`2^e`: `D = det W`, `V = adj W` are determinants of matrices with entries from `B`, `0`, `1`
(`Matrix.det_le`), and `U = adj W · B`. -/
theorem ElimInv.natAbs_lt {B : Matrix (Fin n) (Fin n) ℤ} {k : ℕ} {piv : Fin n → Option (Fin n)}
    {st : ElimSt n} (h : ElimInv B k piv st) {e : ℕ} (hB : ∀ i j, (B i j).natAbs < 2 ^ e) :
    st.1.natAbs < 2 ^ elimExp n e ∧ (∀ i j, (st.2.1 i j).natAbs < 2 ^ elimExp n e) ∧
      ∀ i j, (st.2.2 i j).natAbs < 2 ^ elimExp n e := by
  have hW := natAbs_pivMat_le hB piv
  have hmono : 2 ^ (n * n + e * n + 1) ≤ 2 ^ elimExp n e :=
    Nat.pow_le_pow_right (by norm_num) (by unfold elimExp; omega)
  have hadj : ∀ i j, ((pivMat B piv).adjugate i j).natAbs ≤ n.factorial * 2 ^ (e * n) :=
    natAbs_adjugate_le hW
  refine ⟨?_, fun i j => ?_, fun i j => ?_⟩
  · rw [h.det_eq]
    exact lt_of_lt_of_le (lt_of_le_of_lt (natAbs_det_le hW) factorial_mul_lt) hmono
  · rw [h.mul_eq, Matrix.mul_apply]
    calc (∑ t, (pivMat B piv).adjugate i t * B t j).natAbs
        ≤ ∑ t, ((pivMat B piv).adjugate i t * B t j).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _t : Fin n, n.factorial * 2 ^ (e * n) * 2 ^ e := Finset.sum_le_sum fun t _ => by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hadj i t) (hB t j).le
      _ = n * (n.factorial * 2 ^ (e * n) * 2 ^ e) := by simp
      _ < 2 ^ n * (2 ^ (n * n + e * n + 1) * 2 ^ e) := by
          have h1 : n.factorial * 2 ^ (e * n) * 2 ^ e < 2 ^ (n * n + e * n + 1) * 2 ^ e :=
            Nat.mul_lt_mul_of_pos_right factorial_mul_lt (by positivity)
          calc n * (n.factorial * 2 ^ (e * n) * 2 ^ e)
              ≤ 2 ^ n * (n.factorial * 2 ^ (e * n) * 2 ^ e) :=
                Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
            _ < 2 ^ n * (2 ^ (n * n + e * n + 1) * 2 ^ e) :=
                Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 ^ elimExp n e := by
          unfold elimExp; rw [← pow_add, ← pow_add]; congr 1; ring
  · rw [h.adj_eq]
    exact lt_of_lt_of_le (lt_of_le_of_lt (hadj i j) factorial_mul_lt) hmono

end AdjElim

end IntegerFactorization
