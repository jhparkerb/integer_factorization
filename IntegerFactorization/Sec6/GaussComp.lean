module

public import IntegerFactorization.Sec6.Gauss
public import IntegerFactorization.Sec6.Step3
public import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Step 4's `𝔽₂` linear algebra from the bitwise XOR (Definition 6.1, Step 4, PDF p. 46)

Step 4 (PDF p. 46): "By deterministic `𝔽₂` Gaussian elimination on the `D_row × R_tot` matrix
`[v_{m₁}, …, v_{m_{R_tot}}]` (`R_tot = D_row + 3`), compute 3 linearly independent
right-nullspace vectors `x⁽¹⁾, x⁽²⁾, x⁽³⁾ ∈ 𝔽₂^{R_tot}`. For each nonzero `λ ∈ 𝔽₂³ \ {0}` …, set
`x := ∑_{s=1}^3 λ_s x⁽ˢ⁾`".

Both are built here from the model's bitwise XOR of two stored `𝔽₂` vectors (`prim.xorVec`,
`C n` time and `C n` space on `n`-bit vectors, Definition 2.1, PDF p. 7), with the tests of one
stored bit, the loop control and the data movement uncharged (`docs/costs.md` §A).

* `gaussC`: `Gauss.gaussKernel` (Sec6/Gauss.lean) as a computation. Column `i` of the `R` columns
  (each a vector of `𝔽₂^D`) is reduced against the pivots found so far (`reduceC`): a pivot whose
  column holds a `1` is added, by two XORs, to the reduced vector (`D` bits) and to its recorded
  combination (`R` bits) (`redStepC`); then the column becomes a pivot or a null vector (`stepC`).
  The overwrite loop `Comp.iterate` holds the elimination state (the pivots and null vectors).
  `detB_gaussC`: value `Gauss.gaussKernel V`, time `≤ R · R · (C D + C R)`, space
  `≤ R (2(D + R) + 1) + 2 + (C + 2)(D + R)` on every coin sequence; `detB_gaussC_of_le`: for
  `R, D ≤ R_t`, time `≤ 2C R_t³` and space `≤ (2C + 9) R_t² + 2`, the paper's `O(R_tot³)` time
  (PDF p. 49) and `O(R_tot²)` space (PDF p. 47). In Step 4, `R` is the number of accepted
  records and `D = D_row = R_tot − 3`, both `≤ R_tot`.
* `xvecC`: `x = ∑_s λ_s x⁽ˢ⁾` (`Phase.xvec`) by at most three XORs of `R` bits
  (`detB_xvecC`: time `≤ 3 C R`, space `≤ (C + 1) R`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

/-- A position `i < n` is stored as the number `i`. -/
instance {n : ℕ} : Sized (Fin n) := ⟨fun i => Sized.bits (i : ℕ)⟩

/-- A computation with a deterministic bound returns on every coin sequence. -/
theorem Comp.DetB.returns {α : Type} {c : Comp α} {v : α} {t s : ℕ} (h : Comp.DetB c v t s) :
    c.Returns := fun ω => by
  obtain ⟨q, hq, -, -⟩ := h.eq_some ω
  simp [hq]

namespace Gauss

variable {R D : ℕ}

/-- A pivot is stored as its column index, its reduced vector and its combination. -/
instance : Sized (Piv R D) :=
  ⟨fun p => Sized.bits p.col + (Sized.bits p.row + Sized.bits p.comb)⟩

/-- A stored vector of `𝔽₂ⁿ` has `n` bits. -/
theorem bits_f2vec {n : ℕ} (u : Fin n → ZMod 2) : Sized.bits u = n := by
  change ∑ _i : Fin n, (1 : ℕ) = n
  simp

theorem bits_fin_le {n : ℕ} (i : Fin n) : Sized.bits i ≤ n + 1 := by
  change (i : ℕ).size + 1 ≤ n + 1
  have : (i : ℕ).size ≤ n := Nat.size_le.2 (i.2.trans Nat.lt_two_pow_self)
  omega

theorem bits_piv_le (p : Piv R D) : Sized.bits p ≤ 2 * (D + R) + 1 := by
  change Sized.bits p.col + (Sized.bits p.row + Sized.bits p.comb) ≤ _
  have := bits_fin_le p.col
  rw [bits_f2vec, bits_f2vec]
  omega

theorem bits_null_le (k : Fin R × (Fin R → ZMod 2)) : Sized.bits k ≤ 2 * (D + R) + 1 := by
  change Sized.bits k.1 + Sized.bits k.2 ≤ _
  have := bits_fin_le k.1
  rw [bits_f2vec]
  omega

/-- The elimination state after `k` columns has at most `k (2(D + R) + 1) + 2` bits. -/
theorem bits_state_le (st : State R D) :
    Sized.bits st ≤ (st.1.length + st.2.length) * (2 * (D + R) + 1) + 2 := by
  change Sized.bits st.1 + Sized.bits st.2 ≤ _
  have h1 := LapCost.bits_list_le (l := st.1) fun p _ => bits_piv_le p
  have h2 := LapCost.bits_list_le (l := st.2) fun k _ => bits_null_le (D := D) k
  rw [Nat.add_mul]
  omega

/-- `step` adds one pivot or one null vector. -/
theorem length_step (V : Fin R → Fin D → ZMod 2) (st : State R D) (i : Fin R) :
    (step V st i).1.length + (step V st i).2.length = st.1.length + st.2.length + 1 := by
  unfold step recordCol
  split <;> simp <;> omega

end Gauss

namespace PhaseC

open Gauss

variable (prim : Primitives) {R D : ℕ}

/-- One reduction step of `Gauss.reduce` (`redStep`): if the reduced vector `v` has a `1` at the
pivot's column (a test of one stored bit, uncharged), `v ← v ⊕ row` and `c ← c ⊕ comb`, two
bitwise XORs (`prim.xorVec`, on `D` and on `R` bits). -/
@[glue_allow ZMod.decidableEq rBit]
noncomputable def redStepC (p : Piv R D) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    Comp ((Fin D → ZMod 2) × (Fin R → ZMod 2)) :=
  if vc.1 p.col = 0 then Comp.pure vc
  else (prim.xorVec vc.1 p.row).run >>=ᶜ fun v =>
    (prim.xorVec vc.2 p.comb).run >>=ᶜ fun c => Comp.pure (v, c)

/-- `Gauss.reduce`: the overwrite loop of `redStepC` over the pivots, in order. -/
noncomputable def reduceC (ps : List (Piv R D)) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    Comp ((Fin D → ZMod 2) × (Fin R → ZMod 2)) :=
  Comp.iterate (redStepC prim) ps vc

/-- `Gauss.step`, processing column `i`: reduce `(V_i, e_i)` against the pivots (`reduceC`), then
record a pivot or a null vector (`Gauss.recordCol`: a scan for the first `1`, uncharged). -/
@[glue_allow Gauss.recordCol rRecord,
  glue_allow Pi.single rUnit,
  glue_allow instDecidableEqFin rUnit]
noncomputable def stepC (V : Fin R → Fin D → ZMod 2) (i : Fin R) (st : State R D) :
    Comp (State R D) :=
  reduceC prim st.1 (V i, Pi.single i 1) >>=ᶜ fun vc => Comp.pure (recordCol st i vc)

/-- One pass of the column loop: column `n` if `n < R` (`Gauss.run`). -/
noncomputable def colPassC (V : Fin R → Fin D → ZMod 2) (n : ℕ) (st : State R D) :
    Comp (State R D) :=
  if h : n < R then stepC prim V ⟨n, h⟩ st else Comp.pure st

/-- `Gauss.run V R`: the overwrite loop of `colPassC` over the columns `0, …, R − 1`. -/
noncomputable def runC (V : Fin R → Fin D → ZMod 2) : Comp (State R D) :=
  Comp.iterate (colPassC prim V) (List.range R) ([], [])

/-- **Gaussian elimination** (Step 4, PDF p. 46) from the bitwise XOR: `Gauss.gaussKernel V`,
the first three null vectors found (`runC`, then `Gauss.firstThree`). Time `≤ 2C R_tot³`,
space `≤ (2C + 9) R_tot² + 2` (`detB_gaussC_of_le`). -/
@[glue_allow Gauss.firstThree rMove]
noncomputable def gaussC (V : Fin R → Fin D → ZMod 2) : Comp (Option (Fin 3 → Fin R → ZMod 2)) :=
  runC prim V >>=ᶜ fun st => Comp.pure (firstThree st.2)

/-- The time bound of `gaussC`: `R` columns, each reduced against at most `R` pivots by two XORs
of `D` and `R` bits. -/
def gaussTime (C R D : ℕ) : ℕ := R * (R * (C * D + C * R))

/-- The space bound of `gaussC`: the elimination state (at most `R` pivots and null vectors of at
most `2(D + R) + 1` bits each, and the two list ends), with the reduced pair and its XOR. -/
def gaussSpace (C R D : ℕ) : ℕ := R * (2 * (D + R) + 1) + 2 + (C + 2) * (D + R)

theorem detB_redStepC (p : Piv R D) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    Comp.DetB (redStepC prim p vc) (redStep vc p) (prim.C * D + prim.C * R)
      ((prim.C + 1) * (D + R)) := by
  unfold redStepC redStep
  split_ifs with h
  · exact (Comp.detB_pure vc).mono (Nat.zero_le _) (Nat.zero_le _)
  · have h2 : Comp.DetB ((prim.xorVec vc.2 p.comb).run >>=ᶜ fun c => Comp.pure (vc.1 + p.row, c))
        (vc.1 + p.row, vc.2 + p.comb) (prim.C * R) ((prim.C + 1) * R) :=
      (prim.xorVec vc.2 p.comb).detB.bind_le (Comp.detB_pure _) (by omega) (by
        rw [bits_f2vec]
        have := Nat.le_mul_of_pos_left R (Nat.succ_pos prim.C)
        exact max_le (by nlinarith) (by nlinarith))
    refine (prim.xorVec vc.1 p.row).detB.bind_le h2 le_rfl ?_
    rw [bits_f2vec]
    refine max_le (by nlinarith) (by nlinarith)

theorem detB_reduceC (ps : List (Piv R D)) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    Comp.DetB (reduceC prim ps vc) (reduce ps vc) (ps.length * (prim.C * D + prim.C * R))
      ((prim.C + 2) * (D + R)) := by
  have := Comp.DetB.iterate (step := redStepC prim) (fun p vc => redStep vc p) (fun _ _ => True)
    ps.length (prim.C * D + prim.C * R) ((prim.C + 2) * (D + R))
    (fun k p vc _ _ => ⟨trivial, _, detB_redStepC prim p vc, by
      change Sized.bits vc.1 + Sized.bits vc.2 + _ ≤ _
      rw [bits_f2vec, bits_f2vec]; nlinarith⟩) ps 0 vc (by omega) trivial
  exact this

theorem detB_stepC (V : Fin R → Fin D → ZMod 2) (i : Fin R) (st : State R D) :
    Comp.DetB (stepC prim V i st) (step V st i) (st.1.length * (prim.C * D + prim.C * R))
      ((prim.C + 2) * (D + R)) :=
  (detB_reduceC prim st.1 (V i, Pi.single i 1)).bind_le (Comp.detB_pure _) (by omega) (by
    rw [show Sized.bits (reduce st.1 (V i, Pi.single i 1)) = D + R by
      change Sized.bits (reduce st.1 (V i, Pi.single i 1)).1 +
        Sized.bits (reduce st.1 (V i, Pi.single i 1)).2 = D + R
      rw [bits_f2vec, bits_f2vec]]
    exact max_le le_rfl (by nlinarith))

/-- The column loop computes `Gauss.run`. -/
theorem run_eq_foldl (V : Fin R → Fin D → ZMod 2) (n : ℕ) :
    run V n = (List.range n).foldl
      (fun st y => if h : y < R then step V st ⟨y, h⟩ else st) ([], []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

theorem detB_runC (V : Fin R → Fin D → ZMod 2) :
    Comp.DetB (runC prim V) (run V R) (gaussTime prim.C R D)
      (R * (2 * (D + R) + 1) + 2 + (prim.C + 2) * (D + R)) := by
  have := Comp.DetB.iterate_range' (step := colPassC prim V)
    (fun y st => if h : y < R then step V st ⟨y, h⟩ else st)
    (fun y st => st.1.length + st.2.length = y) R (R * (prim.C * D + prim.C * R))
    (R * (2 * (D + R) + 1) + 2 + (prim.C + 2) * (D + R))
    (fun y st hy hst => by
      simp only [hy, dite_true]
      refine ⟨by rw [length_step]; omega, (prim.C + 2) * (D + R), ?_, ?_⟩
      · unfold colPassC; simp only [hy, dite_true]
        exact (detB_stepC prim V ⟨y, hy⟩ st).mono
          (Nat.mul_le_mul_right _ (by omega)) le_rfl
      · have h1 := bits_state_le st
        have h2 : (st.1.length + st.2.length) * (2 * (D + R) + 1) ≤ R * (2 * (D + R) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega) R 0 ([], []) (by omega) rfl
  rw [← List.range_eq_range', ← run_eq_foldl] at this
  exact this

/-- **Gaussian elimination from the bitwise XOR** (Step 4, PDF p. 46): `gaussC V` returns
`Gauss.gaussKernel V` on every coin sequence, in time `≤ R · R · (C D + C R)` and space
`≤ R (2(D + R) + 1) + 2 + (C + 2)(D + R)` (`R` columns in `𝔽₂^D`). -/
theorem detB_gaussC (V : Fin R → Fin D → ZMod 2) :
    Comp.DetB (gaussC prim V) (gaussKernel V) (gaussTime prim.C R D)
      (gaussSpace prim.C R D) := by
  have hI := inv_run V R le_rfl
  refine (detB_runC prim V).bind_le (Comp.detB_pure _) (by omega) ?_
  have := bits_state_le (run V R)
  rw [hI.count] at this
  unfold gaussSpace
  exact max_le le_rfl (by omega)

theorem gaussTime_le (C : ℕ) {R D Rt : ℕ} (hR : R ≤ Rt) (hD : D ≤ Rt) :
    gaussTime C R D ≤ 2 * C * Rt ^ 3 := by
  unfold gaussTime
  have h1 : C * D + C * R ≤ 2 * C * Rt := by nlinarith
  calc R * (R * (C * D + C * R)) ≤ Rt * (Rt * (2 * C * Rt)) :=
        Nat.mul_le_mul hR (Nat.mul_le_mul hR h1)
    _ = 2 * C * Rt ^ 3 := by ring

theorem gaussSpace_le (C : ℕ) {R D Rt : ℕ} (hR : R ≤ Rt) (hD : D ≤ Rt) :
    gaussSpace C R D ≤ (2 * C + 9) * Rt ^ 2 + 2 := by
  unfold gaussSpace
  have h1 : Rt ≤ Rt ^ 2 := by nlinarith
  have h2 : R * (2 * (D + R) + 1) ≤ Rt * (4 * Rt + 1) :=
    Nat.mul_le_mul hR (by omega)
  have h3 : (C + 2) * (D + R) ≤ (C + 2) * (2 * Rt) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **Gaussian elimination in `O(R_tot³)` time and `O(R_tot²)` space** (PDF p. 49: "Gaussian
elimination takes `O(R_tot³)`"; p. 47: "Step 4 performs Gaussian elimination in `O(R_tot²)` …
space"): for `R` columns in `𝔽₂^D` with `R, D ≤ R_t`, time `≤ 2C R_t³` and space
`≤ (2C + 9) R_t² + 2`. -/
theorem detB_gaussC_of_le (V : Fin R → Fin D → ZMod 2) {Rt : ℕ} (hR : R ≤ Rt) (hD : D ≤ Rt) :
    Comp.DetB (gaussC prim V) (gaussKernel V) (2 * prim.C * Rt ^ 3)
      ((2 * prim.C + 9) * Rt ^ 2 + 2) :=
  (detB_gaussC prim V).mono (gaussTime_le prim.C hR hD) (gaussSpace_le prim.C hR hD)

theorem meas_gaussC (V : Fin R → Fin D → ZMod 2) : (gaussC prim V).Meas := by
  refine Comp.meas_bind (Comp.meas_iterate _ (fun n st => ?_) _ _) fun _ => Comp.meas_pure _
  unfold colPassC
  split
  · refine Comp.meas_bind (Comp.meas_iterate _ (fun p vc => ?_) _ _) fun _ => Comp.meas_pure _
    unfold redStepC
    split
    · exact Comp.meas_pure _
    · exact Comp.meas_bind (DetCost.meas_run _) fun _ =>
        Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _
  · exact Comp.meas_pure _

theorem ok_gaussC (V : Fin R → Fin D → ZMod 2) : (gaussC prim V).Ok :=
  ⟨meas_gaussC prim V, (detB_gaussC prim V).returns⟩

/-! ### `x = ∑_s λ_s x⁽ˢ⁾` -/

/-- One pass of `xvecC` for `s`: if `λ_s = 1`, `acc ← acc ⊕ x⁽ˢ⁾` (a bitwise XOR of `R` bits,
`prim.xorVec`); the test of the bit `λ_s` is uncharged. -/
@[glue_allow ZMod.decidableEq rBit]
noncomputable def xvecPass (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) (s : Fin 3)
    (acc : Fin R → ZMod 2) : Comp (Fin R → ZMod 2) :=
  if lam s = 0 then Comp.pure acc else (prim.xorVec acc (xs s)).run

/-- **`x = ∑_{s=1}^3 λ_s x⁽ˢ⁾`** (Step 4, PDF p. 46) from the zero vector by at most three bitwise
XORs (an overwrite loop of `xvecPass`). -/
noncomputable def xvecC (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) :
    Comp (Fin R → ZMod 2) :=
  Comp.iterate (xvecPass prim xs lam) (List.finRange 3) 0

/-- `xvecC` returns `xvec xs lam` in time `≤ 3 C R` and space `≤ (C + 1) R`. -/
theorem detB_xvecC (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) :
    Comp.DetB (xvecC prim xs lam) (xvec xs lam) (3 * (prim.C * R)) ((prim.C + 1) * R) := by
  have := Comp.DetB.iterate (step := xvecPass prim xs lam)
    (fun s acc => if lam s = 0 then acc else acc + xs s) (fun _ _ => True) 3 (prim.C * R)
    ((prim.C + 1) * R)
    (fun k s acc _ _ => ⟨trivial, prim.C * R, by
      unfold xvecPass
      split_ifs
      · exact (Comp.detB_pure acc).mono (Nat.zero_le _) (Nat.zero_le _)
      · exact (prim.xorVec acc (xs s)).detB, by rw [bits_f2vec]; nlinarith⟩)
    (List.finRange 3) 0 0 (by simp) trivial
  refine (this.of_out (w := xvec xs lam) fun ω => (this.out ω).trans (congrArg some ?_)).mono
    (by simp) le_rfl
  funext r
  have key : ∀ s, (if lam s = 0 then (0 : ZMod 2) else xs s r) = lam s * xs s r := by
    intro s
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (lam s) with h | h <;> simp [h]
  have h3 : List.finRange 3 = [0, 1, 2] := by decide
  simp only [h3, List.foldl_cons, List.foldl_nil, xvec, Fin.sum_univ_three, ← key]
  split_ifs <;> simp

theorem meas_xvecC (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) :
    (xvecC prim xs lam).Meas :=
  Comp.meas_iterate _ (fun s acc => by
    unfold xvecPass; split
    · exact Comp.meas_pure _
    · exact DetCost.meas_run _) _ _

theorem ok_xvecC (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) : (xvecC prim xs lam).Ok :=
  ⟨meas_xvecC prim xs lam, (detB_xvecC prim xs lam).returns⟩

end PhaseC

end IntegerFactorization
