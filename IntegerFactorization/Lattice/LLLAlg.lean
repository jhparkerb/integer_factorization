module

public import IntegerFactorization.Lattice.GSInt

@[expose] public section

/-!
# The integral LLL algorithm (part 3): definitions and one-step analysis

The state is an integer basis `bz : ℕ → Fin m → ℤ` (rows `0, …, n-1` matter). One step:

* if some row has a size violation `2 |λ_{ji}| > d_{i+1}` (i.e. `|μ_{ji}| > 1/2`), take the first
  such row `j` and in it the largest such column `i`, and replace `b_j ← b_j - r b_i` with
  `r = ⌊(2λ_{ji} + d_{i+1}) / (2 d_{i+1})⌋` (the nearest integer to `μ_{ji}`);
* otherwise, if some `k` violates the Lovász condition
  `4 d_k d_{k+2} ≥ 3 d_{k+1}² - 4 λ_{k+1,k}²`, swap `b_k` and `b_{k+1}` for the first such `k`;
* otherwise stop.

Here `d_l = dz bz l` and `λ_{ji} = lam bz j i = d_{i+1} μ_{ji}` are the integral Gram–Schmidt
quantities of `GSInt.lean`.
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
local notation "gs" => gramSchmidt ℝ

/-! ### Fin-indexed vs ℕ-indexed Gram–Schmidt -/

theorem gramSchmidt_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (n : ℕ) (i : Fin n) :
    gramSchmidt ℝ (fun k : Fin n => b k) i = gramSchmidt ℝ b i := by
  suffices H : ∀ t, ∀ i : Fin n, (i : ℕ) = t →
      gramSchmidt ℝ (fun k : Fin n => b k) i = gramSchmidt ℝ b i from H _ i rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i hi
    rw [gramSchmidt_def, gramSchmidt_def ℝ b]
    congr 1
    rw [← Fin.map_valEmbedding_Iio, Finset.sum_map]
    apply sum_congr rfl
    intro k hk
    have hk' : (k : ℕ) < t := by
      have := mem_Iio.1 hk; rw [Fin.lt_def] at this; omega
    simp only [Fin.valEmbedding_apply]
    rw [ih k hk' k rfl]

theorem gsMu_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (n : ℕ) (j i : Fin n) :
    gsMu (fun k : Fin n => b k) j i = gsMu b j i := by
  simp only [gsMu, gramSchmidt_fin]

variable {m : ℕ}

/-! ### The algorithm -/

/-- `λ_{ji} = d_{i+1} μ_{ji}`. -/
def lam (bz : ℕ → Fin m → ℤ) (j i : ℕ) : ℤ := Uz bz i (bz j) (bz i)

/-- Size violation `|μ_{ji}| > 1/2`. -/
def sizeViol (bz : ℕ → Fin m → ℤ) (j i : ℕ) : Bool := decide (dz bz (i + 1) < 2 * |lam bz j i|)

/-- Lovász violation at `(k, k+1)`. -/
def lovViol (bz : ℕ → Fin m → ℤ) (k : ℕ) : Bool :=
  decide (4 * dz bz k * dz bz (k + 2) < 3 * dz bz (k + 1) ^ 2 - 4 * lam bz (k + 1) k ^ 2)

/-- Row `j` has a size violation. -/
def rowViol (bz : ℕ → Fin m → ℤ) (j : ℕ) : Bool := (List.range j).any (sizeViol bz j)

/-- First violating row `j`, and in it the largest violating column. -/
def findSize (n : ℕ) (bz : ℕ → Fin m → ℤ) : Option (ℕ × ℕ) :=
  match (List.range n).find? (rowViol bz) with
  | none => none
  | some j =>
    match (List.range j).find? (fun t => sizeViol bz j (j - 1 - t)) with
    | none => none
    | some t => some (j, j - 1 - t)

/-- First Lovász violation. -/
def findLov (n : ℕ) (bz : ℕ → Fin m → ℤ) : Option ℕ := (List.range (n - 1)).find? (lovViol bz)

/-- Nearest integer to `λ / d` (for `d > 0`). -/
def roundQ (l d : ℤ) : ℤ := (2 * l + d) / (2 * d)

/-- `b_j ← b_j - r b_i`. -/
def reduce (bz : ℕ → Fin m → ℤ) (j i : ℕ) (r : ℤ) : ℕ → Fin m → ℤ :=
  Function.update bz j (bz j - r • bz i)

/-- Swap `b_k` and `b_{k+1}`. -/
def swapRows (bz : ℕ → Fin m → ℤ) (k : ℕ) : ℕ → Fin m → ℤ :=
  fun l => bz (Equiv.swap k (k + 1) l)

/-- One LLL step (`none` = the basis is reduced). -/
def stepO (n : ℕ) (bz : ℕ → Fin m → ℤ) : Option (ℕ → Fin m → ℤ) :=
  match findSize n bz with
  | some (j, i) => some (reduce bz j i (roundQ (lam bz j i) (dz bz (i + 1))))
  | none =>
    match findLov n bz with
    | some k => some (swapRows bz k)
    | none => none

/-- `k` steps (stopping at a reduced basis). -/
def iter (n : ℕ) : ℕ → (ℕ → Fin m → ℤ) → (ℕ → Fin m → ℤ)
  | 0, bz => bz
  | k + 1, bz =>
    match stepO n bz with
    | none => bz
    | some bz' => iter n k bz'

/-! ### Specifications of the finders -/

theorem findSize_some {n : ℕ} {bz : ℕ → Fin m → ℤ} {j i : ℕ} (h : findSize n bz = some (j, i)) :
    j < n ∧ i < j ∧ sizeViol bz j i = true ∧
      (∀ j' < j, ∀ i' < j', sizeViol bz j' i' = false) ∧
      ∀ i', i < i' → i' < j → sizeViol bz j i' = false := by
  unfold findSize at h
  split at h
  · cases h
  · rename_i j₀ hj
    split at h
    · cases h
    · rename_i t ht
      cases h
      rw [List.find?_range_eq_some] at hj ht
      obtain ⟨hp, hjn, hprev⟩ := hj
      obtain ⟨hq, htj, hqprev⟩ := ht
      rw [List.mem_range] at hjn htj
      refine ⟨hjn, by omega, hq, ?_, ?_⟩
      · intro j' hj' i' hi'
        have := hprev j' hj'
        simp only [rowViol, Bool.not_eq_true', List.any_eq_false, List.mem_range] at this
        simpa using this i' hi'
      · intro i' h1 h2
        have := hqprev (j - 1 - i') (by omega)
        rw [show j - 1 - (j - 1 - i') = i' by omega] at this
        simpa using this

theorem findSize_none {n : ℕ} {bz : ℕ → Fin m → ℤ} (h : findSize n bz = none) :
    ∀ j < n, ∀ i < j, sizeViol bz j i = false := by
  unfold findSize at h
  split at h
  · rename_i hj
    intro j hj' i hi
    rw [List.find?_range_eq_none] at hj
    have := hj j hj'
    simp only [rowViol, Bool.not_eq_true', List.any_eq_false, List.mem_range] at this
    simpa using this i hi
  · rename_i j₀ hj
    split at h
    · rename_i ht
      exfalso
      rw [List.find?_range_eq_some] at hj
      obtain ⟨hp, hjn, -⟩ := hj
      simp only [rowViol, List.any_eq_true, List.mem_range] at hp
      obtain ⟨i, hi, hv⟩ := hp
      rw [List.find?_range_eq_none] at ht
      have := ht (j₀ - 1 - i) (by omega)
      rw [show j₀ - 1 - (j₀ - 1 - i) = i by omega] at this
      simp [hv] at this
    · cases h

theorem findLov_some {n : ℕ} {bz : ℕ → Fin m → ℤ} {k : ℕ} (h : findLov n bz = some k) :
    k + 1 < n ∧ lovViol bz k = true := by
  unfold findLov at h
  rw [List.find?_range_eq_some, List.mem_range] at h
  exact ⟨by omega, h.1⟩

theorem findLov_none {n : ℕ} {bz : ℕ → Fin m → ℤ} (h : findLov n bz = none) :
    ∀ k, k + 1 < n → lovViol bz k = false := by
  unfold findLov at h
  rw [List.find?_range_eq_none] at h
  intro k hk; simpa using h k (by omega)

/-! ### Real interpretation -/

/-- The real basis. -/
noncomputable def bR (bz : ℕ → Fin m → ℤ) : ℕ → EuclideanSpace ℝ (Fin m) := fun i => toE (bz i)

theorem dz_eq (bz : ℕ → Fin m → ℤ) (l : ℕ) : (dz bz l : ℝ) = dd (bR bz) l := (Uz_eq bz l).1

theorem lam_eq (bz : ℕ → Fin m → ℤ) (j i : ℕ) :
    (lam bz j i : ℝ) = dd (bR bz) i * ⟪gs (bR bz) i, bR bz j⟫ := by
  rw [lam, (Uz_eq bz i).2, ← U_gs]; rfl

/-- All Gram determinants up to `n` are positive (equivalently, rows `< n` are independent). -/
def Pos (n : ℕ) (bz : ℕ → Fin m → ℤ) : Prop := ∀ l ≤ n, 0 < dz bz l

theorem gs_norm_sq_eq {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {l : ℕ} (hl : l < n) :
    ‖gs (bR bz) l‖ ^ 2 = (dz bz (l + 1) : ℝ) / dz bz l := by
  have h0 : (0 : ℝ) < dz bz l := by exact_mod_cast hP l hl.le
  rw [dz_eq, dz_eq, dd_succ, ← dz_eq]; field_simp

theorem gs_norm_sq_pos {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {l : ℕ} (hl : l < n) :
    0 < ‖gs (bR bz) l‖ ^ 2 := by
  rw [gs_norm_sq_eq hP hl]
  have h0 : (0 : ℝ) < dz bz l := by exact_mod_cast hP l hl.le
  have h1 : (0 : ℝ) < dz bz (l + 1) := by exact_mod_cast hP (l + 1) hl
  positivity

theorem lam_eq_mu {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) (j : ℕ) {i : ℕ} (hi : i < n) :
    (lam bz j i : ℝ) = dz bz (i + 1) * gsMu (bR bz) j i := by
  have h0 : (dz bz i : ℝ) ≠ 0 := by exact_mod_cast (hP i hi.le).ne'
  rw [gsMu_eq _ _ _ (by rw [← dz_eq]; exact h0), lam_eq, dz_eq, U_gs]
  have : dd (bR bz) (i + 1) ≠ 0 := by rw [← dz_eq]; exact_mod_cast (hP (i + 1) hi).ne'
  field_simp

theorem sizeViol_iff {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) (j : ℕ) {i : ℕ} (hi : i < n) :
    sizeViol bz j i = true ↔ 1 / 2 < |gsMu (bR bz) j i| := by
  have hd : (0 : ℝ) < dz bz (i + 1) := by exact_mod_cast hP (i + 1) hi
  rw [sizeViol, decide_eq_true_iff, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [lam_eq_mu hP j hi, abs_mul, abs_of_pos hd]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem lovViol_iff {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {k : ℕ} (hk : k + 1 < n) :
    lovViol bz k = true ↔
      ‖gs (bR bz) (k + 1)‖ ^ 2 < (3 / 4 - gsMu (bR bz) (k + 1) k ^ 2) * ‖gs (bR bz) k‖ ^ 2 := by
  have h0 : (0 : ℝ) < dz bz k := by exact_mod_cast hP k (by omega)
  have h1 : (0 : ℝ) < dz bz (k + 1) := by exact_mod_cast hP (k + 1) (by omega)
  rw [lovViol, decide_eq_true_iff, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [lam_eq_mu hP _ (by omega : k < n), gs_norm_sq_eq hP hk, gs_norm_sq_eq hP (by omega : k < n)]
  set μ := gsMu (bR bz) (k + 1) k
  rw [div_lt_iff₀ h1, ← sub_pos, ← sub_pos (a := _ * _)]
  constructor
  · intro h
    have : (0 : ℝ) < (3 / 4 - μ ^ 2) * (dz bz (k + 1) / dz bz k) * dz bz (k + 1) -
        dz bz (k + 2) := by
      have e : (3 / 4 - μ ^ 2) * (dz bz (k + 1) / dz bz k) * dz bz (k + 1) - dz bz (k + 2) =
          (3 * dz bz (k + 1) ^ 2 - 4 * (dz bz (k + 1) * μ) ^ 2 -
            4 * dz bz k * dz bz (k + 2)) / (4 * dz bz k) := by field_simp
      rw [e]; positivity
    linarith
  · intro h
    have e : 3 * (dz bz (k + 1) : ℝ) ^ 2 - 4 * (dz bz (k + 1) * μ) ^ 2 -
        4 * dz bz k * dz bz (k + 2) =
        4 * dz bz k * ((3 / 4 - μ ^ 2) * (dz bz (k + 1) / dz bz k) * dz bz (k + 1) -
          dz bz (k + 2)) := by field_simp
    rw [e]; nlinarith

/-- A basis with no violations is LLL-reduced. -/
theorem reduced_of_none {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) (h : stepO n bz = none) :
    LLLReduced (fun i : Fin n => bR bz i) := by
  unfold stepO at h
  split at h
  · cases h
  · rename_i hs
    split at h
    · cases h
    · rename_i hl
      have hs' := findSize_none hs
      have hl' := findLov_none hl
      constructor
      · intro i j hij
        rw [gsMu_fin]
        have := hs' j j.2 i hij
        have h2 : ¬ (1 / 2 < |gsMu (bR bz) j i|) := by
          rw [← sizeViol_iff hP _ (i.2)]; simp [this]
        linarith [not_lt.1 h2]
      · intro j k hk
        rw [gsMu_fin, gramSchmidt_fin, gramSchmidt_fin]
        have hk' : (j : ℕ) + 1 < n := by have := k.2; omega
        have := hl' j hk'
        have h2 := (lovViol_iff hP hk').not.1 (by simp [this])
        rw [show (k : ℕ) = j + 1 from hk]
        linarith [not_lt.1 h2]

end IntegerFactorization.LLL
