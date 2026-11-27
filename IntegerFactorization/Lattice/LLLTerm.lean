import Mathlib.Data.Nat.Size
import IntegerFactorization.Lattice.LLLStep

/-!
# The integral LLL algorithm (T0.4b, part 5): termination, step count, correctness

* Between two swaps there are at most `n(n+1)` size-reduction steps: the position of the first
  size violation strictly advances (`key_reduce`).
* Each swap multiplies the potential `∏_{l<n} d_l ≥ 1` by less than `3/4`.
* Hence the algorithm stops within `(s+1)(n(n+1)+2)` steps when `3^s pot < 4^s`
  (`halts_of_pot`), e.g. for `s = 4 · size(pot)` (`lll_halts`).
* The output is LLL-reduced and spans the same lattice (`lll_correct`).
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule

local notation "gs" => gramSchmidt ℝ

variable {m : ℕ}

/-! ### Rounding -/

theorem roundQ_spec (l d : ℤ) (hd : 0 < d) : 2 * |l - roundQ l d * d| ≤ d := by
  unfold roundQ
  have h2d : 0 < 2 * d := by omega
  have e := Int.mul_ediv_add_emod (2 * l + d) (2 * d)
  have h1 := Int.emod_nonneg (2 * l + d) h2d.ne'
  have h2 := Int.emod_lt_of_pos (2 * l + d) h2d
  set q := (2 * l + d) / (2 * d)
  rw [← abs_two, ← abs_mul, abs_le]
  constructor <;> nlinarith

theorem roundQ_abs_le (l d : ℤ) (hd : 0 < d) : |roundQ l d * d| ≤ |l| + d := by
  have := roundQ_spec l d hd
  have h := abs_sub_abs_le_abs_sub (roundQ l d * d) l
  rw [abs_sub_comm] at h
  linarith [abs_nonneg (l - roundQ l d * d)]

/-! ### The position of the first size violation -/

/-- Position of the first size violation (`n(n+1)` if there is none). -/
def key (n : ℕ) (bz : ℕ → Fin m → ℤ) : ℕ :=
  match findSize n bz with
  | some (j, i) => j * (n + 1) + (j - i)
  | none => n * (n + 1)

theorem key_le (n : ℕ) (bz : ℕ → Fin m → ℤ) : key n bz ≤ n * (n + 1) := by
  unfold key
  split
  · rename_i j i h
    obtain ⟨hj, hi, -⟩ := findSize_some h
    have : j * (n + 1) + (j - i) ≤ (n - 1) * (n + 1) + n := by
      have : j * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : (n - 1) * (n + 1) + n ≤ n * (n + 1) := by
      cases n with
      | zero => omega
      | succ n => simp; ring_nf; omega
    omega
  · exact le_rfl

theorem key_reduce {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {j i : ℕ}
    (h : findSize n bz = some (j, i)) :
    key n bz < key n (reduce bz j i (roundQ (lam bz j i) (dz bz (i + 1)))) := by
  obtain ⟨hj, hij, hv, hprev, hcol⟩ := findSize_some h
  set r := roundQ (lam bz j i) (dz bz (i + 1))
  set bz' := reduce bz j i r
  have hdz : ∀ l, dz bz' l = dz bz l := dz_reduce bz r hij
  have hlne : ∀ j', j' ≠ j → ∀ l, lam bz' j' l = lam bz j' l :=
    fun j' hj' l => lam_reduce_ne bz r hij hj' l
  have hlself : ∀ l, lam bz' j l = lam bz j l - r * lam bz i l := lam_reduce_self bz r hij
  -- no violation in rows `< j`
  have hrows : ∀ j' < j, ∀ i' < j', sizeViol bz' j' i' = false := by
    intro j' hj' i' hi'
    have := hprev j' hj' i' hi'
    rw [sizeViol, hdz, hlne j' (by omega)]; exact this
  -- no violation in row `j` at columns `≥ i`
  have hcols : ∀ i', i ≤ i' → i' < j → sizeViol bz' j i' = false := by
    intro i' h1 h2
    rcases Nat.lt_or_ge i i' with h3 | h3
    · have := hcol i' h3 h2
      rw [sizeViol, hdz, hlself, lam_of_lt bz h3, mul_zero, sub_zero]; exact this
    · have hi' : i' = i := le_antisymm h3 h1
      subst hi'
      rw [sizeViol, hdz, hlself, lam_self, decide_eq_false_iff_not, not_lt]
      exact roundQ_spec _ _ (hP (i' + 1) (by omega))
  have hk : key n bz = j * (n + 1) + (j - i) := by simp [key, h]
  rw [hk]
  unfold key
  split
  · rename_i j' i' h'
    obtain ⟨hj', hij', hv', -⟩ := findSize_some h'
    rcases Nat.lt_trichotomy j' j with h1 | h1 | h1
    · rw [hrows j' h1 i' hij'] at hv'; cases hv'
    · subst h1
      have : i' < i := by
        by_contra hc; rw [hcols i' (by omega) hij'] at hv'; cases hv'
      omega
    · have : (j + 1) * (n + 1) ≤ j' * (n + 1) := Nat.mul_le_mul_right _ h1
      have : j - i ≤ n := by omega
      nlinarith
  · have : (j + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hj
    have : j - i ≤ n := by omega
    nlinarith

/-! ### Iteration -/

theorem iter_of_none {n : ℕ} {bz : ℕ → Fin m → ℤ} (h : stepO n bz = none) (k : ℕ) :
    iter n k bz = bz := by
  cases k with
  | zero => rfl
  | succ k => simp [iter, h]

theorem iter_of_some {n : ℕ} {bz bz' : ℕ → Fin m → ℤ} (h : stepO n bz = some bz') (k : ℕ) :
    iter n (k + 1) bz = iter n k bz' := by
  simp [iter, h]

/-- `iter` stops at a reduced basis within `k` steps. -/
def Stops (n k : ℕ) (bz : ℕ → Fin m → ℤ) : Prop := stepO n (iter n k bz) = none

theorem Stops.mono {n k k' : ℕ} {bz : ℕ → Fin m → ℤ} (h : Stops n k bz) (hk : k ≤ k') :
    Stops n k' bz := by
  induction k generalizing bz k' with
  | zero =>
    unfold Stops at h ⊢; simp only [iter] at h; rw [iter_of_none h]; exact h
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    unfold Stops at h ⊢
    cases hs : stepO n bz with
    | none => rw [iter_of_none hs] at h ⊢; exact h
    | some bz' =>
      rw [iter_of_some hs] at h ⊢
      exact ih h (by omega)

theorem Stops.succ_of_some {n k : ℕ} {bz bz' : ℕ → Fin m → ℤ} (hs : stepO n bz = some bz')
    (h : Stops n k bz') : Stops n (k + 1) bz := by
  unfold Stops at h ⊢; rwa [iter_of_some hs]

/-- Invariants propagate along `iter`. -/
theorem iter_inv {n : ℕ} (Inv : (ℕ → Fin m → ℤ) → Prop)
    (hstep : ∀ bz bz', Inv bz → stepO n bz = some bz' → Inv bz') :
    ∀ k bz, Inv bz → Inv (iter n k bz) := by
  intro k
  induction k with
  | zero => intro bz h; exact h
  | succ k ih =>
    intro bz h
    cases hs : stepO n bz with
    | none => rw [iter_of_none hs]; exact h
    | some bz' => rw [iter_of_some hs]; exact ih bz' (hstep bz bz' h hs)

theorem Pos_step {n : ℕ} {bz bz' : ℕ → Fin m → ℤ} (hP : Pos n bz) (h : stepO n bz = some bz') :
    Pos n bz' := by
  unfold stepO at h
  split at h
  · rename_i j i hs
    cases h
    exact Pos_reduce hP (findSize_some hs).2.1 _
  · split at h
    · rename_i k hl
      cases h
      exact Pos_swap hP (findLov_some hl).1
    · cases h

theorem latt_step {n : ℕ} {bz bz' : ℕ → Fin m → ℤ} (h : stepO n bz = some bz') :
    latt n bz' = latt n bz := by
  unfold stepO at h
  split at h
  · rename_i j i hs
    cases h
    obtain ⟨hj, hij, -⟩ := findSize_some hs
    exact latt_reduce bz hij hj _
  · split at h
    · rename_i k hl
      cases h
      exact latt_swap bz (findLov_some hl).1
    · cases h

/-! ### Termination with an explicit step count -/

theorem halts_of_pot (n : ℕ) :
    ∀ s : ℕ, ∀ bz : ℕ → Fin m → ℤ, Pos n bz → 3 ^ s * pot n bz < 4 ^ s →
      Stops n (s * (n * (n + 1) + 2)) bz := by
  intro s
  induction s with
  | zero =>
    intro bz hP h
    have := pot_pos hP; simp at h; omega
  | succ s ihs =>
    -- inner induction on the distance of `key` to its maximum
    suffices H : ∀ g, ∀ bz : ℕ → Fin m → ℤ, Pos n bz → 3 ^ (s + 1) * pot n bz < 4 ^ (s + 1) →
        n * (n + 1) - key n bz ≤ g → Stops n (g + 1 + s * (n * (n + 1) + 2)) bz by
      intro bz hP h
      exact (H _ bz hP h le_rfl).mono (by
        have := key_le n bz
        have : n * (n + 1) - key n bz ≤ n * (n + 1) := Nat.sub_le _ _
        nlinarith)
    intro g
    induction g with
    | zero =>
      intro bz hP h hg
      have hk : key n bz = n * (n + 1) := le_antisymm (key_le n bz) (by omega)
      -- no size violation left
      have hfs : findSize n bz = none := by
        cases hf : findSize n bz with
        | none => rfl
        | some p =>
          obtain ⟨j, i⟩ := p
          have hlt := key_reduce hP hf
          have := key_le n (reduce bz j i (roundQ (lam bz j i) (dz bz (i + 1))))
          omega
      cases hl : findLov n bz with
      | none =>
        apply Stops.mono (k := 0) _ (by omega)
        simp [Stops, iter, stepO, hfs, hl]
      | some k =>
        obtain ⟨hk1, hv⟩ := findLov_some hl
        have hs : stepO n bz = some (swapRows bz k) := by simp [stepO, hfs, hl]
        have hpot := pot_swap hP hk1 hv
        have hP' := Pos_swap hP hk1
        have h' : 3 ^ s * pot n (swapRows bz k) < 4 ^ s := by
          have : 3 ^ (s + 1) * pot n (swapRows bz k) * 4 < 4 ^ (s + 1) * 3 := by
            calc 3 ^ (s + 1) * pot n (swapRows bz k) * 4
                = 3 ^ (s + 1) * (4 * pot n (swapRows bz k)) := by ring
              _ < 3 ^ (s + 1) * (3 * pot n bz) := by
                  apply mul_lt_mul_of_pos_left hpot; positivity
              _ = 3 * (3 ^ (s + 1) * pot n bz) := by ring
              _ < 3 * 4 ^ (s + 1) := by omega
              _ = 4 ^ (s + 1) * 3 := by ring
          have e1 : (3 : ℤ) ^ (s + 1) = 3 ^ s * 3 := pow_succ _ _
          have e2 : (4 : ℤ) ^ (s + 1) = 4 ^ s * 4 := pow_succ _ _
          rw [e1, e2] at this
          nlinarith
        have := (ihs _ hP' h').succ_of_some hs
        exact this.mono (by omega)
    | succ g ihg =>
      intro bz hP h hg
      cases hf : findSize n bz with
      | none =>
        -- same as the base case: the key is maximal
        have hk : key n bz = n * (n + 1) := by simp [key, hf]
        exact (ihg bz hP h (by omega)).mono (by omega)
      | some p =>
        obtain ⟨j, i⟩ := p
        have hij := (findSize_some hf).2.1
        have hs : stepO n bz = some (reduce bz j i (roundQ (lam bz j i) (dz bz (i + 1)))) := by
          simp [stepO, hf]
        have hlt := key_reduce hP hf
        have hP' := Pos_reduce hP hij (roundQ (lam bz j i) (dz bz (i + 1)))
        have hpot := pot_reduce (n := n) bz hij (roundQ (lam bz j i) (dz bz (i + 1)))
        have := ihg _ hP' (by rw [hpot]; exact h) (by omega)
        have := this.succ_of_some hs
        exact this.mono (by omega)

/-- Step budget of the algorithm, in terms of the bit size of the initial potential. -/
def stepBound (n : ℕ) (P : ℕ) : ℕ := (4 * Nat.size P) * (n * (n + 1) + 2)

theorem three_pow_lt (t : ℕ) (P : ℕ) (hP : P < 2 ^ t) : 3 ^ (4 * t) * P < 4 ^ (4 * t) := by
  have : 3 ^ (4 * t) * 2 ^ t ≤ 4 ^ (4 * t) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) t
  calc 3 ^ (4 * t) * P < 3 ^ (4 * t) * 2 ^ t := by
        apply Nat.mul_lt_mul_of_pos_left hP; positivity
    _ ≤ _ := this

theorem lll_halts {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) :
    Stops n (stepBound n (pot n bz).toNat) bz := by
  apply halts_of_pot n _ bz hP
  have hp := pot_pos hP
  have h := three_pow_lt (Nat.size (pot n bz).toNat) (pot n bz).toNat (Nat.lt_size_self _)
  have : (pot n bz) = ((pot n bz).toNat : ℤ) := (Int.toNat_of_nonneg hp.le).symm
  rw [this]
  exact_mod_cast h

/-! ### Correctness -/

theorem Pos_of_li {n : ℕ} {bz : ℕ → Fin m → ℤ}
    (hli : LinearIndependent ℝ (fun i : Fin n => bR bz i)) : Pos n bz := by
  intro l hl
  have : (0 : ℝ) < dz bz l := by
    rw [dz_eq, dd]
    apply prod_pos
    intro i hi
    rw [mem_range] at hi
    have := gramSchmidt_ne_zero (⟨i, by omega⟩ : Fin n) hli
    rw [gramSchmidt_fin] at this
    exact pow_pos (norm_pos_iff.2 this) 2
  exact_mod_cast this

/-- **LLL correctness.** For linearly independent rows, after `stepBound` steps the algorithm has
stopped at an LLL-reduced basis of the same lattice. -/
theorem lll_correct {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) :
    let out := iter n (stepBound n (pot n bz).toNat) bz
    stepO n out = none ∧ Pos n out ∧ latt n out = latt n bz ∧
      LLLReduced (fun i : Fin n => bR out i) := by
  intro out
  have hstop : stepO n out = none := lll_halts hP
  have hP' : Pos n out := iter_inv (Pos n) (fun _ _ h hs => Pos_step h hs) _ _ hP
  have hL : latt n out = latt n bz :=
    iter_inv (fun c => latt n c = latt n bz)
      (fun c c' h hs => by rw [latt_step hs, h]) _ _ rfl
  exact ⟨hstop, hP', hL, reduced_of_none hP' hstop⟩

end IntegerFactorization.LLL
