import IntegerFactorization.Sec6.ProgLawSort
import IntegerFactorization.Sec6.ProgLawTd
import IntegerFactorization.Sec6.LeafSpecs

/-!
# Arithmetic of the final stage of `Factor`

`groupWord (pfZ N) = facWord N`, perm-invariance of `groupWord`, the index and product lemmas for
the check loop `∏ pᵢ^{eᵢ} = N`.
-/

namespace IntegerFactorization

open Model

theorem groupWord_perm {l₁ l₂ : List ℤ} (h : l₁.Perm l₂) : groupWord l₁ = groupWord l₂ := by
  unfold groupWord
  have hs : l₁.toFinset = l₂.toFinset := by
    ext x; simp [h.mem_iff]
  rw [hs]
  exact List.flatMap_congr fun p _ => by rw [h.count_eq]

theorem groupWord_pfZ (N : ℕ) : groupWord (pfZ N) = FP.facWord N := by
  unfold groupWord FP.facWord
  have hT : (pfZ N).toFinset.sort (· ≤ ·) =
      (N.primeFactors.sort (· ≤ ·)).map (Nat.cast : ℕ → ℤ) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
    · refine List.pairwise_map.2 ?_
      refine (Finset.pairwise_sort _ _).imp ?_
      intro a b h
      exact_mod_cast h
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun a => ?_
      · refine List.Nodup.map Nat.cast_injective (Finset.sort_nodup _ _)
      · simp only [Finset.mem_sort, List.mem_toFinset, List.mem_map, pfZ,
          Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [hT, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  simp only [Function.comp, pfZ, List.count_map_of_injective _ _ Nat.cast_injective,
    Nat.primeFactorsList_count_eq]

/-- Entries of a pair word. -/
theorem flat_getD (L : List ℕ) (f g : ℕ → ℤ) :
    ∀ k (hk : k < L.length),
      (L.flatMap fun p => [f p, g p]).getD (2 * k) 0 = f L[k] ∧
      (L.flatMap fun p => [f p, g p]).getD (2 * k + 1) 0 = g L[k] := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons a L ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have := ih k (by simpa using hk)
      have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
      have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      simp only [List.flatMap_cons, e1, e2, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getElem_cons_succ]
      exact this

theorem flat_length (L : List ℕ) (f g : ℕ → ℤ) :
    (L.flatMap fun p => [f p, g p]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

/-- The partial products. -/
def pw (N : ℕ) (L : List ℕ) (j : ℕ) : ℤ :=
  ((L.take j).map fun p : ℕ => (Nat.cast p : ℤ) ^ N.factorization p).prod

theorem pw_succ (N : ℕ) (L : List ℕ) (j : ℕ) (hj : j < L.length) :
    pw N L (j + 1) = pw N L j * (L[j] : ℤ) ^ N.factorization L[j] := by
  unfold pw
  rw [List.take_succ_eq_append_getElem hj]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

theorem pw_full (N : ℕ) (hN : N ≠ 0) :
    pw N (N.primeFactors.sort (· ≤ ·)) (N.primeFactors.sort (· ≤ ·)).length = N := by
  unfold pw
  rw [List.take_length, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  have := Nat.prod_primeFactors_pow_factorization hN
  conv_rhs => rw [this]
  push_cast
  rfl

end IntegerFactorization
