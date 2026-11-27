import IntegerFactorization.Sec3.APAsymptotic

/-!
# Counting lemmas for the tail-fixing argument of L3.5(4)(b) / L3.6(3) (PDF pp. 23, 26)

Representations `n = m₁ p₁ ⋯ p_{4u₀−1}` with the primes in a position set `T` fixed: there are at
most `(4u₀ − |T|)!` of them (they are rearrangements of one another); and `t ∈ [−R, R]` lying in
one residue class modulo `c` number at most `2R/c + 1`.
-/

namespace IntegerFactorization

open Real

namespace Weight

variable {u₀ : ℕ}

/-- The factor list of `x` with the positions in `T` deleted. -/
def restList (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) : List ℕ :=
  x.1 :: ((Finset.univ \ T).sort (· ≤ ·)).map x.2

theorem ms_lst (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) :
    (Multiset.ofList (lst x)) =
      Multiset.ofList (restList T x) + Multiset.map x.2 T.val := by
  have h1 : Multiset.ofList (List.ofFn x.2) = Multiset.map x.2 Finset.univ.val := by
    rw [Fin.univ_val_map]
  have h2 : (Finset.univ : Finset (Fin (4 * u₀ - 1))).val = (Finset.univ \ T).val + T.val := by
    rw [Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.2 (Finset.subset_univ T))]
  have h3 : Multiset.ofList (((Finset.univ \ T).sort (· ≤ ·)).map x.2) =
      Multiset.map x.2 (Finset.univ \ T).val := by
    rw [← Multiset.map_coe, Finset.sort_eq]
  unfold lst restList
  rw [← Multiset.cons_coe, ← Multiset.cons_coe, h1, h2, Multiset.map_add, h3, Multiset.cons_add]

theorem restList_length (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) :
    (restList T x).length = 4 * u₀ - 1 - T.card + 1 := by
  simp [restList, Finset.card_univ_sdiff]

/-- With the primes at positions `T` fixed, the representations of `n` are rearrangements of one
another: at most `(4u₀ − |T|)!` of them. -/
theorem fiber_card_le {y n : ℕ} (hy : 4 ≤ y) (T : Finset (Fin (4 * u₀ - 1)))
    (τ : Fin (4 * u₀ - 1) → ℕ) :
    ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).card ≤
      (4 * u₀ - 1 - T.card + 1).factorial := by
  classical
  rcases ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).eq_empty_or_nonempty with
    h | ⟨x0, hx0⟩
  · rw [h]; simp
  rw [Finset.mem_filter] at hx0
  calc ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).card
      ≤ (restList T x0).permutations.toFinset.card := by
        apply Finset.card_le_card_of_injOn (restList T)
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
          have hp := lst_perm hx.1 hx0.1 hy
          have hm := Multiset.coe_eq_coe.2 hp
          rw [ms_lst T x, ms_lst T x0] at hm
          have hT : Multiset.map x.2 T.val = Multiset.map x0.2 T.val := by
            apply Multiset.map_congr rfl
            intro j hj
            rw [hx.2 j hj, hx0.2 j hj]
          rw [hT] at hm
          exact Multiset.coe_eq_coe.1 (add_right_cancel hm)
        · intro x hx x' hx' hxx
          rw [Finset.mem_coe, Finset.mem_filter] at hx hx'
          simp only [restList, List.cons.injEq] at hxx
          obtain ⟨h1, h2⟩ := hxx
          refine Prod.ext h1 (funext fun j => ?_)
          by_cases hj : j ∈ T
          · rw [hx.2 j hj, hx'.2 j hj]
          · exact List.map_inj_left.1 h2 j (by simp [hj])
    _ ≤ (restList T x0).permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations, restList_length]

end Weight

/-- Integers of `[−R, R]` that are pairwise congruent mod `c` number at most `2R/c + 1`. -/
theorem card_class_le {R c : ℕ} (hc : 0 < c) (S : Finset ℤ)
    (hS : ∀ t ∈ S, -(R : ℤ) ≤ t ∧ t ≤ R) (hcl : ∀ a ∈ S, ∀ b ∈ S, (c : ℤ) ∣ a - b) :
    (S.card : ℝ) ≤ 2 * R / c + 1 := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hcard : S.card ≤ 2 * R / c + 1 := by
    have h := Finset.card_le_card_of_injOn (fun t : ℤ => ((t + R) / (c : ℤ)).toNat) (s := S)
      (t := Finset.range (2 * R / c + 1)) (by
        intro t ht
        have := hS t ht
        rw [Finset.mem_coe, Finset.mem_range]; beta_reduce
        have h1 : (t + R) / (c : ℤ) ≤ ((2 * R / c : ℕ) : ℤ) := by
          rw [show ((2 * R / c : ℕ) : ℤ) = (2 * R : ℤ) / (c : ℤ) by push_cast; rfl]
          exact Int.ediv_le_ediv hc' (by omega)
        have h2 := Int.toNat_le.2 h1
        omega) (by
        intro a ha b hb hab
        have haS := hS a ha
        have hbS := hS b hb
        have hA : 0 ≤ (a + R) / (c : ℤ) := Int.ediv_nonneg (by omega) hc'.le
        have hB : 0 ≤ (b + R) / (c : ℤ) := Int.ediv_nonneg (by omega) hc'.le
        have hq : (a + R) / (c : ℤ) = (b + R) / (c : ℤ) := by
          simpa only [Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB] using
            congrArg (fun k : ℕ => (k : ℤ)) hab
        have hm : (a + R) % (c : ℤ) = (b + R) % (c : ℤ) :=
          ((Int.modEq_iff_dvd.2 (by
            have := hcl b hb a ha
            have e : b + R - (a + R) = b - a := by ring
            rw [e]; exact this) : (a + R) ≡ (b + R) [ZMOD c])).symm.symm
        have e1 := Int.mul_ediv_add_emod (a + R) c
        have e2 := Int.mul_ediv_add_emod (b + R) c
        rw [hq, hm] at e1
        omega)
    simpa using h
  calc (S.card : ℝ) ≤ ((2 * R / c + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * R / c + 1 := by
        push_cast
        have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := c)
        push_cast at this
        linarith

end IntegerFactorization
