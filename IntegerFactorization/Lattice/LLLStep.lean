module

public import IntegerFactorization.Lattice.LLLAlg

@[expose] public section

/-!
# The integral LLL algorithm (part 4): effect of one step

* Size reduction `b_j ← b_j - r b_i` (`i < j`) leaves all spans `K l`, all Gram–Schmidt vectors and
  all `d_l` unchanged, and changes `λ_{j·}` by `-r λ_{i·}`.
* A swap at `k` changes only `d_{k+1}`; under a Lovász violation `4 d'_{k+1} < 3 d_{k+1}`.
* Both preserve the integer lattice spanned by the first `n` rows.
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
local notation "gs" => gramSchmidt ℝ

variable {m : ℕ}

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem K_le_of {b b' : ℕ → E} {l : ℕ} (h : ∀ t < l, b t ∈ K b' l) : K b l ≤ K b' l :=
  span_le.2 (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

theorem gs_congr {b b' : ℕ → E} {l : ℕ} (hK : K b l = K b' l) (hb : b l = b' l) :
    gs b l = gs b' l := by
  rw [gs_eq_proj, gs_eq_proj, proj_congr hK, hb]

end General

/-! ### Size reduction -/

section Reduce

variable (bz : ℕ → Fin m → ℤ) {j i : ℕ} (r : ℤ)

theorem bR_reduce : bR (reduce bz j i r) =
    Function.update (bR bz) j (bR bz j - (r : ℝ) • bR bz i) := by
  ext l : 1
  by_cases h : l = j
  · subst h; simp only [bR, reduce, Function.update_self, toE_sub, toE_smul]
  · simp [bR, reduce, Function.update_of_ne h]

theorem K_reduce (hij : i < j) (l : ℕ) : K (bR (reduce bz j i r)) l = K (bR bz) l := by
  rw [bR_reduce]
  have hi : i ≠ j := hij.ne
  apply le_antisymm
  · apply K_le_of
    intro t ht
    by_cases htj : t = j
    · subst htj
      rw [Function.update_self]
      exact Submodule.sub_mem _ (mem_K ht) (Submodule.smul_mem _ _ (mem_K (by omega)))
    · rw [Function.update_of_ne htj]; exact mem_K ht
  · apply K_le_of
    intro t ht
    by_cases htj : t = j
    · subst htj
      have h1 : Function.update (bR bz) t (bR bz t - (r : ℝ) • bR bz i) t ∈
          K (Function.update (bR bz) t (bR bz t - (r : ℝ) • bR bz i)) l := mem_K ht
      have h2 : Function.update (bR bz) t (bR bz t - (r : ℝ) • bR bz i) i ∈
          K (Function.update (bR bz) t (bR bz t - (r : ℝ) • bR bz i)) l := mem_K (by omega)
      rw [Function.update_self] at h1
      rw [Function.update_of_ne hi] at h2
      have := Submodule.add_mem _ h1 (Submodule.smul_mem _ (r : ℝ) h2)
      simpa using this
    · have : Function.update (bR bz) j (bR bz j - (r : ℝ) • bR bz i) t ∈
          K (Function.update (bR bz) j (bR bz j - (r : ℝ) • bR bz i)) l := mem_K ht
      rwa [Function.update_of_ne htj] at this

theorem gs_reduce (hij : i < j) (l : ℕ) : gs (bR (reduce bz j i r)) l = gs (bR bz) l := by
  rw [gs_eq_proj, gs_eq_proj, proj_congr (K_reduce bz r hij l)]
  by_cases h : l = j
  · subst h
    rw [bR_reduce, Function.update_self, proj_sub, proj_smul, proj_of_mem (mem_K hij)]
    simp
  · rw [bR_reduce, Function.update_of_ne h]

theorem dd_reduce (hij : i < j) (l : ℕ) : dd (bR (reduce bz j i r)) l = dd (bR bz) l := by
  simp only [dd, gs_reduce bz r hij]

theorem dz_reduce (hij : i < j) (l : ℕ) : dz (reduce bz j i r) l = dz bz l := by
  have := dd_reduce bz r hij l
  rw [← dz_eq, ← dz_eq] at this; exact_mod_cast this

theorem lam_reduce_ne (hij : i < j) {j' : ℕ} (hj' : j' ≠ j) (l : ℕ) :
    lam (reduce bz j i r) j' l = lam bz j' l := by
  have : (lam (reduce bz j i r) j' l : ℝ) = lam bz j' l := by
    rw [lam_eq, lam_eq, dd_reduce bz r hij, gs_reduce bz r hij, bR_reduce,
      Function.update_of_ne hj']
  exact_mod_cast this

theorem lam_reduce_self (hij : i < j) (l : ℕ) :
    lam (reduce bz j i r) j l = lam bz j l - r * lam bz i l := by
  have : (lam (reduce bz j i r) j l : ℝ) = lam bz j l - r * lam bz i l := by
    rw [lam_eq, lam_eq, lam_eq, dd_reduce bz r hij, gs_reduce bz r hij, bR_reduce,
      Function.update_self, inner_sub_right, inner_smul_right]
    ring
  exact_mod_cast this

end Reduce

theorem lam_of_lt (bz : ℕ → Fin m → ℤ) {i l : ℕ} (h : i < l) : lam bz i l = 0 := by
  have : (lam bz i l : ℝ) = 0 := by
    rw [lam_eq, gramSchmidt_inv_triangular ℝ _ h, mul_zero]
  exact_mod_cast this

theorem lam_self (bz : ℕ → Fin m → ℤ) (i : ℕ) : lam bz i i = dz bz (i + 1) := by
  have : (lam bz i i : ℝ) = dz bz (i + 1) := by
    rw [lam_eq, dz_eq, dd_succ, ← real_inner_self_eq_norm_sq]
    rw [show ⟪gs (bR bz) i, gs (bR bz) i⟫ = ⟪gs (bR bz) i, bR bz i⟫ by
      rw [real_inner_comm, inner_gs_self, real_inner_self_eq_norm_sq]]
  exact_mod_cast this

/-! ### Swaps -/

section Swap

variable (bz : ℕ → Fin m → ℤ) (k : ℕ)

theorem bR_swap : bR (swapRows bz k) = fun l => bR bz (Equiv.swap k (k + 1) l) := rfl

theorem swap_lt {k l t : ℕ} (hl : l ≠ k + 1) (ht : t < l) : Equiv.swap k (k + 1) t < l := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h2; omega
  · exact ht

theorem K_swap {l : ℕ} (hl : l ≠ k + 1) : K (bR (swapRows bz k)) l = K (bR bz) l := by
  apply le_antisymm
  · apply K_le_of; intro t ht; exact mem_K (swap_lt hl ht)
  · apply K_le_of; intro t ht
    have : bR bz t = bR (swapRows bz k) (Equiv.swap k (k + 1) t) := by
      simp [bR_swap]
    rw [this]; exact mem_K (swap_lt hl ht)

theorem gs_swap_other {l : ℕ} (h1 : l ≠ k) (h2 : l ≠ k + 1) :
    gs (bR (swapRows bz k)) l = gs (bR bz) l := by
  apply gs_congr (K_swap bz k h2)
  simp [bR_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem gs_swap_k : gs (bR (swapRows bz k)) k =
    gs (bR bz) (k + 1) + gsMu (bR bz) (k + 1) k • gs (bR bz) k := by
  rw [gs_eq_proj, proj_congr (K_swap bz k (by omega))]
  have h := proj_succ (bR bz) k (bR bz (k + 1))
  rw [← gs_eq_proj] at h
  simp only [bR_swap, Equiv.swap_apply_left]
  rw [h]; simp [gsMu]

theorem gs_swap_k_norm : ‖gs (bR (swapRows bz k)) k‖ ^ 2 =
    ‖gs (bR bz) (k + 1)‖ ^ 2 + gsMu (bR bz) (k + 1) k ^ 2 * ‖gs (bR bz) k‖ ^ 2 := by
  rw [gs_swap_k, pyth]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · rw [inner_smul_right, gramSchmidt_orthogonal ℝ _ (by omega : k + 1 ≠ k), mul_zero]

theorem dd_swap_le {l : ℕ} (hl : l ≤ k) : dd (bR (swapRows bz k)) l = dd (bR bz) l := by
  unfold dd
  apply prod_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [gs_swap_other bz k (by omega) (by omega)]

theorem dd_swap_succ : dd (bR (swapRows bz k)) (k + 1) =
    dd (bR bz) k * (‖gs (bR bz) (k + 1)‖ ^ 2 + gsMu (bR bz) (k + 1) k ^ 2 * ‖gs (bR bz) k‖ ^
        2) := by
  rw [dd_succ, dd_swap_le bz k le_rfl, gs_swap_k_norm]

theorem dd_swap_ge {l : ℕ} (hl : k + 2 ≤ l) : dd (bR (swapRows bz k)) l = dd (bR bz) l := by
  rw [dd_eq_det, dd_eq_det]
  let σ : Fin l ≃ Fin l := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
  have hσ : ∀ t : Fin l, ((σ t : Fin l) : ℕ) = Equiv.swap k (k + 1) (t : ℕ) := by
    intro t
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  have : Matrix.gram ℝ (fun t : Fin l => bR (swapRows bz k) t) =
      (Matrix.gram ℝ (fun t : Fin l => bR bz t)).submatrix σ σ := by
    ext a c
    simp [Matrix.gram_apply, bR_swap, hσ]
  rw [this, Matrix.det_submatrix_equiv_self]

theorem dz_swap_ne {l : ℕ} (hl : l ≠ k + 1) : dz (swapRows bz k) l = dz bz l := by
  have : dd (bR (swapRows bz k)) l = dd (bR bz) l := by
    rcases Nat.lt_or_ge l (k + 1) with h | h
    · exact dd_swap_le bz k (by omega)
    · exact dd_swap_ge bz k (by omega)
  rw [← dz_eq, ← dz_eq] at this; exact_mod_cast this

end Swap

/-! ### Positivity and the potential -/

theorem Pos_reduce {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {j i : ℕ} (hij : i < j) (r : ℤ) :
    Pos n (reduce bz j i r) := fun l hl => by rw [dz_reduce bz r hij]; exact hP l hl

theorem dz_swap_succ_real {bz : ℕ → Fin m → ℤ} (k : ℕ) :
    (dz (swapRows bz k) (k + 1) : ℝ) = dz bz k *
      (‖gs (bR bz) (k + 1)‖ ^ 2 + gsMu (bR bz) (k + 1) k ^ 2 * ‖gs (bR bz) k‖ ^ 2) := by
  rw [dz_eq, dd_swap_succ, ← dz_eq]

theorem Pos_swap {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {k : ℕ} (hk : k + 1 < n) :
    Pos n (swapRows bz k) := by
  intro l hl
  by_cases h : l = k + 1
  · subst h
    have : (0 : ℝ) < dz (swapRows bz k) (k + 1) := by
      rw [dz_swap_succ_real]
      have h0 : (0 : ℝ) < dz bz k := by exact_mod_cast hP k (by omega)
      have h1 := gs_norm_sq_pos hP hk
      positivity
    exact_mod_cast this
  · rw [dz_swap_ne bz k h]; exact hP l hl

theorem swap_decrease {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {k : ℕ} (hk : k + 1 < n)
    (hv : lovViol bz k = true) : 4 * dz (swapRows bz k) (k + 1) < 3 * dz bz (k + 1) := by
  have hv' := (lovViol_iff hP hk).1 hv
  have : (4 : ℝ) * dz (swapRows bz k) (k + 1) < 3 * dz bz (k + 1) := by
    rw [dz_swap_succ_real, dz_eq bz (k + 1), dd_succ, ← dz_eq]
    have h0 : (0 : ℝ) < dz bz k := by exact_mod_cast hP k (by omega)
    nlinarith
  exact_mod_cast this

/-- The LLL potential `∏_{l<n} d_l`. -/
def pot (n : ℕ) (bz : ℕ → Fin m → ℤ) : ℤ := ∏ l ∈ range n, dz bz l

theorem pot_pos {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) : 0 < pot n bz :=
  prod_pos fun l hl => hP l (by rw [mem_range] at hl; omega)

theorem pot_reduce {n : ℕ} (bz : ℕ → Fin m → ℤ) {j i : ℕ} (hij : i < j) (r : ℤ) :
    pot n (reduce bz j i r) = pot n bz := by
  simp only [pot, dz_reduce bz r hij]

theorem pot_swap {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {k : ℕ} (hk : k + 1 < n)
    (hv : lovViol bz k = true) : 4 * pot n (swapRows bz k) < 3 * pot n bz := by
  have hmem : k + 1 ∈ range n := mem_range.2 hk
  unfold pot
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem]
  have hrest : ∏ l ∈ (range n).erase (k + 1), dz (swapRows bz k) l =
      ∏ l ∈ (range n).erase (k + 1), dz bz l :=
    prod_congr rfl fun l hl => dz_swap_ne bz k (ne_of_mem_erase hl)
  rw [hrest]
  have hpos : 0 < ∏ l ∈ (range n).erase (k + 1), dz bz l :=
    prod_pos fun l hl => hP l (by have := mem_range.1 (mem_of_mem_erase hl); omega)
  have := swap_decrease hP hk hv
  nlinarith

/-! ### The lattice is preserved -/

/-- The integer lattice spanned by the first `n` rows. -/
def latt (n : ℕ) (bz : ℕ → Fin m → ℤ) : Submodule ℤ (Fin m → ℤ) := span ℤ (bz '' Set.Iio n)

theorem latt_reduce {n : ℕ} (bz : ℕ → Fin m → ℤ) {j i : ℕ} (hij : i < j) (hj : j < n) (r : ℤ) :
    latt n (reduce bz j i r) = latt n bz := by
  have hi : i ≠ j := hij.ne
  have memL : ∀ {c : ℕ → Fin m → ℤ} {t : ℕ}, t < n → c t ∈ latt n c :=
    fun ht => subset_span ⟨_, ht, rfl⟩
  apply le_antisymm
  · apply span_le.2
    rintro _ ⟨t, ht, rfl⟩
    by_cases htj : t = j
    · subst htj
      simp only [reduce, Function.update_self]
      exact Submodule.sub_mem _ (memL ht) (Submodule.smul_mem _ _ (memL (by simp at ht ⊢; omega)))
    · simp only [reduce, Function.update_of_ne htj]; exact memL ht
  · apply span_le.2
    rintro _ ⟨t, ht, rfl⟩
    by_cases htj : t = j
    · subst htj
      have h1 : reduce bz t i r t ∈ latt n (reduce bz t i r) := memL ht
      have h2 : reduce bz t i r i ∈ latt n (reduce bz t i r) :=
        memL (by simp at ht ⊢; omega)
      have e1 : reduce bz t i r t = bz t - r • bz i := by simp [reduce]
      have e2 : reduce bz t i r i = bz i := by simp [reduce, Function.update_of_ne hi]
      rw [e1] at h1; rw [e2] at h2
      have := Submodule.add_mem _ h1 (Submodule.smul_mem _ r h2)
      rwa [sub_add_cancel] at this
    · have : reduce bz j i r t ∈ latt n (reduce bz j i r) := memL ht
      simpa [reduce, Function.update_of_ne htj] using this

theorem latt_swap {n : ℕ} (bz : ℕ → Fin m → ℤ) {k : ℕ} (hk : k + 1 < n) :
    latt n (swapRows bz k) = latt n bz := by
  have hn : n ≠ k + 1 := by omega
  unfold latt
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, swap_lt hn ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Equiv.swap k (k + 1) t, swap_lt hn ht, by simp [swapRows]⟩

end IntegerFactorization.LLL
