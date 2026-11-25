import IntegerFactorization.Lattice.LLLTerm

/-!
# The integral LLL algorithm (T0.4b, part 6): size bounds along the run

Let `B0 ≥ 1` bound the squared lengths of the input rows. Along the run:

* every Gram–Schmidt length satisfies `‖b*_l‖² ≤ B0`, so `d_l ≤ B0^l`;
* every row outside the one being size-reduced has `‖b_j‖² ≤ n B0`; inside that row the
  coefficients obey `|μ_{jl}| + 1/2 ≤ (3/2)^{j-1-i} (M0 + 1/2)` with `M0 = n B0^{n+1}`;
* hence every row has `‖b_j‖² ≤ X := B0 (1 + n (2^n (M0 + 1))²)` (`Inv.row_le`), and the integral
  Gram–Schmidt values obey `|U_l(b_j, b_i)| ≤ B0^n X` (`Inv.Uz_le`).
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
local notation "gs" => gramSchmidt ℝ

variable {m : ℕ}

/-- `M0 = n B0^{n+1}`. -/
noncomputable def M0 (n B0 : ℕ) : ℝ := n * (B0 : ℝ) ^ (n + 1)

/-- The global squared-length bound `X = B0 (1 + n (2^n (M0 + 1))²)`. -/
noncomputable def Xb (n B0 : ℕ) : ℝ := B0 * (1 + n * (2 ^ n * (M0 n B0 + 1)) ^ 2)

/-- Row part of the invariant. -/
def RowsInv (n B0 : ℕ) (bz : ℕ → Fin m → ℤ) : Prop :=
  match findSize n bz with
  | none => ∀ j < n, ‖bR bz j‖ ^ 2 ≤ n * B0
  | some (j, i) => (∀ j', j < j' → j' < n → ‖bR bz j'‖ ^ 2 ≤ n * B0) ∧
      ∀ l ≤ i, |gsMu (bR bz) j l| + 1 / 2 ≤ (3 / 2) ^ (j - 1 - i) * (M0 n B0 + 1 / 2)

/-- The run invariant. -/
structure Inv (n B0 : ℕ) (bz : ℕ → Fin m → ℤ) : Prop where
  pos : Pos n bz
  gsb : ∀ l < n, ‖gs (bR bz) l‖ ^ 2 ≤ B0
  rows : RowsInv n B0 bz

/-! ### Basic estimates -/

theorem gs_sq_le_row (b : ℕ → EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    ‖gs b j‖ ^ 2 ≤ ‖b j‖ ^ 2 := by
  rw [norm_sq_gs b j]
  have : 0 ≤ ∑ i ∈ Iio j, gsMu b j i ^ 2 * ‖gs b i‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  linarith

theorem dz_le_pow {n B0 : ℕ} {bz : ℕ → Fin m → ℤ} (hgs : ∀ l < n, ‖gs (bR bz) l‖ ^ 2 ≤ B0)
    {l : ℕ} (hl : l ≤ n) : (dz bz l : ℝ) ≤ (B0 : ℝ) ^ l := by
  rw [dz_eq, dd]
  calc ∏ t ∈ range l, ‖gs (bR bz) t‖ ^ 2 ≤ ∏ _t ∈ range l, (B0 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro t ht; rw [mem_range] at ht; exact hgs t (by omega)
    _ = (B0 : ℝ) ^ l := by simp

theorem one_le_dz {n : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz) {l : ℕ} (hl : l ≤ n) :
    (1 : ℝ) ≤ dz bz l := by exact_mod_cast hP l hl

/-- `|μ_{jl}| ≤ M0` for a row with `‖b_j‖² ≤ n B0`. -/
theorem mu_le_M0 {n B0 : ℕ} (hB : 1 ≤ B0) {bz : ℕ → Fin m → ℤ} (hP : Pos n bz)
    (hgs : ∀ l < n, ‖gs (bR bz) l‖ ^ 2 ≤ B0) {j l : ℕ} (hl : l < n)
    (hj : ‖bR bz j‖ ^ 2 ≤ n * B0) : |gsMu (bR bz) j l| ≤ M0 n B0 := by
  set g := ‖gs (bR bz) l‖ ^ 2
  have hg : 0 < g := gs_norm_sq_pos hP hl
  have hB' : (1 : ℝ) ≤ B0 := by exact_mod_cast hB
  -- `μ² g ≤ ‖b_j‖²`
  have hcs : gsMu (bR bz) j l ^ 2 * g ≤ ‖bR bz j‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (gs (bR bz) l) (bR bz j)
    have h2 : gsMu (bR bz) j l ^ 2 * g = ⟪gs (bR bz) l, bR bz j⟫ ^ 2 / g := by
      simp only [gsMu, g]; field_simp
    rw [h2, div_le_iff₀ hg]
    have : ⟪gs (bR bz) l, bR bz j⟫ ^ 2 ≤ (‖gs (bR bz) l‖ * ‖bR bz j‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  -- `1/g ≤ d_l ≤ B0^l`
  have hgl : 1 ≤ g * dz bz l := by
    simp only [g]; rw [gs_norm_sq_eq hP hl]
    have := one_le_dz hP (l := l + 1) (by omega)
    have h0 : (0 : ℝ) < dz bz l := by exact_mod_cast hP l hl.le
    rw [div_mul_cancel₀ _ h0.ne']; exact this
  have hdl := dz_le_pow hgs hl.le
  have hpow : (B0 : ℝ) ^ l ≤ (B0 : ℝ) ^ n := pow_le_pow_right₀ hB' hl.le
  have hμ2 : gsMu (bR bz) j l ^ 2 ≤ n * (B0 : ℝ) ^ (n + 1) := by
    have : gsMu (bR bz) j l ^ 2 ≤ ‖bR bz j‖ ^ 2 * dz bz l := by
      have h0 : (0 : ℝ) ≤ gsMu (bR bz) j l ^ 2 := sq_nonneg _
      nlinarith
    calc _ ≤ ‖bR bz j‖ ^ 2 * dz bz l := this
      _ ≤ (n * B0) * (B0 : ℝ) ^ n := by
          apply mul_le_mul hj (hdl.trans hpow) (by exact_mod_cast (hP l hl.le).le) (by positivity)
      _ = n * (B0 : ℝ) ^ (n + 1) := by ring
  have hM : 1 ≤ M0 n B0 := by
    unfold M0
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (1 : ℝ) ≤ (B0 : ℝ) ^ (n + 1) := one_le_pow₀ hB'
    nlinarith
  have : gsMu (bR bz) j l ^ 2 ≤ M0 n B0 ^ 2 := by
    calc _ ≤ M0 n B0 := hμ2
      _ ≤ M0 n B0 ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' this (by linarith) |> fun h => abs_le.2 h

theorem norm_sq_row_le {b : ℕ → EuclideanSpace ℝ (Fin m)} {j : ℕ} {B0 c : ℝ}
    (hgs : ∀ l ≤ j, ‖gs b l‖ ^ 2 ≤ B0) (_hc : 0 ≤ c) (hμ : ∀ l < j, |gsMu b j l| ≤ c) :
    ‖b j‖ ^ 2 ≤ B0 * (1 + j * c ^ 2) := by
  rw [norm_sq_gs]
  have hB0 : 0 ≤ B0 := le_trans (by positivity) (hgs 0 (Nat.zero_le _))
  have hterm : ∀ l ∈ Iio j, gsMu b j l ^ 2 * ‖gs b l‖ ^ 2 ≤ c ^ 2 * B0 := by
    intro l hl
    rw [mem_Iio] at hl
    have h1 : gsMu b j l ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ l hl) 2
    exact mul_le_mul h1 (hgs l hl.le) (by positivity) (by positivity)
  have := sum_le_sum hterm
  rw [sum_const, Nat.card_Iio, nsmul_eq_mul] at this
  have := hgs j le_rfl
  nlinarith

/-- A row without size violations has `‖b_j‖² ≤ n B0`. -/
theorem row_le_of_noviol {n B0 : ℕ} {bz : ℕ → Fin m → ℤ} (hP : Pos n bz)
    (hgs : ∀ l < n, ‖gs (bR bz) l‖ ^ 2 ≤ B0) {j : ℕ} (hj : j < n)
    (hnv : ∀ i < j, sizeViol bz j i = false) : ‖bR bz j‖ ^ 2 ≤ n * B0 := by
  have := norm_sq_row_le (b := bR bz) (j := j) (B0 := B0) (c := 1 / 2)
    (fun l hl => hgs l (by omega)) (by norm_num) (fun l hl => by
      have h := hnv l hl
      have : ¬ (1 / 2 < |gsMu (bR bz) j l|) := by
        rw [← sizeViol_iff hP j (by omega : l < n)]; simp [h]
      linarith [not_lt.1 this])
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hB : (0 : ℝ) ≤ B0 := by positivity
  nlinarith

/-! ### Preservation of the invariant -/

theorem Inv_init {n B0 : ℕ} (hB : 1 ≤ B0) {bz : ℕ → Fin m → ℤ} (hP : Pos n bz)
    (hrow : ∀ j < n, ‖bR bz j‖ ^ 2 ≤ B0) : Inv n B0 bz := by
  have hgs : ∀ l < n, ‖gs (bR bz) l‖ ^ 2 ≤ B0 := fun l hl => (gs_sq_le_row _ l).trans (hrow l hl)
  have hrow' : ∀ j < n, ‖bR bz j‖ ^ 2 ≤ n * B0 := by
    intro j hj
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have := hrow j hj
    have hB0 : (0 : ℝ) ≤ B0 := by positivity
    nlinarith
  refine ⟨hP, hgs, ?_⟩
  cases h : findSize n bz with
  | none => simp only [RowsInv, h]; exact hrow'
  | some p =>
    obtain ⟨j, i⟩ := p
    simp only [RowsInv, h]
    obtain ⟨hj, hij, -⟩ := findSize_some h
    refine ⟨fun j' _ hj' => hrow' j' hj', fun l hl => ?_⟩
    have := mu_le_M0 hB hP hgs (by omega : l < n) (hrow' j hj)
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ (j - 1 - i) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ M0 n B0 + 1 / 2 := by linarith [abs_nonneg (gsMu (bR bz) j l)]
    nlinarith

theorem Inv_step {n B0 : ℕ} (hB : 1 ≤ B0) {bz bz' : ℕ → Fin m → ℤ} (hI : Inv n B0 bz)
    (h : stepO n bz = some bz') : Inv n B0 bz' := by
  have hP' := Pos_step hI.pos h
  obtain ⟨hP, hgs, hrows⟩ := hI
  have hMpos : 0 ≤ M0 n B0 := by unfold M0; positivity
  cases hs : findSize n bz with
  | some p =>
    -- size-reduction step
    obtain ⟨j, i⟩ := p
    simp only [stepO, hs, Option.some.injEq] at h
    subst h
    obtain ⟨hj, hij, hv, hprev, hcol⟩ := findSize_some hs
    set r := roundQ (lam bz j i) (dz bz (i + 1))
    have hgs' : ∀ l < n, ‖gs (bR (reduce bz j i r)) l‖ ^ 2 ≤ B0 := by
      intro l hl; rw [gs_reduce bz r hij]; exact hgs l hl
    refine ⟨hP', hgs', ?_⟩
    simp only [RowsInv, hs] at hrows
    obtain ⟨hgt, hμ⟩ := hrows
    have hrow_eq : ∀ j', j' ≠ j → bR (reduce bz j i r) j' = bR bz j' := by
      intro j' hj'; rw [bR_reduce, Function.update_of_ne hj']
    have hmu_eq : ∀ j', j' ≠ j → ∀ l, gsMu (bR (reduce bz j i r)) j' l = gsMu (bR bz) j' l := by
      intro j' hj' l; simp only [gsMu, gs_reduce bz r hij, hrow_eq j' hj']
    have hkey : key n bz < key n (reduce bz j i r) := key_reduce hP hs
    cases hs2 : findSize n (reduce bz j i r) with
    | none =>
      simp only [RowsInv, hs2]
      intro j' hj'
      exact row_le_of_noviol hP' hgs' hj' (fun i' hi' => findSize_none hs2 j' hj' i' hi')
    | some p2 =>
      obtain ⟨j2, i2⟩ := p2
      simp only [RowsInv, hs2]
      obtain ⟨hj2, hi2, hv2, -⟩ := findSize_some hs2
      have hk1 : key n bz = j * (n + 1) + (j - i) := by simp [key, hs]
      have hk2 : key n (reduce bz j i r) = j2 * (n + 1) + (j2 - i2) := by simp [key, hs2]
      have hjj2 : j ≤ j2 := by
        by_contra hc
        have : j2 * (n + 1) + (j2 - i2) < j * (n + 1) + (j - i) := by
          have : (j2 + 1) * (n + 1) ≤ j * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have : j2 - i2 ≤ n := by omega
          nlinarith
        omega
      refine ⟨fun j' hj' hj'n => ?_, fun l hl => ?_⟩
      · rw [hrow_eq j' (by omega)]; exact hgt j' (by omega) hj'n
      · rcases Nat.lt_or_ge j j2 with hlt | hge
        · -- new row: it was untouched and short
          rw [hmu_eq j2 (by omega)]
          have := mu_le_M0 hB hP hgs (by omega : l < n) (hgt j2 hlt hj2)
          have h1 : (1 : ℝ) ≤ (3 / 2) ^ (j2 - 1 - i2) := one_le_pow₀ (by norm_num)
          nlinarith
        · -- same row, smaller column
          have hj2e : j2 = j := le_antisymm hge hjj2
          subst hj2e
          have hi2i : i2 < i := by
            by_contra hc
            have : j2 * (n + 1) + (j2 - i2) ≤ j2 * (n + 1) + (j2 - i) := by omega
            omega
          -- `μ'_{jl} = μ_{jl} - r μ_{il}`
          have hd0 : (0 : ℝ) < dz bz (l + 1) := by exact_mod_cast hP (l + 1) (by omega)
          have hmu' : gsMu (bR (reduce bz j2 i r)) j2 l =
              gsMu (bR bz) j2 l - r * gsMu (bR bz) i l := by
            have e := lam_reduce_self bz r hij l
            have e' : (lam (reduce bz j2 i r) j2 l : ℝ) = lam bz j2 l - r * lam bz i l := by
              exact_mod_cast e
            rw [lam_eq_mu hP' _ (by omega : l < n), lam_eq_mu hP _ (by omega : l < n),
              lam_eq_mu hP _ (by omega : l < n), dz_reduce bz r hij] at e'
            have : (dz bz (l + 1) : ℝ) * (gsMu (bR (reduce bz j2 i r)) j2 l -
                (gsMu (bR bz) j2 l - r * gsMu (bR bz) i l)) = 0 := by rw [mul_sub, e']; ring
            rcases mul_eq_zero.1 this with h0 | h0
            · exact absurd h0 hd0.ne'
            · linarith
          -- `|r| ≤ |μ_{ji}| + 1/2`
          have hr : |(r : ℝ)| ≤ |gsMu (bR bz) j2 i| + 1 / 2 := by
            have hsp := roundQ_spec (lam bz j2 i) (dz bz (i + 1)) (hP (i + 1) (by omega))
            have hdi : (0 : ℝ) < dz bz (i + 1) := by exact_mod_cast hP (i + 1) (by omega)
            have hsp' : 2 * |(lam bz j2 i : ℝ) - r * dz bz (i + 1)| ≤ dz bz (i + 1) := by
              exact_mod_cast hsp
            rw [lam_eq_mu hP _ (by omega : i < n)] at hsp'
            have : |(dz bz (i + 1) : ℝ) * (gsMu (bR bz) j2 i - r)| * 2 ≤ dz bz (i + 1) := by
              rw [show (dz bz (i + 1) : ℝ) * (gsMu (bR bz) j2 i - r) =
                dz bz (i + 1) * gsMu (bR bz) j2 i - r * dz bz (i + 1) by ring]; linarith
            rw [abs_mul, abs_of_pos hdi] at this
            have : |gsMu (bR bz) j2 i - r| ≤ 1 / 2 := by nlinarith
            have := abs_sub_abs_le_abs_sub (r : ℝ) (gsMu (bR bz) j2 i)
            rw [abs_sub_comm] at this
            linarith
          -- `|μ_{il}| ≤ 1/2` (row `i < j` has no violation)
          have hμil : |gsMu (bR bz) i l| ≤ 1 / 2 := by
            have h := hprev i hij l (by omega)
            have : ¬ (1 / 2 < |gsMu (bR bz) i l|) := by
              rw [← sizeViol_iff hP i (by omega : l < n)]; simp [h]
            linarith [not_lt.1 this]
          set E := (3 / 2 : ℝ) ^ (j2 - 1 - i) * (M0 n B0 + 1 / 2)
          have hEl := hμ l (by omega)
          have hEi := hμ i le_rfl
          rw [hmu']
          have h1 : |gsMu (bR bz) j2 l - r * gsMu (bR bz) i l| ≤
              |gsMu (bR bz) j2 l| + |(r : ℝ)| * (1 / 2) := by
            calc _ ≤ |gsMu (bR bz) j2 l| + |(r : ℝ) * gsMu (bR bz) i l| := abs_sub _ _
              _ ≤ _ := by
                rw [abs_mul]; gcongr
          have h2 : (3 / 2 : ℝ) * E ≤ (3 / 2) ^ (j2 - 1 - i2) * (M0 n B0 + 1 / 2) := by
            have : (3 / 2 : ℝ) ^ (j2 - 1 - i + 1) ≤ (3 / 2) ^ (j2 - 1 - i2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_succ] at this
            simp only [E]
            nlinarith
          nlinarith [abs_nonneg (r : ℝ)]
  | none =>
    -- swap step
    cases hlov : findLov n bz with
    | none => simp [stepO, hs, hlov] at h
    | some k =>
      simp only [stepO, hs, hlov, Option.some.injEq] at h
      subst h
      obtain ⟨hk, hv⟩ := findLov_some hlov
      simp only [RowsInv, hs] at hrows
      have hv' := (lovViol_iff hP hk).1 hv
      set μ := gsMu (bR bz) (k + 1) k
      have gk := gs_norm_sq_pos hP (by omega : k < n)
      have gk1 := gs_norm_sq_pos hP hk
      have hnew_k := gs_swap_k_norm bz k
      -- Gram–Schmidt bound
      have hgs' : ∀ l < n, ‖gs (bR (swapRows bz k)) l‖ ^ 2 ≤ B0 := by
        intro l hl
        by_cases h1 : l = k
        · subst h1; rw [hnew_k]
          have : ‖gs (bR bz) (l + 1)‖ ^ 2 + μ ^ 2 * ‖gs (bR bz) l‖ ^ 2 <
              ‖gs (bR bz) l‖ ^ 2 := by nlinarith [sq_nonneg μ]
          linarith [hgs l hl]
        by_cases h2 : l = k + 1
        · subst h2
          -- `d'_{k+2} = d_{k+2}` gives `g'_{k+1} g'_k = g_{k+1} g_k`
          have e1 := dd_swap_ge bz k (l := k + 2) le_rfl
          rw [dd_succ, dd_succ, dd_succ, dd_succ, dd_swap_le bz k le_rfl, hnew_k] at e1
          have hdk : 0 < dd (bR bz) k := by rw [← dz_eq]; exact_mod_cast hP k (by omega)
          set g' := ‖gs (bR (swapRows bz k)) (k + 1)‖ ^ 2
          have e2 : g' * (‖gs (bR bz) (k + 1)‖ ^ 2 + μ ^ 2 * ‖gs (bR bz) k‖ ^ 2) =
              ‖gs (bR bz) k‖ ^ 2 * ‖gs (bR bz) (k + 1)‖ ^ 2 := by
            have := mul_left_cancel₀ hdk.ne' (by linarith [e1] : dd (bR bz) k *
              ((‖gs (bR bz) (k + 1)‖ ^ 2 + μ ^ 2 * ‖gs (bR bz) k‖ ^ 2) * g') =
              dd (bR bz) k * (‖gs (bR bz) k‖ ^ 2 * ‖gs (bR bz) (k + 1)‖ ^ 2))
            linarith
          have : g' ≤ ‖gs (bR bz) k‖ ^ 2 := by
            set S := ‖gs (bR bz) (k + 1)‖ ^ 2 + μ ^ 2 * ‖gs (bR bz) k‖ ^ 2
            have hS : ‖gs (bR bz) (k + 1)‖ ^ 2 ≤ S := by
              simp only [S]; nlinarith [sq_nonneg μ]
            have hSpos : 0 < S := lt_of_lt_of_le gk1 hS
            have : g' * S ≤ ‖gs (bR bz) k‖ ^ 2 * S := by
              rw [e2]; exact mul_le_mul_of_nonneg_left hS gk.le
            exact le_of_mul_le_mul_right this hSpos
          linarith [hgs k (by omega)]
        rw [gs_swap_other bz k h1 h2]; exact hgs l hl
      refine ⟨hP', hgs', ?_⟩
      -- every row of the swapped basis is short
      have hshort : ∀ j < n, ‖bR (swapRows bz k) j‖ ^ 2 ≤ n * B0 := by
        intro j hj
        rw [bR_swap]
        exact hrows _ (swap_lt (by omega : n ≠ k + 1) hj)
      cases hs2 : findSize n (swapRows bz k) with
      | none => simp only [RowsInv, hs2]; exact hshort
      | some p2 =>
        obtain ⟨j2, i2⟩ := p2
        simp only [RowsInv, hs2]
        obtain ⟨hj2, hi2, -⟩ := findSize_some hs2
        refine ⟨fun j' _ hj' => hshort j' hj', fun l hl => ?_⟩
        have := mu_le_M0 hB hP' hgs' (by omega : l < n) (hshort j2 hj2)
        have h1 : (1 : ℝ) ≤ (3 / 2) ^ (j2 - 1 - i2) := one_le_pow₀ (by norm_num)
        nlinarith

/-! ### Consequences -/

theorem Inv.row_le {n B0 : ℕ} (hB : 1 ≤ B0) {bz : ℕ → Fin m → ℤ} (hI : Inv n B0 bz)
    {j : ℕ} (hj : j < n) : ‖bR bz j‖ ^ 2 ≤ Xb n B0 := by
  obtain ⟨hP, hgs, hrows⟩ := hI
  have hB' : (1 : ℝ) ≤ B0 := by exact_mod_cast hB
  have hMpos : 0 ≤ M0 n B0 := by unfold M0; positivity
  have hX : (n : ℝ) * B0 ≤ Xb n B0 := by
    unfold Xb
    have : (n : ℝ) ≤ n * (2 ^ n * (M0 n B0 + 1)) ^ 2 := by
      have : (1 : ℝ) ≤ (2 ^ n * (M0 n B0 + 1)) ^ 2 := by
        have : (1 : ℝ) ≤ 2 ^ n * (M0 n B0 + 1) := by
          have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num); nlinarith
        nlinarith
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    nlinarith
  cases hs : findSize n bz with
  | none =>
    simp only [RowsInv, hs] at hrows
    exact (hrows j hj).trans hX
  | some p =>
    obtain ⟨j0, i0⟩ := p
    simp only [RowsInv, hs] at hrows
    obtain ⟨hj0, hi0, -, hprev, hcol⟩ := findSize_some hs
    obtain ⟨hgt, hμ⟩ := hrows
    rcases Nat.lt_trichotomy j j0 with h1 | h1 | h1
    · exact (row_le_of_noviol hP hgs hj (hprev j h1)).trans hX
    · subst h1
      have hc : 0 ≤ 2 ^ n * (M0 n B0 + 1) := by positivity
      have := norm_sq_row_le (b := bR bz) (j := j) (B0 := B0) (c := 2 ^ n * (M0 n B0 + 1))
        (fun l hl => hgs l (by omega)) hc (fun l hl => by
          rcases Nat.lt_or_ge i0 l with h2 | h2
          · have h := hcol l h2 hl
            have : ¬ (1 / 2 < |gsMu (bR bz) j l|) := by
              rw [← sizeViol_iff hP j (by omega : l < n)]; simp [h]
            have : (1 : ℝ) ≤ 2 ^ n * (M0 n B0 + 1) := by
              have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num); nlinarith
            linarith [not_lt.1 ‹¬ (1 / 2 < |gsMu (bR bz) j l|)›]
          · have h := hμ l h2
            have : (3 / 2 : ℝ) ^ (j - 1 - i0) ≤ 2 ^ n := by
              calc (3 / 2 : ℝ) ^ (j - 1 - i0) ≤ 2 ^ (j - 1 - i0) :=
                    pow_le_pow_left₀ (by norm_num) (by norm_num) _
                _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
            have : (3 / 2 : ℝ) ^ (j - 1 - i0) * (M0 n B0 + 1 / 2) ≤ 2 ^ n * (M0 n B0 + 1) := by
              apply mul_le_mul this (by linarith) (by positivity) (by positivity)
            linarith)
      unfold Xb
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
      have : (j : ℝ) * (2 ^ n * (M0 n B0 + 1)) ^ 2 ≤ n * (2 ^ n * (M0 n B0 + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hj' (sq_nonneg _)
      have hB0 : (0 : ℝ) ≤ B0 := by positivity
      nlinarith
    · exact (hgt j h1 hj).trans hX

theorem norm_proj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (l : ℕ) (x : E) : ‖proj b l x‖ ≤ ‖x‖ := by
  have h : ⟪proj b l x, x - proj b l x⟫ = 0 :=
    (mem_orthogonal' _ _).1 (proj_mem_orth b l x) _ (sub_proj_mem b l x)
  have := pyth h
  rw [add_sub_cancel] at this
  have : ‖proj b l x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [this]; nlinarith [sq_nonneg ‖x - proj b l x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem abs_U_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (l : ℕ) (x y : E) : |U b l x y| ≤ dd b l * (‖x‖ * ‖y‖) := by
  rw [U, abs_mul, abs_of_nonneg (dd_nonneg b l)]
  apply mul_le_mul_of_nonneg_left _ (dd_nonneg b l)
  calc _ ≤ ‖proj b l x‖ * ‖proj b l y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖y‖ := mul_le_mul (norm_proj_le b l x) (norm_proj_le b l y)
        (norm_nonneg _) (norm_nonneg _)

theorem abs_coord_le (x : Fin m → ℤ) (s : Fin m) : ((x s : ℝ)) ^ 2 ≤ ‖toE x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have : ((x s : ℝ)) ^ 2 = ‖(toE x) s‖ ^ 2 := by simp [toE]
  rw [this]
  exact single_le_sum (f := fun t => ‖(toE x) t‖ ^ 2) (fun _ _ => by positivity) (mem_univ s)

end IntegerFactorization.LLL
