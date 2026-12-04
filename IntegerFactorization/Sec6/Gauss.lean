module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Deterministic `𝔽₂` Gaussian elimination (Definition 6.1, Step 4, PDF p. 46)

"By deterministic `𝔽₂` Gaussian elimination on the `D_row × R_tot` matrix
`[v_{m₁}, …, v_{m_{R_tot}}]` (`R_tot = D_row + 3`), compute 3 linearly independent
right-nullspace vectors `x⁽¹⁾, x⁽²⁾, x⁽³⁾ ∈ 𝔽₂^{R_tot}`." (PDF p. 46.)

The matrix is given by its columns `V r = v_{m_r} ∈ 𝔽₂^{D}`; a right-nullspace vector is
`x ∈ 𝔽₂^R` with `∑_r x_r v_r = 0`. Elimination processes the columns `v_0, v_1, …` in order,
reducing each against the pivots found so far while recording the combination of the `v_r` it
equals. A column that reduces to `0` yields a null vector (its recorded combination); otherwise
the reduced column becomes a new pivot at its first nonzero coordinate. The first three null
vectors found are returned.

* `gaussKernel_sound`: a returned triple is linearly independent and in the null space.
* `gaussKernel_complete`: if three linearly independent null vectors exist, a triple is
  returned. (Elimination finds `R − rank` null vectors.)
-/

namespace IntegerFactorization

namespace Gauss

variable {R D : ℕ}

/-- A pivot: its column index `col`, its reduced vector `row` (with `row col = 1`), and the
combination `comb` of the input columns that equals `row`. -/
structure Piv (R D : ℕ) where
  col : Fin D
  row : Fin D → ZMod 2
  comb : Fin R → ZMod 2

/-- One reduction step against pivot `p`: clear coordinate `p.col`. -/
def redStep (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) (p : Piv R D) :
    (Fin D → ZMod 2) × (Fin R → ZMod 2) :=
  if vc.1 p.col = 0 then vc else (vc.1 + p.row, vc.2 + p.comb)

/-- Reduce `(v, c)` against the pivots `ps`, in order. -/
def reduce (ps : List (Piv R D)) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    (Fin D → ZMod 2) × (Fin R → ZMod 2) :=
  ps.foldl redStep vc

/-- The first nonzero coordinate of `v`, if any. -/
def firstNZ (v : Fin D → ZMod 2) : Option (Fin D) := (List.finRange D).find? fun j => v j ≠ 0

/-- Elimination state: the pivots, and the null vectors found, each with the index of the column
that produced it. -/
abbrev State (R D : ℕ) := List (Piv R D) × List (Fin R × (Fin R → ZMod 2))

/-- Record column `i` once reduced to `vc`: a null vector (its combination) if `vc.1 = 0`, else a
new pivot at the first nonzero coordinate. -/
def recordCol (st : State R D) (i : Fin R) (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) :
    State R D :=
  match firstNZ vc.1 with
  | none => (st.1, st.2 ++ [(i, vc.2)])
  | some j => (st.1 ++ [⟨j, vc.1, vc.2⟩], st.2)

/-- Process column `i`. -/
def step (V : Fin R → Fin D → ZMod 2) (st : State R D) (i : Fin R) : State R D :=
  recordCol st i (reduce st.1 (V i, Pi.single i 1))

/-- Process the columns `0, …, n − 1`. -/
def run (V : Fin R → Fin D → ZMod 2) : ℕ → State R D
  | 0 => ([], [])
  | n + 1 => if h : n < R then step V (run V n) ⟨n, h⟩ else run V n

/-- The first three null vectors of a list, if there are three. -/
def firstThree (l : List (Fin R × (Fin R → ZMod 2))) : Option (Fin 3 → Fin R → ZMod 2) :=
  match l with
  | a :: b :: c :: _ => some ![a.2, b.2, c.2]
  | _ => none

/-- **Step 4's Gaussian elimination**: the first three null vectors found, if there are three. -/
def gaussKernel (V : Fin R → Fin D → ZMod 2) : Option (Fin 3 → Fin R → ZMod 2) :=
  firstThree (run V R).2

/-! ### Correctness -/

/-- `∑_r c_r V_r`. -/
def comb (V : Fin R → Fin D → ZMod 2) (c : Fin R → ZMod 2) : Fin D → ZMod 2 := ∑ r, c r • V r

theorem comb_add (V : Fin R → Fin D → ZMod 2) (c c' : Fin R → ZMod 2) :
    comb V (c + c') = comb V c + comb V c' := by
  simp [comb, add_smul, Finset.sum_add_distrib]

theorem zmod2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-- The invariant after processing the columns `< n`. -/
structure Inv (V : Fin R → Fin D → ZMod 2) (n : ℕ) (st : State R D) : Prop where
  piv_comb : ∀ p ∈ st.1, comb V p.comb = p.row
  piv_one : ∀ p ∈ st.1, p.row p.col = 1
  piv_supp : ∀ p ∈ st.1, ∀ i : Fin R, n ≤ i → p.comb i = 0
  piv_tri : ∀ a b : ℕ, (ha : a < st.1.length) → (hb : b < st.1.length) → a < b →
    st.1[b].row st.1[a].col = 0
  ker_comb : ∀ k ∈ st.2, comb V k.2 = 0
  ker_one : ∀ k ∈ st.2, k.2 k.1 = 1
  ker_supp : ∀ k ∈ st.2, ∀ i : Fin R, k.1 < i → k.2 i = 0
  ker_lt : ∀ k ∈ st.2, (k.1 : ℕ) < n
  ker_mono : ∀ a b : ℕ, (ha : a < st.2.length) → (hb : b < st.2.length) → a < b →
    st.2[a].1 < st.2[b].1
  count : st.1.length + st.2.length = n

/-- Reduction preserves `v = ∑ c_r V_r`, keeps `c` zero at indices where all pivot
combinations vanish, and clears the pivot columns. -/
theorem reduce_spec (V : Fin R → Fin D → ZMod 2) (ps : List (Piv R D))
    (hcomb : ∀ p ∈ ps, comb V p.comb = p.row) (hone : ∀ p ∈ ps, p.row p.col = 1)
    (htri : ∀ a b : ℕ, (ha : a < ps.length) → (hb : b < ps.length) → a < b →
      ps[b].row ps[a].col = 0)
    (vc : (Fin D → ZMod 2) × (Fin R → ZMod 2)) (hvc : comb V vc.2 = vc.1) :
    comb V (reduce ps vc).2 = (reduce ps vc).1 ∧
    (∀ i, (∀ p ∈ ps, p.comb i = 0) → (reduce ps vc).2 i = vc.2 i) ∧
    ∀ p ∈ ps, (reduce ps vc).1 p.col = 0 := by
  induction ps using List.reverseRecOn with
  | nil => exact ⟨hvc, fun i _ => rfl, fun p hp => absurd hp List.not_mem_nil⟩
  | append_singleton qs p ih =>
    have hq : ∀ q ∈ qs, q ∈ qs ++ [p] := fun q hq => List.mem_append_left _ hq
    have hp : p ∈ qs ++ [p] := List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨h1, h2, h3⟩ := ih (fun q h => hcomb q (hq q h)) (fun q h => hone q (hq q h))
      (fun a b ha hb hab => by
        have := htri a b (by simp; omega) (by simp; omega) hab
        simpa [List.getElem_append_left ha, List.getElem_append_left hb] using this)
    -- `p` is zero at the columns of the earlier pivots
    have hpz : ∀ q ∈ qs, p.row q.col = 0 := by
      intro q hqm
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hqm
      have := htri a qs.length (by simp; omega) (by simp) ha
      simpa [List.getElem_append_left ha] using this
    unfold reduce at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set r := List.foldl redStep vc qs
    unfold redStep
    split_ifs with hz
    · refine ⟨h1, fun i hi => h2 i fun q hqm => hi q (hq q hqm), fun q hqm => ?_⟩
      rcases List.mem_append.1 hqm with hqm | hqm
      · exact h3 q hqm
      · rw [List.mem_singleton.1 hqm]; exact hz
    · refine ⟨?_, fun i hi => ?_, fun q hqm => ?_⟩
      · rw [comb_add, h1, hcomb p hp]
      · simp only [Pi.add_apply, hi p hp, add_zero]
        exact h2 i fun q hqm => hi q (hq q hqm)
      · rcases List.mem_append.1 hqm with hqm | hqm
        · simp only [Pi.add_apply, h3 q hqm, hpz q hqm, add_zero]
        · rw [List.mem_singleton.1 hqm]
          simp only [Pi.add_apply, zmod2_eq_one hz, hone p hp]
          decide

theorem firstNZ_none {v : Fin D → ZMod 2} (h : firstNZ v = none) : v = 0 := by
  funext j
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  simpa using this

theorem firstNZ_some {v : Fin D → ZMod 2} {j : Fin D} (h : firstNZ v = some j) : v j = 1 := by
  have := List.find?_some h
  exact zmod2_eq_one (by simpa using this)

theorem step_none (V : Fin R → Fin D → ZMod 2) (st : State R D) (i : Fin R)
    (h : firstNZ (reduce st.1 (V i, Pi.single i 1)).1 = none) :
    step V st i = (st.1, st.2 ++ [(i, (reduce st.1 (V i, Pi.single i 1)).2)]) := by
  simp only [step, recordCol, h]

theorem step_some (V : Fin R → Fin D → ZMod 2) (st : State R D) (i : Fin R) {j : Fin D}
    (h : firstNZ (reduce st.1 (V i, Pi.single i 1)).1 = some j) :
    step V st i = (st.1 ++ [⟨j, (reduce st.1 (V i, Pi.single i 1)).1,
      (reduce st.1 (V i, Pi.single i 1)).2⟩], st.2) := by
  simp only [step, recordCol, h]

theorem inv_step (V : Fin R → Fin D → ZMod 2) {n : ℕ} {st : State R D} (hI : Inv V n st)
    (hn : n < R) : Inv V (n + 1) (step V st ⟨n, hn⟩) := by
  set i : Fin R := ⟨n, hn⟩
  have hvc : comb V (Pi.single i 1 : Fin R → ZMod 2) = V i := by
    simp [comb, Pi.single_apply]
  obtain ⟨h1, h2, h3⟩ := reduce_spec V st.1 hI.piv_comb hI.piv_one hI.piv_tri (V i, Pi.single i 1)
    hvc
  set vc := reduce st.1 (V i, Pi.single i 1) with hvcdef
  -- the recorded combination is `1` at `i` and `0` above `i`
  have hci : vc.2 i = 1 := by
    rw [h2 i fun p hp => hI.piv_supp p hp i le_rfl]; simp
  have hcabove : ∀ j : Fin R, n ≤ j → j ≠ i → vc.2 j = 0 := by
    intro j hj hji
    rw [h2 j fun p hp => hI.piv_supp p hp j hj]
    simp [hji]
  have hcsupp : ∀ j : Fin R, n + 1 ≤ j → vc.2 j = 0 := fun j hj =>
    hcabove j (by omega) fun h => by rw [h] at hj; simp [i] at hj
  cases hf : firstNZ vc.1 with
  | none =>
    rw [step_none V st i hf]
    have hv0 := firstNZ_none hf
    refine ⟨hI.piv_comb, hI.piv_one, fun p hp j hj => hI.piv_supp p hp j (by omega),
      hI.piv_tri, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact hI.ker_comb k hk
      · rw [List.mem_singleton.1 hk]; exact h1.trans hv0
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact hI.ker_one k hk
      · rw [List.mem_singleton.1 hk]; exact hci
    · intro k hk j hj
      rcases List.mem_append.1 hk with hk | hk
      · exact hI.ker_supp k hk j hj
      · rw [List.mem_singleton.1 hk] at hj ⊢
        exact hcabove j (le_of_lt hj) (ne_of_gt hj)
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact (hI.ker_lt k hk).trans (Nat.lt_succ_self n)
      · rw [List.mem_singleton.1 hk]; exact Nat.lt_succ_self n
    · intro a b ha hb hab
      simp only [List.length_append, List.length_singleton] at ha hb
      by_cases hb' : b < st.2.length
      · have := hI.ker_mono a b (by omega) hb' hab
        simpa [List.getElem_append_left hb', List.getElem_append_left (by omega : a < st.2.length)]
          using this
      · have hbe : b = st.2.length := by omega
        subst hbe
        rw [List.getElem_append_left (by omega : a < st.2.length), List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact hI.ker_lt _ (List.getElem_mem _)
    · simp only [List.length_append, List.length_singleton]; have := hI.count; omega
  | some j =>
    rw [step_some V st i hf]
    have hvj := firstNZ_some hf
    refine ⟨?_, ?_, ?_, ?_, hI.ker_comb, hI.ker_one, hI.ker_supp,
      fun k hk => (hI.ker_lt k hk).trans (Nat.lt_succ_self n), hI.ker_mono, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hI.piv_comb p hp
      · rw [List.mem_singleton.1 hp]; exact h1
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hI.piv_one p hp
      · rw [List.mem_singleton.1 hp]; exact hvj
    · intro p hp j' hj'
      rcases List.mem_append.1 hp with hp | hp
      · exact hI.piv_supp p hp j' (by omega)
      · rw [List.mem_singleton.1 hp]; exact hcsupp j' hj'
    · intro a b ha hb hab
      simp only [List.length_append, List.length_singleton] at ha hb
      by_cases hb' : b < st.1.length
      · have := hI.piv_tri a b (by omega) hb' hab
        simpa [List.getElem_append_left hb', List.getElem_append_left (by omega : a < st.1.length)]
          using this
      · have hbe : b = st.1.length := by omega
        subst hbe
        rw [List.getElem_append_left (by omega : a < st.1.length), List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact h3 _ (List.getElem_mem _)
    · simp only [List.length_append, List.length_singleton]; have := hI.count; omega

theorem inv_run (V : Fin R → Fin D → ZMod 2) : ∀ n ≤ R, Inv V n (run V n)
  | 0, _ => ⟨by simp [run], by simp [run], by simp [run], by simp [run], by simp [run],
      by simp [run], by simp [run], by simp [run], by simp [run], by simp [run]⟩
  | n + 1, h => by
    have hn : n < R := by omega
    simp only [run, hn, ↓reduceDIte]
    exact inv_step V (inv_run V n hn.le) hn

/-- A family that is triangular with unit diagonal (`u k (c k) = 1`, `u j (c k) = 0` for
`k < j`) is linearly independent over `𝔽₂`. -/
theorem li_of_tri {n m : ℕ} (u : Fin n → Fin m → ZMod 2) (c : Fin n → Fin m)
    (h1 : ∀ k, u k (c k) = 1) (h0 : ∀ j k, k < j → u j (c k) = 0) :
    LinearIndependent (ZMod 2) u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ t : ℕ, ∀ k : Fin n, (k : ℕ) = t → g k = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk
      have := congrFun hg (c k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_eq_single k] at this
      · rwa [h1 k, mul_one] at this
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with hlt | hlt
        · rw [ih j (by rw [← hk]; exact hlt) j rfl, zero_mul]
        · rw [h0 j k hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
  exact fun k => key k k rfl

/-- **Soundness**: a returned triple is linearly independent and in the right null space. -/
theorem gaussKernel_sound (V : Fin R → Fin D → ZMod 2) {xs : Fin 3 → Fin R → ZMod 2}
    (h : gaussKernel V = some xs) :
    LinearIndependent (ZMod 2) xs ∧ ∀ s, ∑ r, xs s r • V r = 0 := by
  have hI := inv_run V R le_rfl
  unfold gaussKernel firstThree at h
  split at h
  · rename_i a b c l hl
    cases h
    have ha : a ∈ (run V R).2 := by rw [hl]; simp
    have hb : b ∈ (run V R).2 := by rw [hl]; simp
    have hc : c ∈ (run V R).2 := by rw [hl]; simp
    have hab : a.1 < b.1 := by
      have := hI.ker_mono 0 1 (by rw [hl]; simp) (by rw [hl]; simp) (by omega)
      simpa [hl] using this
    have hbc : b.1 < c.1 := by
      have := hI.ker_mono 1 2 (by rw [hl]; simp) (by rw [hl]; simp) (by omega)
      simpa [hl] using this
    refine ⟨?_, ?_⟩
    · -- reverse the order so the family is lower triangular
      have hrev := li_of_tri (fun k : Fin 3 => (![a.2, b.2, c.2] : Fin 3 → Fin R → ZMod 2) k.rev)
        (fun k : Fin 3 => (![a.1, b.1, c.1] : Fin 3 → Fin R) k.rev)
        (by
          intro k; fin_cases k
          · exact hI.ker_one c hc
          · exact hI.ker_one b hb
          · exact hI.ker_one a ha)
        (by
          intro j k hkj
          fin_cases j <;> fin_cases k <;> simp at hkj ⊢
          · exact hI.ker_supp b hb c.1 hbc
          · exact hI.ker_supp a ha c.1 (hab.trans hbc)
          · exact hI.ker_supp a ha b.1 hab)
      have := hrev.comp Fin.rev Fin.rev_injective
      simpa [Function.comp_def] using this
    · intro s
      fin_cases s
      · exact hI.ker_comb a ha
      · exact hI.ker_comb b hb
      · exact hI.ker_comb c hc
  · cases h

/-- **Completeness**: if three linearly independent right-null vectors exist, elimination finds
three. (It finds `R − rank` of them: the pivots are linearly independent combinations of the
columns.) -/
theorem gaussKernel_complete (V : Fin R → Fin D → ZMod 2)
    (hex : ∃ xs : Fin 3 → Fin R → ZMod 2, LinearIndependent (ZMod 2) xs ∧
      ∀ s, ∑ r, xs s r • V r = 0) : (gaussKernel V).isSome := by
  classical
  obtain ⟨xs, hli, hker⟩ := hex
  have hI := inv_run V R le_rfl
  set st := run V R
  let φ : (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) := Fintype.linearCombination (ZMod 2) V
  have hφ : ∀ x, φ x = comb V x := fun x => by
    simp [φ, Fintype.linearCombination_apply, comb]
  -- `3 ≤ dim ker φ`
  have hk3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hspan : Submodule.span (ZMod 2) (Set.range xs) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, comb]
      exact hker s
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  -- `#pivots ≤ rank φ`
  let u : Fin st.1.length → Fin D → ZMod 2 := fun k => st.1[k].row
  have hu : LinearIndependent (ZMod 2) u :=
    li_of_tri u (fun k => st.1[k].col) (fun k => hI.piv_one _ (List.getElem_mem _))
      (fun j k hkj => hI.piv_tri k j k.2 j.2 hkj)
  have hpiv : st.1.length ≤ Module.finrank (ZMod 2) (LinearMap.range φ) := by
    have hspan : Submodule.span (ZMod 2) (Set.range u) ≤ LinearMap.range φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨st.1[k].comb, by rw [hφ]; exact hI.piv_comb _ (List.getElem_mem _)⟩
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hu, Fintype.card_fin] at this
    exact this
  have hrn := φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  have hcount := hI.count
  have h3 : 3 ≤ st.2.length := by omega
  unfold gaussKernel firstThree
  match hl : st.2, h3 with
  | a :: b :: c :: l, _ => rfl

end Gauss

end IntegerFactorization
