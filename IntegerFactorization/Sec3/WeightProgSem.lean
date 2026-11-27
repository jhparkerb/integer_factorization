import IntegerFactorization.Sec3.WeightDefs
import IntegerFactorization.Sec3.WeightFormula

/-!
# Semantics for the evaluator program of `lemma_3_5_1_eval`

Pure facts: the pairs `(pₗ, eₗ)` of the factorization word, the exponent `v_q(n)` as a sum over
the pairs, and the running accumulators (`c`, `F`, `m`) over a set `S` of primes already
processed.
-/

namespace IntegerFactorization

open Finset
open scoped Nat

namespace WS

/-- Prime of pair `j`, exponent of pair `j` (as integers). -/
def pz (fac : List ℤ) (j : ℕ) : ℤ := fac.getD (2 * j) 0
def ez (fac : List ℤ) (j : ℕ) : ℤ := fac.getD (2 * j + 1) 0
/-- Prime of pair `j`, exponent of pair `j` (as naturals). -/
def pl (fac : List ℤ) (j : ℕ) : ℕ := (pz fac j).toNat
def el (fac : List ℤ) (j : ℕ) : ℕ := (ez fac j).toNat

variable {fac : List ℤ}

theorem decode_eq : ∀ (L : List ℤ), Even L.length →
    decodeFactored L = ∏ j ∈ range (L.length / 2), pl L j ^ el L j
  | [], _ => by simp [decodeFactored]
  | [x], h => by simp at h
  | p :: e :: rest, h => by
    have h' : Even rest.length := by
      simp only [List.length_cons] at h
      rcases h with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have ih := decode_eq rest h'
    have hl : (p :: e :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [hl, Finset.prod_range_succ', decodeFactored, ih, mul_comm]
    congr 1

/-- `v_q(n) = ∑ᵢ [pᵢ = q] eᵢ`. -/
theorem fact_eq (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime) (q : ℕ) :
    (decodeFactored fac).factorization q =
      ∑ j ∈ range (fac.length / 2), if pl fac j = q then el fac j else 0 := by
  rw [decode_eq fac hev, Nat.factorization_prod (fun j hj => pow_ne_zero _
    (hP j (mem_range.1 hj)).ne_zero)]
  rw [Finset.sum_apply']
  refine Finset.sum_congr rfl fun j hj => ?_
  have := hP j (mem_range.1 hj)
  rw [Nat.factorization_pow, Finsupp.smul_apply, this.factorization, Finsupp.single_apply]
  by_cases h : pl fac j = q <;> simp [h]

theorem decode_ne_zero (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime) :
    decodeFactored fac ≠ 0 := by
  rw [decode_eq fac hev]
  exact Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hP j (mem_range.1 hj)).ne_zero

/-- A prime factor of `n` is a `pⱼ`. -/
theorem mem_pf_iff (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime) {q : ℕ} :
    q ∈ (decodeFactored fac).primeFactors ↔
      q ∈ (range (fac.length / 2)).image (pl fac) ∧ 0 < (decodeFactored fac).factorization q := by
  have hn := decode_ne_zero hev hP
  constructor
  · intro h
    have hpos : 0 < (decodeFactored fac).factorization q := by
      have := Nat.prime_of_mem_primeFactors h
      exact this.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h)
    refine ⟨?_, hpos⟩
    rw [fact_eq hev hP] at hpos
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    by_contra hc; exact hne (by simp [hc])
  · rintro ⟨-, h⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.ne'

/-! ### Accumulators over a set of processed primes -/

/-- `q ∈ P(y)`. -/
def inP (y q : ℕ) : Prop := y < 2 * q ∧ q ≤ y

instance (y : ℕ) : DecidablePred (inP y) := fun q => inferInstanceAs (Decidable (_ ∧ _))

/-- `c`: total exponent over the primes of `S` in `P(y)`. -/
def cS (y n : ℕ) (S : Finset ℕ) : ℕ := ∑ q ∈ S.filter (inP y), n.factorization q

/-- `F`: product of the `v_q(n)!` over the primes of `S` in `P(y)` with `v_q(n) ≤ 4u`. -/
def FS (y u n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ q ∈ S.filter (fun q => inP y q ∧ n.factorization q ≤ 4 * u), (n.factorization q)!

/-- `m`: the part of `n` on the primes of `S` outside `P(y)`. -/
def MS (y n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ q ∈ S.filter (fun q => ¬ inP y q), q ^ n.factorization q

variable {y u n : ℕ} {S : Finset ℕ} {q : ℕ}

theorem cS_insert (hq : q ∉ S) :
    cS y n (insert q S) = cS y n S + if inP y q then n.factorization q else 0 := by
  unfold cS
  by_cases h : inP y q
  · rw [Finset.filter_insert, ite_eq_left h, Finset.sum_insert (by simp [hq]), add_comm,
      ite_eq_left h]
  · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h, add_zero]

theorem FS_insert (hq : q ∉ S) :
    FS y u n (insert q S) =
      FS y u n S * if inP y q ∧ n.factorization q ≤ 4 * u then (n.factorization q)! else 1 := by
  unfold FS
  by_cases h : inP y q ∧ n.factorization q ≤ 4 * u
  · rw [Finset.filter_insert, ite_eq_left h, Finset.prod_insert (by simp [hq]), mul_comm,
      ite_eq_left h]
  · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h, mul_one]

theorem MS_insert (hq : q ∉ S) :
    MS y n (insert q S) = MS y n S * if ¬ inP y q then q ^ n.factorization q else 1 := by
  unfold MS
  by_cases h : ¬ inP y q
  · rw [Finset.filter_insert, ite_eq_left h, Finset.prod_insert (by simp [hq]), mul_comm,
      ite_eq_left h]
  · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h, mul_one]

theorem cS_final : cS y n n.primeFactors = ∑ q ∈ pPart y n, n.factorization q := rfl

theorem MS_final : MS y n n.primeFactors = offPart y n := by
  unfold MS offPart
  rw [Finset.filter_not]
  rfl

theorem FS_final (hc : ∑ q ∈ pPart y n, n.factorization q ≤ 4 * u) :
    ((FS y u n n.primeFactors : ℕ) : ℚ) = ∏ q ∈ pPart y n, ((n.factorization q)! : ℚ) := by
  unfold FS
  push_cast
  have : n.primeFactors.filter (fun q => inP y q ∧ n.factorization q ≤ 4 * u) = pPart y n := by
    ext q
    rw [Finset.mem_filter, WF.mem_pPart]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, le_trans ?_ hc⟩
      exact Finset.single_le_sum (f := fun q => n.factorization q) (fun _ _ => Nat.zero_le _)
        ((WF.mem_pPart).2 ⟨h1, h2⟩)
  rw [this]

/-! ### The set of processed primes -/

/-- The primes of `n` among the first `i` pairs. -/
def Sset (pl : ℕ → ℕ) (n i : ℕ) : Finset ℕ :=
  ((range i).image pl).filter (· ∈ n.primeFactors)

theorem Sset_succ_new {pl : ℕ → ℕ} {i : ℕ} (h1 : pl i ∉ (range i).image pl)
    (h2 : pl i ∈ n.primeFactors) :
    Sset pl n (i + 1) = insert (pl i) (Sset pl n i) ∧ pl i ∉ Sset pl n i := by
  refine ⟨?_, fun h => h1 (Finset.mem_filter.1 h).1⟩
  ext q
  simp only [Sset, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hq⟩
    rcases hj with hj | rfl
    · exact Or.inr ⟨⟨j, hj, rfl⟩, hq⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨j, hj, rfl⟩, hq⟩)
    · exact ⟨⟨i, Or.inr rfl, rfl⟩, h2⟩
    · exact ⟨⟨j, Or.inl hj, rfl⟩, hq⟩

theorem Sset_succ_old {pl : ℕ → ℕ} {i : ℕ}
    (h : pl i ∈ (range i).image pl ∨ pl i ∉ n.primeFactors) :
    Sset pl n (i + 1) = Sset pl n i := by
  ext q
  simp only [Sset, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
    Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hq⟩
    rcases hj with hj | rfl
    · exact ⟨⟨j, hj, rfl⟩, hq⟩
    · rcases h with h | h
      · exact ⟨by simpa using h, hq⟩
      · exact absurd hq h
  · rintro ⟨⟨j, hj, rfl⟩, hq⟩
    exact ⟨⟨j, Or.inl hj, rfl⟩, hq⟩

theorem Sset_subset (pl : ℕ → ℕ) (n i : ℕ) : Sset pl n i ⊆ n.primeFactors :=
  fun _ hq => (Finset.mem_filter.1 hq).2

theorem card_Sset_le (pl : ℕ → ℕ) (n i : ℕ) : (Sset pl n i).card ≤ i :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

theorem Sset_full (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime) :
    Sset (pl fac) (decodeFactored fac) (fac.length / 2) = (decodeFactored fac).primeFactors := by
  ext q
  rw [Sset, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨((mem_pf_iff hev hP).1 h).1, h⟩

/-! ### Bounds -/

theorem FS_le : FS y u n S ≤ (4 * u)! ^ S.card := by
  unfold FS
  refine (Finset.prod_le_pow_card _ _ (4 * u)! fun q hq => ?_).trans ?_
  · exact Nat.factorial_le (Finset.mem_filter.1 hq).2.2
  · exact Nat.pow_le_pow_right (Nat.factorial_pos _) (Finset.card_filter_le _ _)

theorem sum_ex_le (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime) :
    ∑ q ∈ (decodeFactored fac).primeFactors, (decodeFactored fac).factorization q ≤
      ∑ j ∈ range (fac.length / 2), el fac j := by
  simp_rw [fact_eq hev hP]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

theorem cS_le (hev : Even fac.length) (hP : ∀ j < fac.length / 2, (pl fac j).Prime)
    (hS : S ⊆ (decodeFactored fac).primeFactors) :
    cS y (decodeFactored fac) S ≤ ∑ j ∈ range (fac.length / 2), el fac j := by
  refine le_trans ?_ (sum_ex_le hev hP)
  exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hS)

end WS




end IntegerFactorization
