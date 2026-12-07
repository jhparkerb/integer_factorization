module

public import IntegerFactorization.Sec6.BoxSampler

@[expose] public section

/-!
# Values of the checks of the capped `DescentTree` (Definition 4.5, PDF pp. 38–39)

Lemma 4.6(2) (PDF p. 39) is about the algorithm of Definition 4.5; its proof (PDF p. 40) reads
the deterministic filter of `AlgNode` as `A_alg` of Lemma 3.6(4): "the pairs passing the
deterministic filter of `AlgNode` coincide identically with `A_alg` of Lemma 3.6(4)". This file
proves the values of the checks of `Sec6/DescentTreeComp.lean` that are read from a prime
factorization, on every coin sequence:

* `facList m`: the factorization `Factor(m)` returns (`(p, v_p(m))`, `p ∣ m` prime, increasing;
  the list `sortedFactorization m` of `Statement.lean`); `FacSpec fac N`: `Factor(m)` returns it
  for `2 ≤ m < N` (the recursive calls of `FactorPos`, PDF p. 38: "a recursive call to our main
  procedure `Factor(m)` (Definition 6.1) if `m ≥ 2`"); `out_factorPosC`.
* `Comp.out_allC`, `Comp.out_anyC`, `Comp.out_anyPairC`: the list loops compute `List.all`,
  `List.any`, `pairAny`.
* `out_facChecksC`: the three checks "from its prime factorization" (Definition 4.5(2), PDF
  p. 39) are the conditions (ii), (iii′) of `A_alg` (Lemma 3.6(4)): `gcd(Δ′_t, y*_t) ≤ E_gcd`
  (`gcd = ∏_p p^{min(v_p(Δ′_t), v_p(y*_t))}`, `Nat.factorization_gcd`),
  `∏_{p ∣ gcd(Δ′_t, R_anc)} p ≤ E_gcd` (`p ∣ R_anc` iff `p` divides some cross term), and the
  `K₀` check.
* `out_ancCheckC`, `out_allC_ancCheckC`: the per-ancestor checks of the second bullet are
  `1 ≤ Δ_t ≤ ⌊½√N⌋` and the conditions (i), (ii), (iii′) of `A_alg` for `t`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-! ### The factorization returned by `Factor` -/

/-- The prime factorization of `m` as `Factor(m)` returns it: `(p, v_p(m))` for the primes
`p ∣ m`, in increasing order. -/
noncomputable def facList (m : ℕ) : List (ℕ × ℕ) :=
  (m.primeFactors.sort (· ≤ ·)).map fun p => (p, m.factorization p)

theorem length_facList (m : ℕ) : (facList m).length = m.primeFactors.card := by
  simp [facList]

theorem facList_one : facList 1 = [] := by simp [facList]

theorem mem_facList {m : ℕ} {pe : ℕ × ℕ} :
    pe ∈ facList m ↔ pe.1 ∈ m.primeFactors ∧ pe.2 = m.factorization pe.1 := by
  unfold facList
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact ⟨(Finset.mem_sort _).1 hp, rfl⟩
  · rintro ⟨h1, h2⟩
    refine List.mem_map.2 ⟨pe.1, (Finset.mem_sort _).2 h1, ?_⟩
    rw [← h2]

/-- A product over `facList m` is the product over the prime factors of `m`. -/
theorem prod_facList {M : Type} [CommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ((facList m).map g).prod = ∏ p ∈ m.primeFactors, g (p, m.factorization p) := by
  classical
  unfold facList
  rw [List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

/-- A sum over `facList m` is the sum over the prime factors of `m`. -/
theorem sum_facList {M : Type} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ((facList m).map g).sum = ∑ p ∈ m.primeFactors, g (p, m.factorization p) := by
  classical
  unfold facList
  rw [List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

/-- The factorization `facList m` of `m ≥ 1` multiplies back to `m`. -/
theorem facVal_facList {m : ℕ} (hm : 1 ≤ m) : DescCtx.facVal (facList m) = m := by
  unfold DescCtx.facVal
  rw [prod_facList m (fun pe : ℕ × ℕ => pe.1 ^ pe.2)]
  have h := Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact_mod_cast h

/-- `Factor(m)` returns the prime factorization of `m` on every coin sequence, for every
`2 ≤ m < N` (the recursive calls of `FactorPos`, Definition 4.5, PDF p. 38). -/
def FacSpec (fac : ℕ → Comp (List (ℕ × ℕ))) (N : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m < N → ∀ ω, (fac m).out ω = some (facList m)

/-! ### `w̃_{y,u}(n)` from the factorization (Lemma 3.5(1)) -/

/-- For `y`-smooth `n`, a product over the primes of `n` above `y/2` is the product over `P(y)`
(the primes of `P(y)` not dividing `n` have exponent `0`). -/
@[to_additive /-- For `y`-smooth `n`, a sum over the primes of `n` above `y/2` is the sum over
`P(y)`. -/]
theorem prod_primeFactors_dyadic {M : Type} [CommMonoid M] {y n : ℕ} (hs : IsSmooth y n)
    (g : ℕ → M) (hg : g 0 = 1) :
    ∏ p ∈ n.primeFactors with ¬ 2 * p ≤ y, g (n.factorization p) =
      ∏ q ∈ dyadicPrimes y, g (n.factorization q) := by
  refine Finset.prod_subset (fun p hp => ?_) (fun q hq hq' => ?_)
  · rw [Finset.mem_filter] at hp
    exact Weight.mem_primes.2 ⟨Nat.prime_of_mem_primeFactors hp.1, by omega, hs p hp.1⟩
  · have hq2 := (Weight.mem_primes.1 hq).2.1
    have : q ∉ n.primeFactors := fun h => hq' (Finset.mem_filter.2 ⟨h, by omega⟩)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
    rw [this, hg]

/-- **`wtC` computes `w̃`**: on the factorization `facList n` of `n ≥ 1`, the fraction `wtFrac`
that `Primitives.wtC` returns is `w̃_{y,u}(n)` as a reduced fraction, for `y ≥ 4`, `u ≥ 1` (the
closed form `wt_eq_inv_prod_factorial`). -/
theorem wtFrac_facList {y u n : ℕ} (hy : 4 ≤ y) (hu : 1 ≤ u) (hn : 1 ≤ n) :
    wtFrac y u (facList n) = ((wt y u n).num.toNat, (wt y u n).den) := by
  have hcond : ∀ p : ℕ, ((p : ℤ) ≤ (y : ℤ) / 2 ↔ 2 * p ≤ y) := fun p => by
    rw [Int.le_ediv_iff_mul_le (by norm_num)]; omega
  rw [wt_eq_inv_prod_factorial hy hu (by omega)]
  unfold wtFrac
  rw [foldl_wtStep]
  simp only [one_mul, zero_add, Bool.true_and]
  by_cases hs : IsSmooth y n
  · have hall : ((facList n).all fun x => decide (x.1 ≤ y)) = true :=
      List.all_eq_true.2 fun x hx => decide_eq_true (hs x.1 (mem_facList.1 hx).1)
    have hlow : ∀ p ∈ n.primeFactors, ¬ (y : ℤ) < p := fun p hp => by
      have := hs p hp; omega
    -- `M_sm`
    have hM : ((facList n).map fun x => if (y : ℤ) < x.1 then 1
        else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then (x.1 : ℤ) ^ x.2 else 1).prod =
        (smallPrimePart y n : ℤ) := by
      rw [prod_facList, smallPrimePart, Finset.prod_filter, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_right (hlow p hp)]
      by_cases h : 2 * p ≤ y
      · rw [ite_eq_left ((hcond p).2 h), ite_eq_left h]; push_cast; rfl
      · rw [ite_eq_right (fun h' => h ((hcond p).1 h')), ite_eq_right h]; rfl
    -- `E`
    have hE : ((facList n).map fun x => if (y : ℤ) < x.1 then 0
        else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then 0 else (x.2 : ℤ)).sum = (dyadicExpSum y n : ℤ) := by
      have := sum_primeFactors_dyadic hs (fun e => (e : ℤ)) (by simp)
      simp only at this
      rw [sum_facList, dyadicExpSum, Nat.cast_sum, ← this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ite_eq_right (hlow p hp)]
      by_cases h : 2 * p ≤ y
      · rw [ite_eq_left ((hcond p).2 h), ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right (fun h' => h ((hcond p).1 h')), ite_eq_left h]
    -- `∏ e_q!`
    have hF : ((facList n).map fun x => if (y : ℤ) < x.1 then 1
        else if (x.1 : ℤ) ≤ (y : ℤ) / 2 then 1 else (Nat.factorial x.2 : ℤ)).prod =
        (dyadicFactProd y n : ℤ) := by
      have := prod_primeFactors_dyadic hs (fun e => ((Nat.factorial e : ℕ) : ℤ)) (by simp)
      simp only at this
      rw [prod_facList, dyadicFactProd, Nat.cast_prod, ← this, Finset.prod_filter]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_right (hlow p hp)]
      by_cases h : 2 * p ≤ y
      · rw [ite_eq_left ((hcond p).2 h), ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right (fun h' => h ((hcond p).1 h')), ite_eq_left h]
    rw [hall, hM, hE, hF, ite_eq_left rfl, ite_eq_left hs]
    have hD : 0 < dyadicFactProd y n := Finset.prod_pos fun q _ => Nat.factorial_pos _
    by_cases h1 : smallPrimePart y n = 1
    · rw [ite_eq_left (by rw [h1]; rfl), ite_eq_left h1]
      by_cases h2 : dyadicExpSum y n = 4 * u
      · rw [ite_eq_left (by rw [h2]; push_cast; rfl), ite_eq_left h2, one_div,
          Rat.inv_natCast_num_of_pos hD, Rat.inv_natCast_den_of_pos hD]
        simp
      · rw [ite_eq_right (fun h => h2 (by exact_mod_cast h)), ite_eq_right h2]
        simp
    · rw [ite_eq_right (fun h => h1 (by exact_mod_cast h)), ite_eq_right h1]
      by_cases h2 : smallPrimePart y n ∈ dyadicInts y ∧ dyadicExpSum y n + 1 = 4 * u
      · have hI := Weight.mem_ints.1 h2.1
        have hlt : (y : ℤ) / 2 < smallPrimePart y n := by
          by_contra h; exact absurd ((hcond _).1 (not_lt.1 h)) (by omega)
        have hpos : 0 < 4 * u * dyadicFactProd y n := by positivity
        rw [ite_eq_left ⟨hlt, by exact_mod_cast hI.2⟩, ite_eq_left (by exact_mod_cast h2.2),
          ite_eq_left h2,
          show (4 * u * dyadicFactProd y n : ℚ) = ((4 * u * dyadicFactProd y n : ℕ) : ℚ) by
            push_cast; rfl, one_div, Rat.inv_natCast_num_of_pos hpos,
          Rat.inv_natCast_den_of_pos hpos]
        simp only [Int.toNat_one, Prod.mk.injEq, true_and]
        rfl
      · rw [ite_eq_right h2]
        by_cases hlt : (y : ℤ) / 2 < smallPrimePart y n ∧ (smallPrimePart y n : ℤ) ≤ y
        · rw [ite_eq_left hlt, ite_eq_right]
          · simp
          · intro h
            refine h2 ⟨Weight.mem_ints.2 ⟨?_, by exact_mod_cast hlt.2⟩, by exact_mod_cast h⟩
            by_contra h'
            exact absurd ((hcond _).2 (by omega)) (not_le.2 hlt.1)
        · rw [ite_eq_right hlt]; simp
  · have hall : ((facList n).all fun x => decide (x.1 ≤ y)) = false := by
      rw [List.all_eq_false]
      simp only [IsSmooth, not_forall] at hs
      obtain ⟨p, hp, hpy⟩ := hs
      exact ⟨(p, n.factorization p), mem_facList.2 ⟨hp, rfl⟩, by simpa using hpy⟩
    rw [hall, ite_eq_right (by simp), ite_eq_right hs]
    simp

/-- `wtC` on the factorization of `n ≥ 1` returns `w̃_{y,u}(n)`, for `y ≥ 2^{100}`, `u ≥ 10`
(the range of Lemma 3.5(1)). -/
theorem Primitives.out_wtC_facList (prim : Primitives) {y u : ℕ} (hy : 2 ^ 100 ≤ y)
    (hu : 10 ≤ u) {n : ℤ} (hn : 1 ≤ n) (ω : ℕ → Bool) :
    (prim.wtC y u (facList n.toNat)).out ω = some ((wt y u n).num.toNat, (wt y u n).den) := by
  rw [prim.out_wtC, wtFrac_facList (le_trans (by norm_num) hy) (by omega) (by omega),
    Int.toNat_of_nonneg (by omega)]

namespace DescCtx

/-- `FactorPos(m)` (PDF p. 38) returns the prime factorization of `m`, `1 ≤ m < N`. -/
theorem out_factorPosC {fac : ℕ → Comp (List (ℕ × ℕ))} {N : ℕ} (hfac : FacSpec fac N) {m : ℤ}
    (h1 : 1 ≤ m) (h2 : m < N) (ω : ℕ → Bool) :
    (factorPosC fac m).out ω = some (facList m.toNat) := by
  unfold factorPosC
  by_cases hm : m = 1
  · subst hm; rw [ite_eq_left rfl]; simp [Comp.out, Comp.pure, facList_one]
  · rw [ite_eq_right hm]; exact hfac _ (by omega) (by omega) ω

end DescCtx

/-! ### List loops -/

/-- Some pair `x_{t₁}, x_{t₂}` (`t₁ < t₂`) of the list passes the test. -/
def pairAny {γ : Type} (b : γ → γ → Bool) : List γ → Bool
  | [] => false
  | x :: xs => xs.any (b x) || pairAny b xs

theorem pairAny_eq_true {γ : Type} (b : γ → γ → Bool) (l : List γ) :
    pairAny b l = true ↔ ¬ l.Pairwise (fun x y => b x y = false) := by
  induction l with
  | nil => simp [pairAny]
  | cons x xs ih =>
    simp only [pairAny, Bool.or_eq_true, List.any_eq_true, ih, List.pairwise_cons]
    constructor
    · rintro (⟨y, hy, hb⟩ | h) ⟨h1, h2⟩
      · have := h1 y hy; rw [hb] at this; exact Bool.noConfusion this
      · exact h h2
    · intro h
      by_cases h2 : xs.Pairwise (fun x y => b x y = false)
      · left
        by_contra hc
        push Not at hc
        exact h ⟨fun y hy => by simpa using hc y hy, h2⟩
      · right; exact h2

/-- `pairAny` in index form: some `t₁ < t₂` passes. -/
theorem pairAny_eq_true_iff {γ : Type} (b : γ → γ → Bool) (l : List γ) :
    pairAny b l = true ↔ ∃ t₁ t₂ : Fin l.length, t₁ < t₂ ∧ b l[t₁] l[t₂] = true := by
  rw [pairAny_eq_true, List.pairwise_iff_getElem]
  constructor
  · intro h
    push Not at h
    obtain ⟨i, j, hi, hj, hij, hb⟩ := h
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, by simpa using hb⟩
  · rintro ⟨t₁, t₂, hlt, hb⟩ h
    have := h t₁ t₂ t₁.2 t₂.2 hlt
    simp only [Fin.getElem_fin] at hb
    rw [hb] at this; exact Bool.noConfusion this

namespace Comp

/-- The passes of `allC` from the state `s`. -/
theorem out_iterate_allPass {γ : Type} {test : γ → Comp Bool} (b : γ → Bool) :
    ∀ l : List γ, (∀ x ∈ l, ∀ ω, (test x).out ω = some (b x)) →
      ∀ (s : Bool) (ω : ℕ → Bool), (iterate (allPass test) l s).out ω = some (s && l.all b)
  | [], _, s, ω => by simp [iterate_nil, Comp.out, Comp.pure]
  | x :: xs, h, s, ω => by
    rw [out_iterate_cons]
    have ih := out_iterate_allPass b xs (fun y hy => h y (by simp [hy]))
    cases s
    · simp only [allPass, Bool.false_eq_true, ite_false]
      rw [show (Comp.pure false : Comp Bool).out (evens ω) = some false from rfl,
        Option.bind_some, ih]
      simp
    · simp only [allPass, ite_true]
      rw [h x (by simp), Option.bind_some, ih]
      simp

theorem out_allC {γ : Type} {test : γ → Comp Bool} (b : γ → Bool) (l : List γ)
    (h : ∀ x ∈ l, ∀ ω, (test x).out ω = some (b x)) (ω : ℕ → Bool) :
    (allC test l).out ω = some (l.all b) := by
  rw [allC, out_iterate_allPass b l h true ω, Bool.true_and]

/-- The passes of `anyC` from the state `s`. -/
theorem out_iterate_anyPass {γ : Type} {test : γ → Comp Bool} (b : γ → Bool) :
    ∀ l : List γ, (∀ x ∈ l, ∀ ω, (test x).out ω = some (b x)) →
      ∀ (s : Bool) (ω : ℕ → Bool), (iterate (anyPass test) l s).out ω = some (s || l.any b)
  | [], _, s, ω => by simp [iterate_nil, Comp.out, Comp.pure]
  | x :: xs, h, s, ω => by
    rw [out_iterate_cons]
    have ih := out_iterate_anyPass b xs (fun y hy => h y (by simp [hy]))
    cases s
    · simp only [anyPass, Bool.false_eq_true, ite_false]
      rw [h x (by simp), Option.bind_some, ih]
      simp
    · simp only [anyPass, ite_true]
      rw [show (Comp.pure true : Comp Bool).out (evens ω) = some true from rfl,
        Option.bind_some, ih]
      simp

theorem out_anyC {γ : Type} {test : γ → Comp Bool} (b : γ → Bool) (l : List γ)
    (h : ∀ x ∈ l, ∀ ω, (test x).out ω = some (b x)) (ω : ℕ → Bool) :
    (anyC test l).out ω = some (l.any b) := by
  rw [anyC, out_iterate_anyPass b l h false ω, Bool.false_or]

/-- The passes of `anyPairC` over the positions of `l` from the state `s`. -/
theorem out_iterate_anyPairPass {γ : Type} {test : γ → γ → Comp Bool} (b : γ → γ → Bool) :
    ∀ l : List γ, (∀ x ∈ l, ∀ y ∈ l, ∀ ω, (test x y).out ω = some (b x y)) →
      ∀ (s : Bool) (ω : ℕ → Bool),
        (iterate (anyPairPass test) l.tails s).out ω = some (s || pairAny b l)
  | [], _, s, ω => by
    cases s <;> simp [List.tails, iterate_cons, iterate_nil, anyPairPass, pairAny, seqWith,
      Comp.out, Comp.pure]
  | x :: xs, h, s, ω => by
    rw [List.tails_cons, out_iterate_cons]
    have ih := out_iterate_anyPairPass b xs (fun y hy z hz => h y (by simp [hy]) z (by simp [hz]))
    cases s
    · simp only [anyPairPass, Bool.false_eq_true, ite_false]
      rw [out_anyC (b x) xs (fun y hy => h x (by simp) y (by simp [hy])), Option.bind_some, ih]
      simp [pairAny]
    · simp only [anyPairPass, ite_true]
      rw [show (Comp.pure true : Comp Bool).out (evens ω) = some true from rfl,
        Option.bind_some, ih]
      simp

theorem out_anyPairC {γ : Type} {test : γ → γ → Comp Bool} (b : γ → γ → Bool) (l : List γ)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ ω, (test x y).out ω = some (b x y)) (ω : ℕ → Bool) :
    (anyPairC test l).out ω = some (pairAny b l) := by
  rw [anyPairC, out_iterate_anyPairPass b l h false ω, Bool.false_or]

end Comp

/-! ### Arithmetic of the checks -/

/-- `gcd(n, Y) = ∏_{p ∣ n} p^{min(v_p(n), v_p(Y))}` (`Nat.factorization_gcd`). -/
theorem prod_pow_min_eq_gcd {n Y : ℕ} (hn : n ≠ 0) (hY : Y ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ min (n.factorization p) (Y.factorization p) = Nat.gcd n Y := by
  have hg : Nat.gcd n Y ≠ 0 := Nat.gcd_ne_zero_left hn
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hg]
  have hf : ∀ p, (Nat.gcd n Y).factorization p =
      min (n.factorization p) (Y.factorization p) := fun p => by
    rw [Nat.factorization_gcd hn hY]; rfl
  simp only [hf]
  symm
  refine Finset.prod_subset (fun p hp => ?_) (fun p _ hp => ?_)
  · exact Nat.primeFactors_mono (Nat.gcd_dvd_left n Y) hn hp
  · have : (Nat.gcd n Y).factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    rw [← hf, this, pow_zero]

/-- `∏_{p ∣ gcd(n, R)} p = ∏_{p ∣ n} (p if p ∣ R else 1)` (`n ≠ 0`; `R = 0` allowed). -/
theorem prod_primeFactors_gcd (n R : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ (Nat.gcd n R).primeFactors, p = ∏ p ∈ n.primeFactors, if p ∣ R then p else 1 := by
  classical
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hp, ⟨h1, h2⟩, -⟩; exact ⟨⟨hp, h1, hn⟩, h2⟩
  · rintro ⟨⟨hp, h1, -⟩, h2⟩; exact ⟨hp, ⟨h1, h2⟩, Nat.gcd_ne_zero_left hn⟩

/-- A prime divides `R_anc` iff it divides one of the cross terms
`b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}` (`t₁ < t₂`). -/
theorem prime_dvd_Ranc_iff (H : List HEntry) {p : ℕ} (hp : p.Prime) :
    p ∣ (DescCtx.ancData 0 0 H).Ranc ↔ ∃ t₁ t₂ : Fin H.length, t₁ < t₂ ∧
      (p : ℤ) ∣ ((H[t₁]).1.2 * (H[t₂]).1.1 - (H[t₁]).1.1 * (H[t₂]).1.2) := by
  classical
  unfold AncestorData.Ranc
  rw [Prime.dvd_finsetProd_iff hp.prime]
  simp only [Prime.dvd_finsetProd_iff hp.prime, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t₁, t₂, h⟩
    by_cases hlt : t₁ < t₂
    · rw [ite_eq_left hlt] at h
      exact ⟨t₁, t₂, hlt, Int.natCast_dvd.2 h⟩
    · rw [ite_eq_right hlt] at h
      exact absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega)
  · rintro ⟨t₁, t₂, hlt, h⟩
    refine ⟨t₁, t₂, ?_⟩
    split_ifs with h'
    · exact Int.natCast_dvd.1 h
    · exact absurd hlt h'

namespace Primitives

variable (prim : Primitives)

/-- A product loop whose terms are deterministic on the list's elements. -/
theorem out_prodC_mem {γ : Type} {term : γ → Comp ℤ} (g : γ → ℤ) :
    ∀ l : List γ, (∀ x ∈ l, ∀ ω, (term x).out ω = some (g x)) →
      ∀ (acc : ℤ) (ω : ℕ → Bool), (prim.prodC term l acc).out ω = some (acc * (l.map g).prod)
  | [], _, acc, ω => by simp [prodC, Comp.iterate_nil, Comp.out, Comp.pure]
  | x :: xs, h, acc, ω => by
    simp only [prodC, Comp.out_iterate_cons, prodPass, Comp.out_bind, h x (by simp),
      DetCost.out_run, Option.bind_some]
    rw [← prodC, out_prodC_mem g xs (fun y hy => h y (by simp [hy]))]
    simp [mul_assoc]

end Primitives

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

open Primitives

theorem out_crossC (e₁ e₂ : HEntry) (ω : ℕ → Bool) :
    (crossC prim e₁ e₂).out ω = some (e₁.1.2 * e₂.1.1 - e₁.1.1 * e₂.1.2) := by
  simp only [crossC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_subC]

/-- `p ∣ R_anc` as the history loop computes it (`anyPairC` over the cross terms). -/
theorem out_anyPair_dvd (H : List HEntry) {p : ℕ} (hp : p.Prime) (ω : ℕ → Bool) :
    (Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => prim.dvdC p D) H).out ω =
      some (decide (p ∣ (ancData 0 0 H).Ranc)) := by
  classical
  rw [Comp.out_anyPairC (fun e₁ e₂ => decide ((p : ℤ) ∣ (e₁.1.2 * e₂.1.1 - e₁.1.1 * e₂.1.2))) H
    (fun x _ y _ ω => by rw [Comp.out_bind, out_crossC, Option.bind_some, prim.out_dvdC])]
  congr 1
  rw [Bool.eq_iff_iff, pairAny_eq_true_iff, decide_eq_true_iff, prime_dvd_Ranc_iff H hp]
  simp only [decide_eq_true_eq, Fin.getElem_fin]

/-- The state of the loop of `eH0C` after `k` passes, for `p ≥ 2`: `(k, pᵏ, false)` while
`k ≤ e_{H₀}(p)`, then `(e_{H₀}(p), p^{e_{H₀}(p)}, true)`. -/
theorem foldl_eH0Pass {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (List.range k).foldl (fun s _ => if s.2.2 then s else
        if s.2.1 * (p : ℤ) ≤ (X.C.P.H0 : ℤ) then (s.1 + 1, s.2.1 * (p : ℤ), false)
        else (s.1, s.2.1, true)) ((0 : ℕ), (1 : ℤ), false) =
      if k ≤ X.C.P.eH0 p then (k, (p : ℤ) ^ k, false)
      else (X.C.P.eH0 p, (p : ℤ) ^ X.C.P.eH0 p, true) := by
  have hpe : X.C.P.eH0 p ≠ 0 → p ^ X.C.P.eH0 p ≤ X.C.P.H0 := fun h0 =>
    Nat.findGreatest_of_ne_zero (P := fun e => p ^ e ≤ X.C.P.H0) rfl h0
  have hgt : ¬ p ^ (X.C.P.eH0 p + 1) ≤ X.C.P.H0 := by
    by_cases hb : X.C.P.eH0 p + 1 ≤ X.C.P.H0
    · exact Nat.findGreatest_is_greatest (P := fun e => p ^ e ≤ X.C.P.H0)
        (Nat.lt_succ_self _) hb
    · intro h
      have := Nat.lt_pow_self (n := X.C.P.eH0 p + 1) (by omega : 1 < p)
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hk : k ≤ X.C.P.eH0 p
    · rw [ite_eq_left hk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← pow_succ]
      by_cases hk1 : k + 1 ≤ X.C.P.eH0 p
      · have : p ^ (k + 1) ≤ X.C.P.H0 :=
          (Nat.pow_le_pow_right (by omega) hk1).trans (hpe (by omega))
        rw [ite_eq_left (by exact_mod_cast this), ite_eq_left hk1]
      · have hke : k = X.C.P.eH0 p := by omega
        rw [hke, ite_eq_right (by exact_mod_cast hgt), ite_eq_right (by omega)]
    · rw [ite_eq_right hk]
      simp only [↓reduceIte]
      rw [ite_eq_right (by omega)]

/-- **`e_{H₀}(p)`**: `eH0C` returns `max{e : pᵉ ≤ H₀}` on every coin sequence. -/
theorem out_eH0C (p : ℕ) (ω : ℕ → Bool) : (X.eH0C prim p).out ω = some (X.C.P.eH0 p) := by
  unfold eH0C
  split
  · next hp =>
    simp only [Comp.out, Comp.pure, Option.map_some]
    congr 1
    unfold Params.eH0
    rcases Nat.eq_zero_or_pos X.C.P.H0 with h | h
    · rw [h]; simp
    · refine le_antisymm (Nat.le_findGreatest le_rfl ?_) (Nat.findGreatest_le _)
      have : p ^ X.C.P.H0 ≤ 1 := by interval_cases p <;> simp [zero_pow h.ne']
      omega
  · next hp =>
    push Not at hp
    rw [Comp.out_bind, Comp.out_iterate_foldl (X.eH0Pass prim p) (fun _ s => if s.2.2 then s else
        if s.2.1 * (p : ℤ) ≤ (X.C.P.H0 : ℤ) then (s.1 + 1, s.2.1 * (p : ℤ), false)
        else (s.1, s.2.1, true)) (fun _ s ω' => by
          unfold eH0Pass
          split
          · simp [Comp.out, Comp.pure]
          · next h =>
            simp only [Comp.out_bind, DetCost.out_run,
              Option.bind_some]
            split <;> rfl), Option.bind_some, X.foldl_eH0Pass hp]
    have hsz : X.C.P.eH0 p ≤ X.C.P.H0.size := by
      rcases Nat.eq_zero_or_pos (X.C.P.eH0 p) with h | h
      · omega
      · have hpe : p ^ X.C.P.eH0 p ≤ X.C.P.H0 :=
          Nat.findGreatest_of_ne_zero (P := fun e => p ^ e ≤ X.C.P.H0) rfl h.ne'
        have h2 : 2 ^ X.C.P.eH0 p ≤ X.C.P.H0 :=
          (Nat.pow_le_pow_left hp _).trans hpe
        have := Nat.lt_size_self X.C.P.H0
        have : 2 ^ X.C.P.eH0 p < 2 ^ X.C.P.H0.size := by omega
        exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
    split
    · next h =>
      rw [le_antisymm h hsz]
      simp [Comp.out, Comp.pure]
    · simp [Comp.out, Comp.pure]

/-- The value of the three checks "from its prime factorization" on `Δ′ = n` (Definition 4.5(2),
PDF p. 39): the conditions (ii), (iii′) of `A_alg` (Lemma 3.6(4)) for `Δ′ = n`,
`y* = |y*_{t,1} y*_{t,2}|`. -/
theorem out_facChecksC (H : List HEntry) (e : HEntry) {n : ℕ} (hn : n ≠ 0)
    (hY : e.2.1 * e.2.2 ≠ 0) (ω : ℕ → Bool) :
    (X.facChecksC prim H e (facList n)).out ω = some (decide (
      Nat.gcd n (e.2.1 * e.2.2).natAbs ≤ X.C.P.Egcd ∧
      (∏ p ∈ (Nat.gcd n (ancData 0 0 H).Ranc).primeFactors, p) ≤ X.C.P.Egcd ∧
      (∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ X.C.P.H0 ∧ 2 ≤ n.factorization p),
        p ^ min (n.factorization p) (X.C.P.eH0 p)) ≤ X.C.P.K0)) := by
  classical
  have hY' : (e.2.1 * e.2.2).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hY
  have hpr : ∀ pe ∈ facList n, pe.1.Prime := fun pe hpe =>
    Nat.prime_of_mem_primeFactors (mem_facList.1 hpe).1
  -- the gcd product
  have hG : ∀ ω', (prim.prodC (fun pe : ℕ × ℕ => prim.vcapC pe.1 pe.2 (e.2.1 * e.2.2) 0 >>=ᶜ
      fun m => prim.powC pe.1 m) (facList n) 1).out ω' =
      some ((Nat.gcd n (e.2.1 * e.2.2).natAbs : ℕ) : ℤ) := by
    intro ω'
    rw [prim.out_prodC_mem (fun pe : ℕ × ℕ =>
        (pe.1 : ℤ) ^ min pe.2 ((e.2.1 * e.2.2).natAbs.factorization pe.1)) _ (fun pe hpe ω'' => by
      rw [Comp.out_bind, prim.out_vcapC (hpr pe hpe) _ _ _ hY, Option.bind_some, prim.out_powC,
        zero_add]), one_mul, prod_facList, ← prod_pow_min_eq_gcd hn hY']
    push_cast; rfl
  -- the `R_anc` product
  have hR : ∀ ω', (prim.prodC (fun pe : ℕ × ℕ =>
      Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => prim.dvdC pe.1 D) H
        >>=ᶜ fun t => if t then Comp.pure (pe.1 : ℤ) else Comp.pure 1) (facList n) 1).out ω' =
      some (((∏ p ∈ (Nat.gcd n (ancData 0 0 H).Ranc).primeFactors, p : ℕ)) : ℤ) := by
    intro ω'
    rw [prim.out_prodC_mem (fun pe : ℕ × ℕ =>
        if pe.1 ∣ (ancData 0 0 H).Ranc then (pe.1 : ℤ) else 1) _ (fun pe hpe ω'' => by
      rw [Comp.out_bind, out_anyPair_dvd prim H (hpr pe hpe), Option.bind_some]
      by_cases hd : pe.1 ∣ (ancData 0 0 H).Ranc
      · simp [hd, Comp.out, Comp.pure]
      · simp [hd, Comp.out, Comp.pure]), one_mul, prod_facList, prod_primeFactors_gcd _ _ hn]
    push_cast
    rfl
  -- the `K₀` product
  have hK : ∀ ω', (prim.prodC (fun pe : ℕ × ℕ => (prim.mul pe.1 pe.1).run >>=ᶜ fun p2 =>
      if p2 ≤ (X.C.P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ) then
          X.eH0C prim pe.1 >>=ᶜ fun eh =>
            prim.powC pe.1 (if (pe.2 : ℤ) ≤ (eh : ℤ) then pe.2 else eh)
      else Comp.pure 1) (facList n) 1).out ω' =
      some (((∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ X.C.P.H0 ∧ 2 ≤ n.factorization p),
        p ^ min (n.factorization p) (X.C.P.eH0 p) : ℕ)) : ℤ) := by
    intro ω'
    rw [prim.out_prodC_mem (fun pe : ℕ × ℕ =>
        if pe.1 ^ 2 ≤ X.C.P.H0 ∧ 2 ≤ pe.2 then ((pe.1 ^ min pe.2 (X.C.P.eH0 pe.1) : ℕ) : ℤ)
        else 1) _ (fun pe hpe ω'' => by
      simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]
      by_cases hc : pe.1 ^ 2 ≤ X.C.P.H0 ∧ 2 ≤ pe.2
      · have hc' : (pe.1 : ℤ) * pe.1 ≤ (X.C.P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ) := by
          constructor
          · have := hc.1; rw [sq] at this; exact_mod_cast this
          · exact_mod_cast hc.2
        rw [ite_eq_left hc', ite_eq_left hc, Comp.out_bind, X.out_eH0C prim, Option.bind_some,
          prim.out_powC]
        congr 1
        push_cast
        congr 1
        split_ifs with h3
        · exact (min_eq_left (by exact_mod_cast h3)).symm
        · exact (min_eq_right (by push Not at h3; exact_mod_cast h3.le)).symm
      · have hc' : ¬ ((pe.1 : ℤ) * pe.1 ≤ (X.C.P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ)) := by
          rintro ⟨h1, h2⟩
          apply hc
          constructor
          · rw [sq]; exact_mod_cast h1
          · exact_mod_cast h2
        rw [ite_eq_right hc', ite_eq_right hc]; rfl), one_mul, prod_facList, Finset.prod_filter]
    push_cast
    rfl
  simp only [facChecksC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [hG, Option.bind_some]
  by_cases h1 : Nat.gcd n (e.2.1 * e.2.2).natAbs ≤ X.C.P.Egcd
  · rw [ite_eq_left (by exact_mod_cast h1), Comp.out_bind, hR, Option.bind_some]
    by_cases h2 : (∏ p ∈ (Nat.gcd n (ancData 0 0 H).Ranc).primeFactors, p) ≤ X.C.P.Egcd
    · rw [ite_eq_left (by exact_mod_cast h2), Comp.out_bind, hK, Option.bind_some]
      simp only [Comp.out, Comp.pure, Option.map_some, h1, h2, true_and, Nat.cast_le]
    · rw [ite_eq_right (by exact_mod_cast h2)]
      simp [Comp.out, Comp.pure, h2]
  · rw [ite_eq_right (by exact_mod_cast h1)]
    simp [Comp.out, Comp.pure, h1]

/-- The per-ancestor checks of the second bullet of Definition 4.5(2) (PDF pp. 38–39) for the
ancestor `e = (a*_t, y*_{t,1}, y*_{t,2})`, as the conditions they test: `1 ≤ Δ_t ≤ s`,
`M_wed Δ_t ≥ a*_t E` (Lemma 3.6(4)(i)), and the three checks on `Δ′_t = Δ_t/q^{v_q(Δ_t)}` from its
prime factorization (Lemma 3.6(4)(ii), (iii′)). -/
def ancOK (q : ℕ) (s E : ℤ) (H : List HEntry) (w : ℤ × ℤ) (e : HEntry) : Prop :=
  1 ≤ (e.1.2 * w.1 - e.1.1 * w.2).natAbs ∧ ((e.1.2 * w.1 - e.1.1 * w.2).natAbs : ℤ) ≤ s ∧
    e.1.1 * E ≤ (X.C.P.Mwed : ℤ) * ((e.1.2 * w.1 - e.1.1 * w.2).natAbs : ℤ) ∧
    Nat.gcd ((e.1.2 * w.1 - e.1.1 * w.2).natAbs /
        q ^ (e.1.2 * w.1 - e.1.1 * w.2).natAbs.factorization q) (e.2.1 * e.2.2).natAbs ≤
      X.C.P.Egcd ∧
    (∏ p ∈ (Nat.gcd ((e.1.2 * w.1 - e.1.1 * w.2).natAbs /
        q ^ (e.1.2 * w.1 - e.1.1 * w.2).natAbs.factorization q) (ancData 0 0 H).Ranc).primeFactors,
        p) ≤ X.C.P.Egcd ∧
    (∏ p ∈ ((e.1.2 * w.1 - e.1.1 * w.2).natAbs /
        q ^ (e.1.2 * w.1 - e.1.1 * w.2).natAbs.factorization q).primeFactors.filter (fun p =>
        p ^ 2 ≤ X.C.P.H0 ∧ 2 ≤ ((e.1.2 * w.1 - e.1.1 * w.2).natAbs /
          q ^ (e.1.2 * w.1 - e.1.1 * w.2).natAbs.factorization q).factorization p),
      p ^ min (((e.1.2 * w.1 - e.1.1 * w.2).natAbs /
          q ^ (e.1.2 * w.1 - e.1.1 * w.2).natAbs.factorization q).factorization p)
        (X.C.P.eH0 p)) ≤ X.C.P.K0

/-- `Δ / q^{v_q(Δ)} ≥ 1` for `Δ ≥ 1`. -/
theorem one_le_div_ordProj {x q : ℕ} (hx : 1 ≤ x) : 1 ≤ x / q ^ x.factorization q :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x q)) (by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp [Nat.factorization_zero_right]
    · positivity)

open Classical in
/-- The value of the per-ancestor checks (`ancCheckC`). -/
theorem out_ancCheckC {fac : ℕ → Comp (List (ℕ × ℕ))}
    (hfac : FacSpec fac X.C.N) {q : ℕ}
    (hq : q.Prime) {s : ℤ} (hsN : s < X.C.N) (E : ℤ) (H : List HEntry) (w : ℤ × ℤ) (e : HEntry)
    (hY : e.2.1 * e.2.2 ≠ 0) (ω : ℕ → Bool) :
    (X.ancCheckC prim fac s q E H w e).out ω = some (decide (X.ancOK q s E H w e)) := by
  classical
  set D := e.1.2 * w.1 - e.1.1 * w.2 with hD
  have habs : |D| = ((D.natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs D
  unfold ancCheckC
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_subC, Comp.out_absC,
    out_rangeC]
  rw [← hD, habs]
  by_cases hr : 1 ≤ ((D.natAbs : ℕ) : ℤ) ∧ ((D.natAbs : ℕ) : ℤ) ≤ s
  · rw [decide_eq_true hr, ite_eq_left rfl]
    simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]
    by_cases hm : e.1.1 * E ≤ (X.C.P.Mwed : ℤ) * ((D.natAbs : ℕ) : ℤ)
    · rw [ite_eq_left hm, Int.toNat_natCast]
      have hx : 1 ≤ D.natAbs := by exact_mod_cast hr.1
      have hv : D.natAbs.factorization q ≤ D.natAbs :=
        (Nat.factorization_lt _ (by omega)).le
      have hd1 := one_le_div_ordProj (q := q) hx
      have hdle : D.natAbs / q ^ D.natAbs.factorization q ≤ D.natAbs := Nat.div_le_self _ _
      rw [Comp.out_bind, prim.out_stripC hq _ _ hx hv, Option.bind_some, Comp.out_bind,
        out_factorPosC hfac (by exact_mod_cast hd1) (by
          have : ((D.natAbs / q ^ D.natAbs.factorization q : ℕ) : ℤ) ≤ (D.natAbs : ℤ) := by
            exact_mod_cast hdle
          linarith [hr.2]), Option.bind_some, Int.toNat_natCast,
        X.out_facChecksC prim H e (by omega) hY]
      congr 1
      refine decide_eq_decide.2 ?_
      unfold ancOK
      rw [← hD]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨hx, hr.2, hm, h1, h2, h3⟩
      · rintro ⟨-, -, -, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rw [ite_eq_right hm]
      simp only [Comp.out, Comp.pure, Option.map_some]
      congr 1
      symm
      rw [decide_eq_false_iff_not]
      unfold ancOK
      rw [← hD]
      exact fun h => hm h.2.2.1
  · rw [decide_eq_false hr]
    simp only [Bool.false_eq_true, ite_false, Comp.out, Comp.pure, Option.map_some]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    unfold ancOK
    rw [← hD]
    exact fun h => hr ⟨by exact_mod_cast h.1, h.2.1⟩

open Classical in
/-- The history loop of the second bullet: every ancestor passes its checks. -/
theorem out_allC_ancCheckC {fac : ℕ → Comp (List (ℕ × ℕ))}
    (hfac : FacSpec fac X.C.N) {q : ℕ}
    (hq : q.Prime) {s : ℤ} (hsN : s < X.C.N) (E : ℤ) (H : List HEntry) (w : ℤ × ℤ)
    (hY : ∀ e ∈ H, e.2.1 * e.2.2 ≠ 0) (ω : ℕ → Bool) :
    (Comp.allC (X.ancCheckC prim fac s q E H w) H).out ω =
      some (decide (∀ e ∈ H, X.ancOK q s E H w e)) := by
  classical
  rw [Comp.out_allC (fun e => decide (X.ancOK q s E H w e)) H
    (fun e he ω' => X.out_ancCheckC prim hfac hq hsN E H w e (hY e he) ω')]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [decide_eq_true_eq]

end DescCtx

end IntegerFactorization
