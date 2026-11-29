import IntegerFactorization.Sec6.PhaseValuesC

/-!
# Step 3(b)'s verification over `Comp`: its value under `FacSpec` (Definition 6.1, PDF p. 45)

Definition 6.1, Step 3(b) (PDF p. 45): "Call `Factor(x₁)`, `Factor(y₁)` … and verify
`x₁ = ∏_{q₀ ∈ A_m} q₀`, `y₁ = ∏_{q₀ ∈ B_m} q₀` with `A_m, B_m` disjoint `r₀`-subsets of
`Q_good` …". The Comp trial checks this on the factorizations `Factor` returns (`relCheckC`,
Sec6/PhaseTrialC.lean). Here:
* `out_relCheckC`: the value of `relCheckC` (`RelCheckV`: the two products, the two
  divisibility scans, `RelShape`);
* `relCheckV_facList_iff`: when `Factor` returned the prime factorizations of `x₁, y₁ ≥ 1`
  (`facList`, which `FacSpec` gives), the check holds exactly when the conditions of the exact-draw
  trial (`Phase.trialLaw`, on the factor *sets*) hold: `x₁, y₁` squarefree, `|A| = |B| = r₀`,
  `A, B ⊆ rootPrimes`, `A ∩ B = ∅`, no `q₀ ∈ A ∪ B` divides `c_{1,d} c_{2,d}` (`RelOK`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) {P : Params} (σ : Setup P)

/-- The value of Step 3(b)'s verification on `v = (x₁, y₁)` and the lists `fa`, `fb`. -/
def RelCheckV (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) : Prop :=
  (fa.map fun e => (e.1 : ℤ)).prod = v.1 ∧ (fb.map fun e => (e.1 : ℤ)).prod = v.2 ∧
    ((fa.map Prod.fst ++ fb.map Prod.fst).any fun q =>
      decide ((q : ℤ) ∣ 3 * (P.N : ℤ) * (σ.C.g₀ : ℤ) * (σ.C.g₁ : ℤ))) = false ∧
    ((fa.map Prod.fst ++ fb.map Prod.fst).any fun q =>
      decide ((q : ℤ) ∣ cdS σ .one * cdS σ .two)) = false ∧
    RelShape P fa fb

open Classical in
/-- **The value of `relCheckC`** is `RelCheckV`. -/
theorem out_relCheckC (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) (ω : ℕ → Bool) :
    (relCheckC prim σ v fa fb).out ω = some (decide (RelCheckV σ v fa fb)) := by
  have h1 := prim.out_prodC (term := fun e : ℕ × ℕ => Comp.pure (e.1 : ℤ))
    (g := fun e : ℕ × ℕ => (e.1 : ℤ)) (fun _ _ => rfl)
  have h2 := fun l ω => Comp.out_anyC (test := fun q : ℕ =>
    prim.dvdC (q : ℤ) (3 * (P.N : ℤ) * (σ.C.g₀ : ℤ) * (σ.C.g₁ : ℤ)))
    (fun q : ℕ => decide ((q : ℤ) ∣ 3 * (P.N : ℤ) * (σ.C.g₀ : ℤ) * (σ.C.g₁ : ℤ))) l
    (fun q _ ω => prim.out_dvdC _ _ ω) ω
  have h3 := fun l ω => Comp.out_anyC (test := fun q : ℕ => prim.dvdC (q : ℤ)
    (cdS σ .one * cdS σ .two)) (fun q : ℕ => decide ((q : ℤ) ∣ cdS σ .one * cdS σ .two)) l
    (fun q _ ω => prim.out_dvdC _ _ ω) ω
  unfold relCheckC
  simp only [Comp.out_bind, h1, h2, h3, DetCost.out_run, Option.bind_some, one_mul]
  exact congrArg some (decide_eq_decide.2 Iff.rfl)

/-- Step 3(b)'s acceptance conditions as the exact-draw trial states them (`Phase.trialLaw`), on
the factor sets `A = primeFactors x₁`, `B = primeFactors y₁`. -/
def RelOK (x y : ℕ) : Prop :=
  Squarefree x ∧ Squarefree y ∧ x.primeFactors.card = P.r0 ∧ y.primeFactors.card = P.r0 ∧
    x.primeFactors ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ ∧ y.primeFactors ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ ∧
    Disjoint x.primeFactors y.primeFactors ∧
    ∀ q ∈ x.primeFactors ∪ y.primeFactors, ¬ (q : ℤ) ∣ σ.C.cd σ.c₁ * σ.C.cd σ.c₂

theorem map_fst_facList (m : ℕ) : (facList m).map Prod.fst = m.primeFactors.sort (· ≤ ·) := by
  simp [facList, List.map_map, Function.comp_def]

theorem prod_facList (m : ℕ) :
    ((facList m).map fun e => (e.1 : ℤ)).prod = ((∏ p ∈ m.primeFactors, p : ℕ) : ℤ) := by
  unfold facList
  rw [List.map_map]
  show ((m.primeFactors.sort (· ≤ ·)).map fun p => ((p : ℕ) : ℤ)).prod = _
  rw [Nat.cast_prod, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem length_facList (m : ℕ) : (facList m).length = m.primeFactors.card := by
  simp [facList]

theorem exps_facList {m : ℕ} (hm : m ≠ 0) :
    (∀ e ∈ facList m, e.2 = 1) ↔ Squarefree m := by
  rw [Nat.squarefree_iff_factorization_le_one hm]
  constructor
  · intro h p
    by_cases hp : p ∈ m.primeFactors
    · have := h (p, m.factorization p) (mem_facList.2 ⟨hp, rfl⟩)
      simp only at this
      omega
    · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]
      omega
  · intro h e he
    obtain ⟨hp, he2⟩ := mem_facList.1 he
    have h1 := h e.1
    have h2 : 0 < m.factorization e.1 :=
      (Nat.mem_primeFactors.1 hp).1.factorization_pos_of_dvd hm (Nat.mem_primeFactors.1 hp).2.1
    omega

/-- **Step 3(b)'s check on the prime factorizations** holds exactly when the exact-draw trial's
conditions hold (`x₁, y₁ ≥ 1`). -/
theorem relCheckV_facList_iff {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    RelCheckV σ ((x : ℤ), (y : ℤ)) (facList x) (facList y) ↔ RelOK σ x y := by
  unfold RelCheckV RelShape RelOK
  simp only [map_fst_facList, prod_facList, length_facList, List.any_eq_false,
    decide_eq_true_eq, List.mem_append, Finset.mem_sort, Nat.cast_inj]
  have hcd : cdS σ .one * cdS σ .two = σ.C.cd σ.c₁ * σ.C.cd σ.c₂ := rfl
  have hroot : ∀ q : ℕ, q.Prime → (q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁ ↔
      (P.Q0 / 2 < q ∧ q ≤ P.Q0) ∧ ¬ (q : ℤ) ∣ 3 * (P.N : ℤ) * (σ.C.g₀ : ℤ) * (σ.C.g₁ : ℤ)) := by
    intro q hq
    have : ((q : ℤ) ∣ 3 * (P.N : ℤ) * (σ.C.g₀ : ℤ) * (σ.C.g₁ : ℤ)) ↔
        q ∣ 3 * P.N * σ.C.g₀ * σ.C.g₁ := by
      rw [← Int.natCast_dvd_natCast]; push_cast; rfl
    simp only [Params.rootPrimes, Finset.mem_filter, Finset.mem_Ioc, this]
    tauto
  have hpr : ∀ {m q : ℕ}, q ∈ m.primeFactors → q.Prime := fun hq => (Nat.mem_primeFactors.1 hq).1
  rw [hcd]
  constructor
  · rintro ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨(exps_facList hx).1 fun e he => h5 e (Or.inl he),
      (exps_facList hy).1 fun e he => h5 e (Or.inr he), h6, h7,
      fun q hq => (hroot q (hpr hq)).2 ⟨h9 q (Or.inl hq), h3 q (Or.inl hq)⟩,
      fun q hq => (hroot q (hpr hq)).2 ⟨h9 q (Or.inr hq), h3 q (Or.inr hq)⟩, ?_,
      fun q hq => h4 q (Finset.mem_union.1 hq)⟩
    obtain ⟨-, -, hd⟩ := List.nodup_append.1 h8
    exact Finset.disjoint_left.2 fun q hqx hqy =>
      hd _ (Finset.mem_sort _ |>.2 hqx) _ (Finset.mem_sort _ |>.2 hqy) rfl
  · rintro ⟨hsx, hsy, h3, h4, h5, h6, h7, h8⟩
    refine ⟨Nat.prod_primeFactors_of_squarefree hsx, Nat.prod_primeFactors_of_squarefree hsy,
      fun q hq => ?_, fun q hq => h8 q (Finset.mem_union.2 hq), fun e he => ?_, h3, h4, ?_,
      fun q hq => ?_⟩
    · rcases hq with hq | hq
      · exact ((hroot q (hpr hq)).1 (h5 hq)).2
      · exact ((hroot q (hpr hq)).1 (h6 hq)).2
    · rcases he with he | he
      · exact (exps_facList hx).2 hsx e he
      · exact (exps_facList hy).2 hsy e he
    · refine List.nodup_append.2 ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
      intro a ha b hb hab
      subst hab
      exact Finset.disjoint_left.1 h7 ((Finset.mem_sort _).1 ha) ((Finset.mem_sort _).1 hb)
    · rcases hq with hq | hq
      · exact ((hroot q (hpr hq)).1 (h5 hq)).1
      · exact ((hroot q (hpr hq)).1 (h6 hq)).1

end PhaseC

end IntegerFactorization
