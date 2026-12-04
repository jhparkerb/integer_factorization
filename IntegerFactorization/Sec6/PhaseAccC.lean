module

public import IntegerFactorization.Sec6.TreeInvC
public import IntegerFactorization.Sec6.PhaseTrialValC

@[expose] public section

/-!
# The accepted relations of a Comp trial satisfy the relation invariants, almost surely

Definition 6.1, Step 3(c) (PDF pp. 45–46): "For each `q₀ ∈ A_m ∪ B_m`, run `DescentTree(q₀)` …
If all `2r₀` trees succeed, accept `m`". The proof of Theorem 1.1, Step 3 (PDF p. 48) uses of an
accepted relation: its roots are `A_m ⊔ B_m ⊆ P₀(g₀, g₁)` with `w_m ∏_{B_m} q₀ = ∏_{A_m} q₀`
(`x₁ ≡ w_m y₁`), each tree satisfies the descent relation and the parity balance ("leaving even
total valuation"). These are `RelInv` (Sec6/Step3.lean) and `RelTreesPost` (Sec6/TreeBal.lean).
Here, for the Comp trial `trialC`:

* `aeOut_iterate_seqPass_map`, `aeOut_treesC`: almost surely (the descents' invariants hold a.s.,
  Sec6/TreeInvC.lean), the `2r₀` descents return trees listed over their roots in order, each with
  `TreeInv` and `TreePost`;
* `accInv_of_parts`: a record with a unit `w_m` whose trees have these properties satisfies
  `AccRecordInv`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace Comp

/-- **A loop over a list whose bodies return one keyed entry each** (`seqC`): from an accumulated
list keyed by `pre` with `R` on its entries, the loop's `ok` output is keyed by `pre ++ l` and has
`R` on its entries, almost surely. -/
theorem aeOut_iterate_seqPass_map {β γ : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (hb : ∀ x, (body x).Ok) (key : β → γ) (R : β → Prop) :
    ∀ (l : List γ) (acc : List β) (pre : List γ),
    (∀ x ∈ l, (body x).AEOut fun o => ∀ r, o = .ok r → r.map key = [x] ∧ ∀ y ∈ r, R y) →
    acc.map key = pre → (∀ y ∈ acc, R y) →
    (iterate (seqPass body) l (.ok acc)).AEOut fun o => ∀ r, o = .ok r →
      r.map key = pre ++ l ∧ ∀ y ∈ r, R y
  | [], acc, pre, _, hk, hR => aeOut_pure fun r hr => by
      cases hr
      exact ⟨by simpa using hk, hR⟩
  | x :: xs, acc, pre, hl, hk, hR => by
    have e : ∀ Q : DOut (List β) → Prop, (iterate (seqPass body) (x :: xs) (.ok acc)).outProb Q =
        (seqPass body x (.ok acc) >>=ᶜ iterate (seqPass body) xs).outProb Q := by
      intro Q
      unfold outProb
      simp only [out_iterate_eq_bind]
    unfold AEOut
    rw [e]
    refine aeOut_bind (R := fun st => ∀ r, st = .ok r → r.map key = pre ++ [x] ∧ ∀ y ∈ r, R y)
      (ok_seqPass hb x _).1 ?_ ?_
    · show (bindDC (body x) fun r => Comp.pure (DOut.ok (acc ++ r))).AEOut _
      refine aeOut_bindDC (hb x).1 (by intro r hr; cases hr) (by intro g r hr; cases hr)
        (hl x List.mem_cons_self) fun r hr => aeOut_pure fun r' hr' => ?_
      cases hr'
      refine ⟨by rw [List.map_append, hk, hr.1], fun y hy => ?_⟩
      rcases List.mem_append.1 hy with h | h
      · exact hR y h
      · exact hr.2 y h
    · intro st hst
      rcases st with _ | g' | r
      · exact aeOut_of_allOut fun ω v hv => by
          rw [out_iterate_seqPass_done body (by simp) xs ω] at hv
          cases hv; intro r hr; cases hr
      · exact aeOut_of_allOut fun ω v hv => by
          rw [out_iterate_seqPass_done body (by simp) xs ω] at hv
          cases hv; intro r hr; cases hr
      · obtain ⟨hk', hR'⟩ := hst r rfl
        refine (aeOut_iterate_seqPass_map hb key R xs r (pre ++ [x])
          (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) hk' hR').mono fun v hv r' hr' => ?_
        obtain ⟨h1, h2⟩ := hv r' hr'
        exact ⟨by rw [h1, List.append_assoc]; rfl, h2⟩

end Comp

namespace PhaseC

variable (prim : Primitives) {P : Params} (σ : Setup P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- The tuned-parameter facts (Lemma 2.8) under which the descent invariants hold
(`DescCtx.aeOut_descentTreeC`). -/
def TunedFacts (X : DescCtx) : Prop :=
  (∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96) ∧
  (∀ q : ℕ, X.C.P.Q0 < 2 * q → q ≤ X.C.P.Q0 → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) 2 0.46) ∧
  (∀ q ∈ X.C.P.rootPrimes X.C.g₀ X.C.g₁, ∀ w ∈ X.C.P.Bq q,
      2 ^ 100 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q) X.C.P.J).2 ∧
      10 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q) X.C.P.J).1 ∧
      (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q) X.C.P.J).2 ≤ X.C.P.B)

/-- **The `2r₀` descents of Step 3(c)** on roots `qs ⊆ P₀(g₀, g₁)`: almost surely, an `ok`
output lists one tree per root in order, each with `TreeInv` and `TreePost`. -/
theorem aeOut_treesC [StatedStepCosts prim.C] (hP : σ.X.C.P.Spec) (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac σ.X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X) (qs : List ℕ)
    (hqs : ∀ q ∈ qs, q ∈ σ.X.C.P.rootPrimes σ.X.C.g₀ σ.X.C.g₁) :
    (treesC prim σ fac qs).AEOut fun o => ∀ ts, o = .ok ts → ts.map Prod.fst = qs ∧
      ∀ x ∈ ts, σ.X.TreeInv x.1 (treeRel x.2) ∧ σ.X.TreePost (treeRel x.2) := by
  obtain ⟨hT, hTr, hT0⟩ := hTF
  unfold treesC Comp.seqC
  refine (Comp.aeOut_iterate_seqPass_map (fun q => Comp.ok_bindDC
      (σ.X.ok_descentTreeC prim hfacOk q) fun _ => Comp.ok_pure _) Prod.fst
    (fun x => σ.X.TreeInv x.1 (treeRel x.2) ∧ σ.X.TreePost (treeRel x.2)) qs [] []
    (fun q hq => ?_) rfl (by simp)).mono fun v hv ts hts => ?_
  · refine Comp.aeOut_bindDC (σ.X.ok_descentTreeC prim hfacOk q).1 (by intro r hr; cases hr)
      (by intro g r hr; cases hr) (σ.X.aeOut_descentTreeC prim hP hL hfac hfacOk hT hTr q
        (hqs q hq) (hT0 q (hqs q hq))) fun t ht => Comp.aeOut_pure fun r hr => ?_
    cases hr
    refine ⟨rfl, fun y hy => ?_⟩
    rcases List.mem_singleton.1 hy with rfl
    exact ht
  · obtain ⟨h1, h2⟩ := hv ts hts
    exact ⟨by simpa using h1, h2⟩

/-- The invariant of an accepted trial record `a` (PDF p. 48): `w_m` a unit, `RelInv`,
`RelTreesPost`. -/
def AccRecordInv (a : Acc) : Prop :=
  IsUnit ((a.1 : ℕ) : ZMod P.N) ∧ RelInv σ ((a.1 : ℕ) : ZMod P.N) (accRel a) ∧ RelTreesPost σ
      (accRel a)

theorem sort_toFinset_sort (s : Finset ℕ) : (s.sort (· ≤ ·)).toFinset.sort (· ≤ ·) =
    s.sort (· ≤ ·) := by
  rw [Finset.sort_toFinset]

/-- **The deterministic part of an accepted record's invariant**: if the trial's prefix accepted
the roots `(la, lb)` (`preV`) on `w < N` with `w` a unit mod `N`, and the descents returned trees
listed over `la ++ lb` with `TreeInv`, `TreePost`, the record satisfies `AccRecordInv`. -/
theorem accInv_of_parts [NeZero P.N] {s : ℤ} {w : ℕ} (hwu : IsUnit ((w : ℕ) : ZMod P.N))
    (hwN : w < P.N) {la lb : List ℕ}
    (hpre : preV σ s w = .ok (la, lb)) {ts : List (ℕ × TreeOut)}
    (hts : ts.map Prod.fst = la ++ lb)
    (hinv : ∀ x ∈ ts, σ.X.TreeInv x.1 (treeRel x.2) ∧ σ.X.TreePost (treeRel x.2))
    (pv : List (ZMod 2)) :
    AccRecordInv σ (w, ((la, lb), ts), pv) := by
  classical
  have hN0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne P.N)
  unfold preV at hpre
  dsimp only at hpre
  set v := lgOut (P.N : ℤ) (w : ℤ) with hv
  split_ifs at hpre with k1 k2 k3 hok
  obtain ⟨hx2, -, hy2, -, -, -⟩ := k3
  simp only [DOut.ok.injEq, Prod.mk.injEq] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  obtain ⟨hsq1, hsq2, -, -, hAsub, hBsub, hdis, -⟩ := hok
  have hroot : ∀ q, q ∈ v.1.toNat.primeFactors ∪ v.2.toNat.primeFactors →
      q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁ := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · exact hAsub h
    · exact hBsub h
  refine ⟨hwu, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show Disjoint (v.1.toNat.primeFactors.sort (· ≤ ·)).toFinset
      (v.2.toNat.primeFactors.sort (· ≤ ·)).toFinset
    rw [Finset.sort_toFinset, Finset.sort_toFinset]
    exact hdis
  · intro q hq
    have hq' : q ∈ v.1.toNat.primeFactors ∪ v.2.toNat.primeFactors := by
      simpa [relOf, accRel, Finset.sort_toFinset] using hq
    exact (isUnit_of_mem_rootPrimes (hroot q hq')).1
  · show (ts.map fun x => (x.1, treeRel x.2)).map Prod.fst =
      (v.1.toNat.primeFactors.sort (· ≤ ·)).toFinset.sort (· ≤ ·) ++
        (v.2.toNat.primeFactors.sort (· ≤ ·)).toFinset.sort (· ≤ ·)
    rw [sort_toFinset_sort, sort_toFinset_sort, List.map_map]
    exact hts
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hinv y hy).1
  · -- `x₁ ≡ w_m y₁ (mod N)` (Proposition 2.3(1)) and `x₁ = ∏_A q₀`, `y₁ = ∏_B q₀`
    show ((w : ℕ) : ZMod P.N) * ∏ q ∈ (v.2.toNat.primeFactors.sort (· ≤ ·)).toFinset,
        ((q : ℕ) : ZMod P.N) = ∏ q ∈ (v.1.toNat.primeFactors.sort (· ≤ ·)).toFinset,
          ((q : ℕ) : ZMod P.N)
    rw [Finset.sort_toFinset, Finset.sort_toFinset]
    have hval : (((w : ℕ) : ZMod P.N).val : ℤ) = (w : ℤ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hwN]
    have hin := lgOut_inLz (P.N : ℤ) (w : ℤ) (by exact_mod_cast hN0)
    rw [← hval] at hin
    have hrel := w_rel ((w : ℕ) : ZMod P.N) v (by rw [hv, ← hval]; exact hin) (by omega)
      (by omega)
    rw [← Nat.cast_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq1,
      Nat.prod_primeFactors_of_squarefree hsq2]
    exact hrel
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hinv y hy).2

/-- The roots accepted by the prefix lie in `P₀(g₀, g₁)` (Step 3(b)'s verification). -/
theorem roots_of_preV {s : ℤ} {w : ℕ} {la lb : List ℕ} (h : preV σ s w = .ok (la, lb)) :
    ∀ q ∈ la ++ lb, q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁ := by
  classical
  unfold preV at h
  dsimp only at h
  split_ifs at h with k1 k2 k3 hok
  simp only [DOut.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, -, -, -, hAsub, hBsub, -, -⟩ := hok
  intro q hq
  rcases List.mem_append.1 hq with h | h
  · exact hAsub ((Finset.mem_sort _).1 h)
  · exact hBsub ((Finset.mem_sort _).1 h)

end PhaseC

namespace Comp

/-- The even coins are fair coins. -/
theorem map_evens : coinMeasure.map evens = coinMeasure := by
  have h : evens = Prod.fst ∘ coinSplit := rfl
  rw [h, ← Measure.map_map measurable_fst measurePreserving_coinSplit.measurable,
    measurePreserving_coinSplit.map_eq, Measure.map_fst_prod, measure_univ, one_smul]

theorem measurable_odds_iterate (k : ℕ) : Measurable (odds^[k]) :=
  measurable_odds.iterate k

/-- Iterated odd coins are fair coins. -/
theorem map_odds_iterate : ∀ k : ℕ, coinMeasure.map (odds^[k]) = coinMeasure
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ, ← Measure.map_map (measurable_odds_iterate k) measurable_odds,
      map_odds, map_odds_iterate k]

end Comp

end IntegerFactorization
