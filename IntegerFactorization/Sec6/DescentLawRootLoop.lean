import IntegerFactorization.Sec6.DescentLawT7

/-!
# The dyadic-prime test of root tier 3 (Sec. 6)

The loop of `pR3Rest` (Sec6/DescentLawRoot.lean) over the factorization word of `n_rat` clears `ok`
iff some prime in `(y₁/2, y₁]` divides `n_rat` to a power `> 1`; `okEquiv` identifies this with the
model's test `∀ p ∈ dyadicPrimes y₁, n_rat.factorization p ≤ 1`.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

theorem facWord_getD_odd (L : List ℕ) (e : ℕ → ℕ) (i : ℕ) (hi : i < L.length) :
    (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).getD (2 * i + 1) 0 = ((e L[i] : ℕ) : ℤ) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by ring
      rw [h2]
      simpa [List.flatMap_cons] using this

/-- The loop's clearing condition on the factorization word of `m`, read through `getD`. -/
def BadAt (y : ℕ) (m : ℕ) (j : ℕ) : Prop :=
  (y : ℤ) / 2 < (FP.facWord m).getD (2 * j) 0 ∧ (FP.facWord m).getD (2 * j) 0 ≤ y ∧
    1 < (FP.facWord m).getD (2 * j + 1) 0

theorem okEquiv (m y : ℕ) (hm : 1 ≤ m) :
    (∀ j, j < (FP.facWord m).length / 2 → ¬ BadAt y m j) ↔
      ∀ p ∈ dyadicPrimes y, m.factorization p ≤ 1 := by
  set L := m.primeFactors.sort (· ≤ ·) with hL
  have hlen : (FP.facWord m).length / 2 = L.length := by
    unfold FP.facWord
    rw [facWord_length_eq, hL]; omega
  have hev : ∀ j (hj : j < L.length), (FP.facWord m).getD (2 * j) 0 = ((L[j] : ℕ) : ℤ) :=
    fun j hj => facWord_getD_even L (fun p => m.factorization p) j hj
  have hod : ∀ j (hj : j < L.length),
      (FP.facWord m).getD (2 * j + 1) 0 = ((m.factorization L[j] : ℕ) : ℤ) :=
    fun j hj => facWord_getD_odd L (fun p => m.factorization p) j hj
  have hmem : ∀ p, p ∈ L ↔ p ∈ m.primeFactors := fun p => Finset.mem_sort _
  rw [hlen]
  constructor
  · intro h p hp
    by_contra hgt
    push Not at hgt
    have hpf : p ∈ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.1 ((hmem p).2 hpf)
    refine h j hj ⟨?_, ?_, ?_⟩
    · rw [hev j hj, hjp]
      have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
      omega
    · rw [hev j hj, hjp]
      have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
      exact_mod_cast this
    · rw [hod j hj, hjp]; exact_mod_cast hgt
  · intro h j hj ⟨h1, h2, h3⟩
    have hp : L[j] ∈ dyadicPrimes y := by
      refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩,
        (Nat.prime_of_mem_primeFactors ((hmem _).1 (List.getElem_mem hj)))⟩
      · rw [hev j hj] at h1; omega
      · rw [hev j hj] at h2; exact_mod_cast h2
    have := h _ hp
    rw [hod j hj] at h3
    omega


namespace FP
open RN in
/-- The loop of `pR3Rest` clearing `ok` on a dyadic prime of exponent `> 1`. -/
def okLoopS : Stmt :=
  forS i (C 0) (.div (.len facs) (C 2)) (seqs [
      .assign p (ix facs (.mul (C 2) (V i))),
      .assign ex (ix facs (.add (.mul (C 2) (V i)) (C 1))),
      when (andE (andE (.lt (.div (V y1) (C 2)) (V p)) (le (V p) (V y1)))
          (.lt (C 1) (V ex))) (.assign ok (C 0))])
end FP

variable {pp : ParamProgs}

/-- **The dyadic-prime loop** clears `ok` iff `ok` was already clear or some dyadic prime
divides `m` to a power `> 1`. -/
theorem det_okLoop (f : Frame) (m y : ℕ) (hm : 1 ≤ m) (hfac : f.getAr FP.RN.facs = FP.facWord m)
    (hy : f.getSc FP.RN.y1 = y) :
    ∃ f', DetE (PR pp) FP.okLoopS f f' ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧ ∀ q ∈ dyadicPrimes y, m.factorization q ≤ 1) ∧
      (f'.getSc FP.RN.ok = f.getSc FP.RN.ok ∨ f'.getSc FP.RN.ok = 0) ∧
      Pres [FP.RN.ok, FP.RN.i, FP.RN.p, FP.RN.ex] [] f f' := by
  let I : ℕ → Frame → Prop := fun n g =>
    g.getSc FP.RN.i = n ∧
    (∀ x, x ≠ FP.RN.ok → x ≠ FP.RN.i → x ≠ FP.RN.p → x ≠ FP.RN.ex → g.getSc x = f.getSc x) ∧
    (∀ k, g.getAr k = f.getAr k) ∧
    (g.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧ ∀ j, j < n → ¬ BadAt y m j) ∧
    (g.getSc FP.RN.ok = f.getSc FP.RN.ok ∨ g.getSc FP.RN.ok = 0)
  have hlen : ((FP.facWord m).length : ℤ) / 2 = (((FP.facWord m).length / 2 : ℕ) : ℤ) := by omega
  obtain ⟨f', hdet, hI⟩ := DetE.for_ (procs := PR pp) (v := FP.RN.i) (lo := FP.C 0)
    (hi := .div (.len FP.RN.facs) (FP.C 2))
    (body := FP.seqs [
      .assign FP.RN.p (FP.ix FP.RN.facs (.mul (FP.C 2) (FP.V FP.RN.i))),
      .assign FP.RN.ex (FP.ix FP.RN.facs (.add (.mul (FP.C 2) (FP.V FP.RN.i)) (FP.C 1))),
      FP.when (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2)) (FP.V FP.RN.p))
        (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex)))
        (.assign FP.RN.ok (FP.C 0))])
    I 0 ((FP.facWord m).length / 2) (Nat.zero_le _) f (by simp [FP.C, evalE])
    ⟨by simp, fun x _ hxi _ _ => by simp [Frame.getSc_setSc, hxi], fun k => by simp,
      by simp [Frame.getSc_setSc], Or.inl (by simp [Frame.getSc_setSc])⟩
    (fun n g hg => ⟨hg.1, by
      show (((g.getAr FP.RN.facs).length : ℕ) : ℤ) / 2 = _
      rw [hg.2.2.1, hfac]; exact hlen⟩)
    (fun n g _ hn hg => by
      obtain ⟨hi, hrest, har, hok, hok2⟩ := hg
      have hn2 : 2 * n + 1 < (FP.facWord m).length ∨ ¬ (2 * n + 1 < (FP.facWord m).length) :=
        em _
      have hpv : evalE g (FP.ix FP.RN.facs (.mul (FP.C 2) (FP.V FP.RN.i))) =
          (FP.facWord m).getD (2 * n) 0 := by
        show (g.getAr FP.RN.facs).getD (2 * g.getSc FP.RN.i).toNat 0 = _
        rw [har, hfac, hi]; congr 1 <;> omega
      set ga := g.setSc FP.RN.p (evalE g (FP.ix FP.RN.facs (.mul (FP.C 2) (FP.V FP.RN.i))))
        with hga
      have hevx : evalE ga (FP.ix FP.RN.facs (.add (.mul (FP.C 2) (FP.V FP.RN.i)) (FP.C 1))) =
          (FP.facWord m).getD (2 * n + 1) 0 := by
        show (ga.getAr FP.RN.facs).getD (2 * ga.getSc FP.RN.i + 1).toNat 0 = _
        have : ga.getSc FP.RN.i = n := by simp [hga, Frame.getSc_setSc, hi]
        rw [this]
        simp only [hga, Frame.getAr_setSc, har, hfac]; congr 1 <;> omega
      set gb := ga.setSc FP.RN.ex
        (evalE ga (FP.ix FP.RN.facs (.add (.mul (FP.C 2) (FP.V FP.RN.i)) (FP.C 1)))) with hgb
      have e1 : gb.getSc FP.RN.p = (FP.facWord m).getD (2 * n) 0 := by
        simp [hgb, hga, Frame.getSc_setSc, hpv]
      have e2 : gb.getSc FP.RN.ex = (FP.facWord m).getD (2 * n + 1) 0 := by
        simp [hgb, hevx, Frame.getSc_setSc]
      have e3 : gb.getSc FP.RN.y1 = y := by
        simp [hgb, hga, Frame.getSc_setSc]
        rw [hrest _ (by decide) (by decide) (by decide) (by decide), hy]
      have hcond : evalE gb (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2)) (FP.V FP.RN.p))
          (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex))) ≠ 0 ↔
          BadAt y m n := by
        rw [evalE_andE, evalE_andE, evalE_le]
        simp only [evalE, FP.V, FP.C, e1, e2, e3, BadAt]
        simp [and_assoc]
      have hgbi : gb.getSc FP.RN.i = n := by simp [hgb, hga, Frame.getSc_setSc, hi]
      have hgbar : ∀ k, gb.getAr k = f.getAr k := fun k => by simp [hgb, hga, har]
      have hgbs : ∀ x, x ≠ FP.RN.ok → x ≠ FP.RN.i → x ≠ FP.RN.p → x ≠ FP.RN.ex →
          gb.getSc x = f.getSc x := fun x h1 h2 h3 h4 => by
        simp [hgb, hga, Frame.getSc_setSc, h3, h4]; exact hrest x h1 h2 h3 h4
      have hgbok : gb.getSc FP.RN.ok = g.getSc FP.RN.ok := by
        simp [hgb, hga, Frame.getSc_setSc]
      have hpre : DetE (PR pp) (FP.seqs [
          .assign FP.RN.p (FP.ix FP.RN.facs (.mul (FP.C 2) (FP.V FP.RN.i))),
          .assign FP.RN.ex (FP.ix FP.RN.facs (.add (.mul (FP.C 2) (FP.V FP.RN.i)) (FP.C 1))),
          FP.when (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2)) (FP.V FP.RN.p))
            (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex)))
            (.assign FP.RN.ok (FP.C 0))]) g
          (if evalE gb (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2)) (FP.V FP.RN.p))
            (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex))) ≠ 0 then
            gb.setSc FP.RN.ok (evalE gb (FP.C 0)) else gb) := by
        refine DetE.seq (DetE.assign _ _ g) (DetE.seq (DetE.assign _ _ ga) ?_)
        by_cases hc : evalE gb (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2))
          (FP.V FP.RN.p)) (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex)))
            ≠ 0
        · rw [if_pos hc]; exact DetE.when_pos hc (DetE.assign _ _ gb)
        · rw [if_neg hc]; exact DetE.when_neg (not_not.1 hc)
      refine ⟨_, hpre, ?_⟩
      have hmk : ∀ f₁ : Frame, f₁.getSc FP.RN.i = n → (∀ k, f₁.getAr k = f.getAr k) →
          I (n + 1) (f₁.setSc FP.RN.i ((n + 1 : ℕ) : ℤ)) →
          f₁.getSc FP.RN.i = n ∧
            evalE f₁ (.div (.len FP.RN.facs) (FP.C 2)) = (((FP.facWord m).length / 2 : ℕ) : ℤ) ∧
            I (n + 1) (f₁.setSc FP.RN.i ((n + 1 : ℕ) : ℤ)) := fun f₁ h1 h2 h3 => by
        refine ⟨h1, ?_, h3⟩
        show (((f₁.getAr FP.RN.facs).length : ℕ) : ℤ) / 2 = _
        rw [h2, hfac]; exact hlen
      by_cases hc : BadAt y m n
      · have hc' := hcond.2 hc
        rw [if_pos hc']
        refine hmk _ (by simp [Frame.getSc_setSc, hgbi]) (by simp [hgbar]) ?_
        refine ⟨by simp, fun x h1 h2 h3 h4 => ?_, fun k => by simp [hgbar], ?_, Or.inr ?_⟩
        · simp [Frame.getSc_setSc, h1, h2]; exact hgbs x h1 h2 h3 h4
        · have : ¬ (∀ j, j < n + 1 → ¬ BadAt y m j) := fun h => h n (by omega) hc
          refine ⟨fun h => ?_, fun h => absurd h.2 this⟩
          simp [Frame.getSc_setSc, evalE, FP.C] at h
        · simp [Frame.getSc_setSc, evalE, FP.C]
      · have hc' : ¬ evalE gb (FP.andE (FP.andE (.lt (.div (FP.V FP.RN.y1) (FP.C 2))
          (FP.V FP.RN.p)) (FP.le (FP.V FP.RN.p) (FP.V FP.RN.y1))) (.lt (FP.C 1) (FP.V FP.RN.ex)))
            ≠ 0 := fun h => hc (hcond.1 h)
        rw [if_neg hc']
        refine hmk _ hgbi hgbar ?_
        refine ⟨by simp, fun x h1 h2 h3 h4 => ?_, fun k => by simp [hgbar], ?_, ?_⟩
        · simp [Frame.getSc_setSc, h2]; exact hgbs x h1 h2 h3 h4
        · simp only [Frame.getSc_setSc, ite_eq_right_iff]
          rw [if_neg (by decide), hgbok, hok]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
              · exact h2 j h
              · exact h ▸ hc⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun j hj => h2 j (by omega)⟩
        · simp only [Frame.getSc_setSc]
          rw [if_neg (by decide), hgbok]; exact hok2)
  refine ⟨f', hdet, ?_, hI.2.2.2.2, ⟨fun x hx => ?_, fun k _ => hI.2.2.1 k⟩⟩
  · rw [hI.2.2.2.1, okEquiv m y hm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact hI.2.1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2


/-- The continuation of the coin: `fail` on a timeout, `accept x` on `[1]`, else `skip`. -/
def coinKG {α : Type} (x : α) (l : List ℤ) : Dist (TrialStep α) :=
  Dist.pure (if l.length = 0 then TrialStep.fail
    else if l.getD 0 0 = 1 then TrialStep.accept x else TrialStep.skip)

/-- The capped coin of `bern` on `(q.num, q.den)` followed by `coinKG` is the model's
`Dist.bindCap (cp.bern q.den) (coin q)` (`rt3`, the last tier of the root trial). -/
theorem bern_bindG {α : Type} (pp : ParamProgs) (N : ℕ) (q : ℚ) (x : α) :
    (bernOut q.num (q.den : ℤ) ⌈10 * (((pp.toParams N).L1h : ℝ) + 1) ^ 2⌉₊).bind (coinKG x) =
    Dist.bindCap ((Caps.prog pp N).bern q.den) (coin (q : ℝ)) (Dist.pure .fail)
      fun b => Dist.pure (if b then TrialStep.accept x else TrialStep.skip) := by
  unfold bernOut Dist.bindCap
  rw [Dist.bind_map_eq]
  congr 1
  · congr 1
    rw [Rat.cast_def q]; simp
  · funext o
    cases o <;> simp [coinKG]

end IntegerFactorization
