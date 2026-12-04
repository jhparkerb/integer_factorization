module

public import IntegerFactorization.Sec6.PhaseBridgeC
public import IntegerFactorization.Sec6.DescentSplitC
public import IntegerFactorization.Sec6.Step3

@[expose] public section

/-!
# Step 3 over `Comp`: the per-trial hit rate `p` (PDF pp. 47–48)

Proof of Theorem 1.1, Step 3 (PDF pp. 47–48): for `t` uniform in `G_N`, `SplitEvent(t²)` (the
shortest vector of `L_{t²}` is `(∏_A p, ∏_B q)` for `r₀`-subsets `A, B ⊆ Q_good`) has probability
`≥ L_N(1/3, −3.05)` (Proposition 2.3(2), `L13_mul_card_le_card_splitEvent`); on that event all
`2 r₀` descents succeed with probability `≥ 1 − 2 r₀ (ln N)^{−2}` (Lemma 4.6(2): each
`q₀ ∈ Q_good` fails with probability `≤ (ln N)^{−2}`; union bound). So trial `m` "is accepted
with probability at least `p`", `p = 2 e^{−3.1 Λ̂_{1/3}}` (`two_exp_le_hitProb_mul_L13`). Here
over `Comp`:

* `tailS_hit_ge`: on `SplitEvent(w)` for `Q = Q_good` (`QgoodC`), the trial on `w` splits or
  accepts with probability `≥ 1 − 2 r₀ (ln N)^{−2}` over its tail coins (`fail_seqC_le`);
* `sanT_hit_ge`: the same for the sanitised trial (`sanT`), on units (`tailClean_ae`);
* `hitSet`, `measurableSet_hitSet`: the hit event of one trial on `(tail coins, z-index)`;
* `unifF`: the uniform law on `Fin n`;
* `hitSet_rate`: `(coin ⊗ uniform)(hitSet) ≥ p` (non-units hit; units by the two bounds above,
  counted as in `Blind.hit_mass`).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) {P : Params} (fac : ℕ → Comp (List (ℕ × ℕ))) (σ : Setup P)

/-- A trial value that ends the waiting: a split or an accepted record. -/
def TrHit : TrOut → Prop
  | .split _ => True
  | .accept _ _ => True
  | _ => False

/-- **The descents on `SplitEvent(w)`** (PDF p. 48): if `lgOut(N, w) = (∏_A p, ∏_B q)` with
`A, B ⊆ Q_good` disjoint `r₀`-sets, the trial on `w` passes Step 3(b) with roots `A, B`, and its
`2 r₀` descents all succeed with probability `≥ 1 − 2 r₀ (ln N)^{−2}`; then it splits (a descent
`SPLIT(d)` is a proper divisor) or accepts. -/
theorem tailS_hit_ge [StatedStepCosts prim.C] (hP : P.Spec) (hL : LargeN P.N)
    (hfacOk : ∀ m, (fac m).Ok) {s : ℤ}
    (hs : (P.sqrtHalf : ℤ) ≤ s) {w : ZMod P.N}
    (hw : SplitEvent P.N (σ.C.QgoodC prim fac σ.c₁ σ.c₂) P.r0 w) :
    ENNReal.ofReal (1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ))) ≤
      coinMeasure {b | ∃ o, tailS prim σ fac s w.val b = some o ∧ TrHit o} := by
  classical
  have hσP : σ.C.P = P := σ.hP
  have hNN : σ.X.C.N = P.N := by show σ.C.P.N = P.N; rw [hσP]
  obtain ⟨A, B, hA, hB, hAB, hAc, hBc, hlg⟩ := hw
  have hsubQ : ∀ q ∈ σ.C.QgoodC prim fac σ.c₁ σ.c₂, q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁ := by
    intro q hq
    have h1 := (Finset.mem_filter.1 hq).1
    have h2 := (Finset.mem_filter.1 h1).1
    rw [hσP] at h2; exact h2
  have hA' : A ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ := fun q hq => hsubQ q (hA hq)
  have hB' : B ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ := fun q hq => hsubQ q (hB hq)
  obtain ⟨gA, twoA, leA, sqA, pfA⟩ := side_facts hP hL hA' hAc
  obtain ⟨gB, twoB, leB, sqB, pfB⟩ := side_facts hP hL hB' hBc
  have hpre : preV σ s w.val = .ok (A.sort (· ≤ ·), B.sort (· ≤ ·)) := by
    unfold preV
    dsimp only
    rw [hlg]
    dsimp only
    rw [gA, gB, if_neg (by omega), if_neg (by omega),
      if_neg (by push Not; exact ⟨twoA, leA.trans hs, twoB, leB.trans hs, rfl, rfl⟩)]
    simp only [Int.toNat_natCast]
    have hrel : RelOK σ (∏ p ∈ A, p) (∏ p ∈ B, p) := by
      refine ⟨sqA, sqB, by rw [pfA, hAc], by rw [pfB, hBc], by rw [pfA]; exact hA',
        by rw [pfB]; exact hB', by rw [pfA, pfB]; exact hAB, fun q hq => ?_⟩
      rw [pfA, pfB] at hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact (Finset.mem_filter.1 (hA hq)).2.1
      · exact (Finset.mem_filter.1 (hB hq)).2.1
    rw [if_pos hrel, pfA, pfB]
  set L := A.sort (· ≤ ·) ++ B.sort (· ≤ ·) with hLdef
  have hok := ok_treesC prim σ fac hfacOk L
  have hsplit : (treesC prim σ fac L).AllOut (DSplitP P.N) := by
    rw [← hNN]
    exact Comp.allOut_seqC_split (fun q => Comp.allOut_bindDC_split
      (σ.X.allOut_descentTreeC_split prim fac q) fun _ => Comp.allOut_pure (by
        intro d hd; cases hd)) L
  have hψ : MeasurePreserving (fun b => evens (odds^[6] b)) coinMeasure coinMeasure :=
    measurePreserving_evens.comp (measurePreserving_odds_iterate 6)
  have hsub : (fun b => evens (odds^[6] b)) ⁻¹'
      {c | ∃ o, (treesC prim σ fac L).out c = some o ∧ ¬ o = .fail} ⊆
      {b | ∃ o, tailS prim σ fac s w.val b = some o ∧ TrHit o} := by
    rintro b ⟨o, ho, hne⟩
    simp only [Set.mem_setOf_eq]
    unfold tailS tailV
    rw [hpre]
    dsimp only
    rw [show (treesC prim σ fac (A.sort (· ≤ ·) ++ B.sort (· ≤ ·))).out (evens (odds^[6] b)) =
      some o from ho, Option.bind_some]
    unfold postV
    rcases o with _ | d | ts
    · exact absurd rfl hne
    · have hd := hsplit _ _ ho d rfl
      refine ⟨_, rfl, ?_⟩
      rw [if_pos ⟨decide_eq_true (Int.natCast_dvd_natCast.2 hd.2.2), hd.1, hd.2.1⟩]
      trivial
    · obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.1
        (Comp.out_isSome (ok_parityC prim σ (primesB (P := P)) (factorBase σ .one)
          (factorBase σ .two) (relOf (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) ts)).2 (evens (odds^[7] b)))
      refine ⟨TrOut.accept 0 (w.val, ((A.sort (· ≤ ·), B.sort (· ≤ ·)), ts), pv), ?_, trivial⟩
      dsimp only
      rw [hpv]; rfl
  -- the union bound over the `2 r₀` descents
  set ε : ℝ := (log P.N) ^ (-(2 : ℝ)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hbody : ∀ q ∈ L, ((Comp.bindDC (σ.X.descentTreeC prim fac q) fun t =>
      Comp.pure (DOut.ok [(q, t)])).outProb (· = .fail)).toReal ≤ ε := by
    intro q hqL
    have hqQ : q ∈ σ.C.QgoodC prim fac σ.c₁ σ.c₂ := by
      rcases List.mem_append.1 hqL with h | h
      · exact hA ((Finset.mem_sort _).1 h)
      · exact hB ((Finset.mem_sort _).1 h)
    have hgood := (Finset.mem_filter.1 hqQ).2.2
    have hdo := σ.X.ok_descentTreeC prim hfacOk q
    have h1 := Comp.fail_bindDC_le_const (c := σ.X.descentTreeC prim fac q)
      (f := fun t => (Comp.pure (DOut.ok [(q, t)]) : Comp (DOut (List (ℕ × TreeOut)))))
      hdo.1 (fun _ => Comp.meas_pure _) le_rfl (fun _ => by
        rw [show (Comp.pure (DOut.ok [(q, _)]) : Comp (DOut (List (ℕ × TreeOut)))).outProb
          (· = .fail) = 0 by simp [Comp.outProb, Primitives.out_pure]]; simp)
    have hnf := Comp.toReal_notFail hdo
    have hle : 1 - ε ≤ ((σ.X.descentTreeC prim fac q).outProb DOut.NotFail).toReal := by
      have e : σ.X = DescCtx.mk σ.C σ.c₁ σ.c₂ := rfl
      have hN' : σ.C.N = P.N := by show σ.C.P.N = P.N; rw [hσP]
      rw [hN'] at hgood
      rw [e]
      exact (ENNReal.ofReal_le_iff_le_toReal (Comp.outProb_ne_top _ _)).1 hgood
    linarith
  have hsum := Comp.fail_seqC_le (β := ℕ × TreeOut) (body := fun q =>
    Comp.bindDC (σ.X.descentTreeC prim fac q) fun t => Comp.pure (DOut.ok [(q, t)]))
    (fun q => Comp.ok_bindDC (σ.X.ok_descentTreeC prim hfacOk q) fun _ => Comp.ok_pure _) L
  have hsum2 : (L.map fun q => ((Comp.bindDC (σ.X.descentTreeC prim fac q) fun t =>
      Comp.pure (DOut.ok [(q, t)])).outProb (· = .fail)).toReal).sum ≤ L.length * ε := by
    have := List.sum_le_card_nsmul (L.map fun q => ((Comp.bindDC (σ.X.descentTreeC prim fac q)
      fun t => Comp.pure (DOut.ok [(q, t)])).outProb (· = .fail)).toReal) ε (by
        intro y hy
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hy
        exact hbody q hq')
    simpa using this
  have hlen : (L.length : ℝ) = 2 * P.r0 := by
    rw [hLdef, List.length_append, Finset.length_sort, Finset.length_sort, hAc, hBc]; push_cast
    ring
  have hfail : ((treesC prim σ fac L).outProb (· = .fail)).toReal ≤ 2 * P.r0 * ε := by
    have := hsum.trans hsum2
    rw [hlen] at this
    exact this
  have hnot := Comp.outProb_add_not hok (· = DOut.fail)
  have hnotR : ((treesC prim σ fac L).outProb fun v => ¬ v = .fail).toReal =
      1 - ((treesC prim σ fac L).outProb (· = .fail)).toReal := by
    have := congrArg ENNReal.toReal hnot
    rw [ENNReal.toReal_add (Comp.outProb_ne_top _ _) (Comp.outProb_ne_top _ _),
      ENNReal.toReal_one] at this
    linarith
  calc ENNReal.ofReal (1 - 2 * P.r0 * ε)
      ≤ (treesC prim σ fac L).outProb fun v => ¬ v = .fail := by
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [hnotR]; linarith
    _ = coinMeasure ((fun b => evens (odds^[6] b)) ⁻¹'
        {c | ∃ o, (treesC prim σ fac L).out c = some o ∧ ¬ o = .fail}) :=
        (hψ.measure_preimage (hok.1.measurableSet_out _).nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub

/-- **The sanitised trial hits as often** (on a unit `w`): sanitising changes the trial only on a
null set of tail coins (`tailClean_ae`). -/
theorem sanT_hit_ge [StatedStepCosts prim.C] [NeZero P.N] (hP : σ.X.C.P.Spec)
    (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac P.N) (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X)
    (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) (s : ℤ)
    {w : ZMod P.N} (hw : IsUnit w) :
    coinMeasure {b | ∃ o, tailS prim σ fac s w.val b = some o ∧ TrHit o} ≤
      coinMeasure {b | TrialOut.IsHit (sanT σ prim fac s b w)} := by
  have hnull := tailClean_ae prim σ fac hP hL hfac hfacOk hTF hch₁ hch₂ s hw
  calc coinMeasure {b | ∃ o, tailS prim σ fac s w.val b = some o ∧ TrHit o}
      ≤ coinMeasure ({b | TrialOut.IsHit (sanT σ prim fac s b w)} ∪
          {b | ¬ TailClean prim σ fac s w b}) := measure_mono fun b hb => ?_
    _ ≤ coinMeasure {b | TrialOut.IsHit (sanT σ prim fac s b w)} +
          coinMeasure {b | ¬ TailClean prim σ fac s w b} := measure_union_le _ _
    _ = _ := by rw [hnull, add_zero]
  by_cases hc : TailClean prim σ fac s w b
  · left
    obtain ⟨o, ho, hh⟩ := hb
    show TrialOut.IsHit (sanOut σ w (tailS prim σ fac s w.val b))
    rw [ho]
    rcases o with _ | g | z | ⟨z, a⟩
    · exact hh.elim
    · trivial
    · exact hh.elim
    · obtain ⟨h1, h2, h3⟩ := hc z a ho
      simp only [sanOut, h1, h2, h3, and_self, ↓reduceIte]
      trivial
  · exact Or.inr hc

/-- `w = (k + 1)²` in `ZMod N`, for the index `k` of the draw `z = k + 1`. -/
noncomputable abbrev wIdx (k : Fin (P.N - 1)) : ZMod P.N := (((k : ℕ) + 1 : ℕ) : ZMod P.N) ^ 2

/-- **The hit event of one trial** on (its tail coins, the index `k` of its draw `z = k + 1`): `z`
is not a unit, or the sanitised trial on `z²` splits or accepts (`Blind.IdxHit` of
`frozenBlind`). -/
def hitSet [StatedStepCosts prim.C] (s : ℤ) : Set ((ℕ → Bool) × Fin (P.N - 1)) :=
  {x | Nat.gcd (wIdx x.2).val P.N ≠ 1 ∨ TrialOut.IsHit (sanT σ prim fac s x.1 (wIdx x.2))}

theorem measurableSet_hitSlice [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ)
    (w : ZMod P.N) :
    MeasurableSet {b | Nat.gcd w.val P.N ≠ 1 ∨ TrialOut.IsHit (sanT σ prim fac s b w)} :=
  (cmeas_tailV prim σ fac (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) hfacOk s
    w.val).measurableSet fun o => Nat.gcd w.val P.N ≠ 1 ∨ TrialOut.IsHit (sanOut σ w o)

theorem hitSet_eq [StatedStepCosts prim.C]
    (s : ℤ) : hitSet prim fac σ s = ⋃ k ∈ (Finset.univ : Finset (Fin (P.N - 1))),
    {b | Nat.gcd (wIdx k).val P.N ≠ 1 ∨ TrialOut.IsHit (sanT σ prim fac s b (wIdx k))} ×ˢ {k} := by
  ext ⟨b, k⟩
  simp [hitSet]

theorem measurableSet_hitSet [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) :
    MeasurableSet (hitSet prim fac σ s) := by
  rw [hitSet_eq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    (measurableSet_hitSlice prim fac σ hfacOk s _).prod (measurableSet_singleton k)

/-- The uniform law on `Fin n` (the draw index `k` of `z = k + 1 ∈ {1, …, N − 1}`). -/
noncomputable def unifF (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

theorem unifF_singleton (n : ℕ) (k : Fin n) : unifF n {k} = (n : ℝ≥0∞)⁻¹ := by
  rw [unifF, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem isProb_unifF {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (unifF n) := by
  constructor
  rw [unifF, smul_apply, Measure.count_apply_finite _ Set.finite_univ,
    Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

open Classical in
/-- The collector whose one trial accepts exactly on `SplitEvent` (for the count of
`Blind.hit_mass`: units against non-units). -/
noncomputable abbrev splitBlind (Q : Finset ℕ) : Blind P.N where
  Rel := Unit
  Ω₁ := Unit
  ρ := fun _ => 1
  ρ_nonneg := fun _ => zero_le_one
  ρ_sum := by simp
  trial := fun _ w => if SplitEvent P.N Q P.r0 w then .accept () else .reject
  finish := fun _ => none
  R := 0

open Classical in
/-- **The per-trial rate** (PDF pp. 47–48): for `t` uniform in `{1, …, N − 1}` and fair tail coins,
the trial hits (`hitSet`) with probability `≥ p = 2 e^{−3.1 Λ̂_{1/3}}`: a non-unit hits; a unit `t`
gives `SplitEvent(t²)` for `Q_good` with probability `≥ L_N(1/3, −3.05)` among units
(`L13_mul_card_le_card_splitEvent`), and then the trial hits with probability
`≥ 1 − 2 r₀ (ln N)^{−2}` (`tailS_hit_ge`, `sanT_hit_ge`); `two_exp_le_hitProb_mul_L13` gives the
product `≥ p`. -/
theorem hitSet_rate (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (prim : Primitives) [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (σ : Setup P),
      FacSpec fac P.N → (∀ m, (fac m).Ok) → (σ.C.g₀, σ.C.g₁) ∈ P.Gbox →
      3 * (P.rootPrimes σ.C.g₀ σ.C.g₁).card ≤ 4 * (σ.C.QgoodC prim fac σ.c₁ σ.c₂).card →
      (∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) → (∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) →
      ENNReal.ofReal (2 * exp (-(3.1 * P.Λ13h))) ≤
        (coinMeasure.prod (unifF (P.N - 1))) (hitSet prim fac σ (P.sqrtHalf : ℤ)) := by
  obtain ⟨N₂, h2⟩ := two_exp_le_hitProb_mul_L13
  obtain ⟨N₃, h3⟩ := L13_mul_card_le_card_splitEvent hC
  obtain ⟨N₆, h6⟩ := Params.evLargeN
  refine ⟨max (max N₂ N₃) (max N₆ 4), fun P hP hN hodd hnp hpp hB prim _ fac σ hfac hfacOk hg
    hQc hch₁ hch₂ => ?_⟩
  have hL : LargeN P.N := h6 P hP (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hN4 : 4 ≤ P.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have : NeZero P.N := ⟨by omega⟩
  have hσP : σ.C.P = P := σ.hP
  have hPX : σ.X.C.P = P := hσP
  have hPs : σ.X.C.P.Spec := by rw [hPX]; exact hP
  have hLs : LargeN σ.X.C.P.N := by rw [hPX]; exact hL
  have hTF : TunedFacts σ.X := tunedFacts_of hPs hLs (by rw [show σ.X.C.P = P from hPX]; exact hg)
  obtain ⟨hε0, hεp⟩ := h2 P hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  set Q := σ.C.QgoodC prim fac σ.c₁ σ.c₂ with hQ
  have hQsub : Q ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ := by
    intro q hq
    have h1 := (Finset.mem_filter.1 hq).1
    have h2 := (Finset.mem_filter.1 h1).1
    rw [hσP] at h2; exact h2
  have hsm := h3 P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) hodd hnp hpp hB
    (σ.C.g₀, σ.C.g₁) hg Q hQsub hQc
  set ε : ℝ := 2 * P.r0 * (log P.N) ^ (-(2 : ℝ)) with hεdef
  set s : ℤ := (P.sqrtHalf : ℤ)
  -- the hit mass of the `SplitEvent` collector (units against non-units)
  have hN1 : 1 < P.N := by omega
  have hrate : (splitBlind (P := P) Q).TrialRate (L13 P.N (-3.05)) := by
    unfold Blind.TrialRate
    have e : ∑ t : (ZMod P.N)ˣ, ∑ ω₁ : Unit, (splitBlind (P := P) Q).ρ ω₁ *
        (if (splitBlind (P := P) Q).Hit ((splitBlind (P := P) Q).trial ω₁
          ((t ^ 2 : (ZMod P.N)ˣ) : ZMod P.N)) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun t : (ZMod P.N)ˣ =>
          SplitEvent P.N Q P.r0 ((t ^ 2 : (ZMod P.N)ˣ) : ZMod P.N)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Finset.univ_unique, Finset.sum_singleton, splitBlind, one_mul, Blind.Hit]
      by_cases h : SplitEvent P.N Q P.r0 ((t : ZMod P.N) ^ 2) <;>
        simp [h, Units.val_pow_eq_pow_val, TrialOut.IsHit]
    refine le_of_le_of_eq ?_ e.symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hsm
    exact_mod_cast hsm
  have hmass := (splitBlind (P := P) Q).hit_mass hN1 hrate
  -- per index
  set G : Fin (P.N - 1) → ℝ := fun k => (coinMeasure {b | Nat.gcd (wIdx k).val P.N ≠ 1 ∨
    TrialOut.IsHit (sanT σ prim fac s b (wIdx k))}).toReal with hG
  have hper : ∀ k : Fin (P.N - 1), (1 - ε) *
      (if (splitBlind (P := P) Q).IdxHit () (wIdx k) then (1 : ℝ) else 0) ≤ G k := by
    intro k
    by_cases hk : (splitBlind (P := P) Q).IdxHit () (wIdx k)
    · rw [if_pos hk, mul_one]
      by_cases hu : Nat.gcd (wIdx k).val P.N ≠ 1
      · have : {b | Nat.gcd (wIdx k).val P.N ≠ 1 ∨
            TrialOut.IsHit (sanT σ prim fac s b (wIdx k))} = Set.univ := by
          ext b; simp [hu]
        have hε' : 0 ≤ ε := by positivity
        simp only [hG, this, measure_univ, ENNReal.toReal_one]
        linarith
      · have hsplit : SplitEvent P.N Q P.r0 (wIdx k) := by
          rcases hk with hk | hk
          · exact absurd hk hu
          · simp only [Blind.Hit, splitBlind] at hk
            by_contra hne
            simp [hne, TrialOut.IsHit] at hk
        have hwu : IsUnit (wIdx k) := Blind.isUnit_of_gcd_val (not_not.1 hu)
        have h1 := tailS_hit_ge prim fac σ hP hL hfacOk (s := s) le_rfl hsplit
        have h2 := sanT_hit_ge prim fac σ hPs hLs hfac hfacOk hTF hch₁ hch₂ s hwu
        have h3 : coinMeasure {b | TrialOut.IsHit (sanT σ prim fac s b (wIdx k))} ≤
            coinMeasure {b | Nat.gcd (wIdx k).val P.N ≠ 1 ∨
              TrialOut.IsHit (sanT σ prim fac s b (wIdx k))} :=
          measure_mono fun b hb => Or.inr hb
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ((h1.trans h2).trans h3)
    · rw [if_neg hk, mul_zero]
      exact ENNReal.toReal_nonneg
  -- the measure of `hitSet`
  have hpos : (0 : ℝ) < (P.N : ℝ) - 1 := by
    have : (1 : ℝ) < P.N := by exact_mod_cast hN1
    linarith
  have hcast : (((P.N - 1 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / ((P.N : ℝ) - 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos]
    congr 1
    rw [show (P.N : ℝ) - 1 = ((P.N - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp,
      ENNReal.ofReal_natCast]
  have hmeas : (coinMeasure.prod (unifF (P.N - 1))) (hitSet prim fac σ s) =
      ENNReal.ofReal (∑ k, G k / ((P.N : ℝ) - 1)) := by
    rw [hitSet_eq, measure_biUnion_finset]
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg ENNReal.toReal_nonneg hpos.le]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Measure.prod_prod, unifF_singleton, hcast]
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top coinMeasure _)]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← div_eq_mul_one_div]
    · intro k _ k' _ hne
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      exact (Set.mem_singleton_iff.1 (Set.mem_prod.1 hx).2).symm.trans
        (Set.mem_singleton_iff.1 (Set.mem_prod.1 hx').2)
    · intro k _
      exact (measurableSet_hitSlice prim fac σ hfacOk s _).prod (measurableSet_singleton k)
  rw [hmeas]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ a : Unit × Fin (P.N - 1), (if (splitBlind (P := P) Q).IdxHit a.1
      ((((a.2 : ℕ) + 1 : ℕ) : ZMod P.N) ^ 2) then (splitBlind (P := P) Q).ρ a.1 / ((P.N : ℝ) - 1)
        else 0) = ∑ k : Fin (P.N - 1),
      (if (splitBlind (P := P) Q).IdxHit () (wIdx k) then (1 : ℝ) else 0) / ((P.N : ℝ) - 1) := by
    rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [splitBlind]
    split_ifs <;> simp
  replace hmass := hmass.trans_eq hsum
  have hle : (1 - ε) * ∑ k : Fin (P.N - 1),
      (if (splitBlind (P := P) Q).IdxHit () (wIdx k) then (1 : ℝ) else 0) / ((P.N : ℝ) - 1) ≤
      ∑ k, G k / ((P.N : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hper k) hpos.le
  calc 2 * exp (-(3.1 * (P.Λ13h : ℝ))) ≤ (1 - ε) * L13 P.N (-3.05) := hεp
    _ ≤ (1 - ε) * ∑ k : Fin (P.N - 1),
        (if (splitBlind (P := P) Q).IdxHit () (wIdx k) then (1 : ℝ) else 0) / ((P.N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hmass hε0
    _ ≤ _ := hle

end PhaseC

end IntegerFactorization
