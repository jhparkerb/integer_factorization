module

public import IntegerFactorization.Sec6.PhaseRateC
public import IntegerFactorization.Sec6.PiCountC
public import IntegerFactorization.Sec6.PhaseDrawZC

@[expose] public section

/-!
# Step 3 of the proof of Theorem 1.1 over `Comp`: Steps 3–5 split `N` (PDF pp. 47–48)

Proof of Theorem 1.1, Step 3 (PDF pp. 47–48): "View the `M_cap` independent capped draws
`z_1, …, z_{M_cap}` … as pre-sampled"; conditioned on every draw finishing, `z` is uniform on
`{1, …, N − 1}^{M_cap}`, and the union bound over the draws costs `M_cap 2^{−10(ln N)²}`; trial `m`
"is accepted with probability at least `p`", and with `M_cap ≥ 16 R_tot/p` Chebyshev gives at
least `R_tot` hits with probability `≥ 99/100`; "for every `u`, the conditional split probability
is at least `99/100 · 1/2`". Here, for the stored data of Step 2's good event:

* `drawSet`, `cleanSet`, `succSet`, `infSet`: the draws give `z`; the tail coins are clean on every
  unit; the frozen collector's outcome on `z` is a proper divisor; its run on `z` is informative;
* `restC_ge_sum`: the split probability of Steps 3–5 is at least
  `∑_z Pr[draws give z] · Pr[clean ∧ succ_z]` (the bridge `restC_split_of_frozen`, and the
  independence of draws and tail coins, `measurePreserving_drawTail`);
* `pi_drawSet`: `Pr[draws give z] = qU^M` (each draw is uniform given that it finishes);
* `succ_ge_inf`: `∑_z Pr[succ_z] ≥ ½ ∑_z Pr[inf_z]` (`frozen_informative_le`, PDF p. 48);
* `inf_ge`: `∑_z Pr[inf_z] ≥ 99/100 · (N − 1)^M` (`pi_count_ge` with the rate `hitSet_rate`);
* `restC_ge`: `Pr[Steps 3–5 split] ≥ 99/200 · (1 − fU)^{M_cap}`.
-/

namespace IntegerFactorization

open MeasureTheory Real Finset
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) {P : Params} (fac : ℕ → Comp (List (ℕ × ℕ))) (σ : Setup P)

/-! ### The frozen collector depends on the tail coins only through its trial table -/

/-- The trial table of the tail coins `b`: trial `k` on `w`. -/
noncomputable def trialTab [StatedStepCosts prim.C] (s : ℤ) {M : ℕ} (b : Fin M → ℕ → Bool) :
    Fin M → ZMod P.N → Option TrOut :=
  fun k w => tailS prim σ fac s w.val (b k)

theorem cmeas_trialTab [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ)
    (M : ℕ) :
    CMeas (trialTab prim fac σ s (M := M)) :=
  CMeas.pi fun k => CMeas.pi fun w =>
    (cmeas_tailV prim σ fac (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) hfacOk s
      w.val).comp_measurable (measurable_pi_apply k)

theorem frozenBlind_eq_of_tab [StatedStepCosts prim.C] (s : ℤ) {M : ℕ} {b b' : Fin M → ℕ → Bool}
    (h : trialTab prim fac σ s b = trialTab prim fac σ s b') :
    frozenBlind σ prim fac s M b = frozenBlind σ prim fac s M b' := by
  unfold frozenBlind
  congr 1
  funext o w
  rcases o with _ | i
  · rfl
  · exact congrArg (sanOut σ w) (congrFun (congrFun h i) w)

theorem outcome_congr {N M : ℕ} {B B' : Blind N} (h : B = B') (ω : Fin M → B.Ω₁)
    (ω' : Fin M → B'.Ω₁) (hω : HEq ω ω') (z : Fin M → Fin (N - 1)) :
    B.outcome ω z = B'.outcome ω' z := by
  subst h; cases hω; rfl

theorem informative_congr {N M : ℕ} {B B' : Blind N} (h : B = B') (ω : Fin M → B.Ω₁)
    (ω' : Fin M → B'.Ω₁) (hω : HEq ω ω') (z : Fin M → Fin (N - 1)) :
    B.Informative (ω, z) ↔ B'.Informative (ω', z) := by
  subst h; cases hω; rfl

/-- A property of the tail coins that depends only on the trial table is measurable. -/
theorem measurableSet_of_tab [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok)
    (s : ℤ) {M : ℕ}
    (Q : (Fin M → ℕ → Bool) → Prop)
    (hQ : ∀ b b', trialTab prim fac σ s b = trialTab prim fac σ s b' → Q b → Q b') :
    MeasurableSet {b | Q b} := by
  have e : {b | Q b} = trialTab prim fac σ s ⁻¹' (trialTab prim fac σ s '' {b | Q b}) := by
    ext b
    refine ⟨fun h => ⟨b, h, rfl⟩, ?_⟩
    rintro ⟨b', hb', he⟩
    exact hQ b' b he hb'
  rw [e]
  exact (cmeas_trialTab prim fac σ hfacOk s M).2 _

/-! ### The events -/

/-- The draws give `z`: draw `k` returns `z_k + 1`. -/
def drawSet (M : ℕ) (z : Fin M → Fin (P.N - 1)) : Set (Fin M → ℕ → Bool) :=
  Set.univ.pi fun k => {c | ∃ v, (drawZC prim (P := P)).out c = some v ∧ v = some (Blind.zval z k)}

/-- The tail coins are clean on every unit (`TailClean`). -/
def cleanSet [StatedStepCosts prim.C] (s : ℤ) (M : ℕ) : Set (Fin M → ℕ → Bool) :=
  {b | ∀ k (w : ZMod P.N), IsUnit w → TailClean prim σ fac s w (b k)}

/-- The frozen collector's outcome on `z` is a proper divisor of `N`. -/
def succSet [StatedStepCosts prim.C] (s : ℤ) (M : ℕ)
    (z : Fin M → Fin (P.N - 1)) : Set (Fin M → ℕ → Bool) :=
  {b | ∃ d, (frozenBlind σ prim fac s M b).outcome (fun m => some m) z = some d ∧ Proper P.N d}

/-- The frozen collector's run on `z` is informative. -/
def infSet [StatedStepCosts prim.C] (s : ℤ) (M : ℕ)
    (z : Fin M → Fin (P.N - 1)) : Set (Fin M → ℕ → Bool) :=
  {b | (frozenBlind σ prim fac s M b).Informative (fun m => some m, z)}

theorem measurableSet_drawSet (M : ℕ) (z : Fin M → Fin (P.N - 1)) :
    MeasurableSet (drawSet prim M z) :=
  MeasurableSet.univ_pi fun _ => (ok_drawZC prim).1.measurableSet_out _

theorem measurableSet_cleanSet [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok)
    (s : ℤ) (M : ℕ) :
    MeasurableSet (cleanSet prim fac σ s M) :=
  measurableSet_of_tab prim fac σ hfacOk s _ fun _ _ h hb k w hw z a ha =>
    hb k w hw z a ((congrFun (congrFun h k) w).trans ha)

theorem measurableSet_succSet [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok)
    (s : ℤ) (M : ℕ)
    (z : Fin M → Fin (P.N - 1)) : MeasurableSet (succSet prim fac σ s M z) :=
  measurableSet_of_tab prim fac σ hfacOk s _ fun b b' h hb => by
    obtain ⟨d, hd, hp⟩ := hb
    exact ⟨d, (outcome_congr (frozenBlind_eq_of_tab prim fac σ s h).symm _ _ HEq.rfl z).trans hd,
      hp⟩

theorem measurableSet_infSet [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok)
    (s : ℤ) (M : ℕ)
    (z : Fin M → Fin (P.N - 1)) : MeasurableSet (infSet prim fac σ s M z) :=
  measurableSet_of_tab prim fac σ hfacOk s _ fun b b' h hb => by
    exact (informative_congr (frozenBlind_eq_of_tab prim fac σ s h) _ _ HEq.rfl z).1 hb

/-! ### The draws (PDF p. 47: each finished capped draw is uniform on `{1, …, N − 1}`) -/

theorem coin_draw_eq (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < P.N) :
    coinMeasure {c | ∃ v, (drawZC prim (P := P)).out c = some v ∧ v = some j} =
      prim.qU (P.N - 1) P.Tel := by
  classical
  have hm : MeasurableSet {c | ∃ v, (drawZC prim (P := P)).out c = some v ∧ v = some j} :=
    (ok_drawZC prim).1.measurableSet_out _
  rw [← lintegral_indicator_one hm]
  have hpt : ∀ c, Set.indicator {c | ∃ v, (drawZC prim (P := P)).out c = some v ∧ v = some j}
      (1 : (ℕ → Bool) → ℝ≥0∞) c =
      ((drawZC prim (P := P)).out c).elim 0 (fun o => if o = some j then (1 : ℝ≥0∞) else 0) := by
    intro c
    rcases h : (drawZC prim (P := P)).out c with _ | o
    · simp [Set.indicator, h]
    · by_cases ho : o = some j <;> simp [Set.indicator, h, ho]
  rw [lintegral_congr hpt, lintegral_drawZC prim hN hT]
  simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Option.some.injEq]
  rw [Finset.sum_eq_single (j - 1)]
  · rw [if_pos (by omega), one_mul]
  · intro k _ hk
    rw [if_neg (by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The `M` draws give `z` with probability `qU^M`** (independent draws, each uniform on
`{1, …, N − 1}` given that it finishes). -/
theorem pi_drawSet (hN : 2 ≤ P.N) (hT : 1 ≤ P.Tel) (M : ℕ) (z : Fin M → Fin (P.N - 1)) :
    (Measure.pi fun _ : Fin M => coinMeasure) (drawSet prim M z) =
      prim.qU (P.N - 1) P.Tel ^ M := by
  rw [drawSet, Measure.pi_pi]
  rw [Finset.prod_congr rfl fun k _ => coin_draw_eq prim hN hT (j := Blind.zval z k)
    (Nat.succ_pos _) (by have := (z k).isLt; simp only [Blind.zval]; omega)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The unclean tail coins are null** (`tailClean_ae` for every trial and every unit). -/
theorem pi_cleanSet_compl [StatedStepCosts prim.C] [NeZero P.N] (hP : σ.X.C.P.Spec)
    (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac P.N) (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X)
    (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) (s : ℤ) (M : ℕ) :
    (Measure.pi fun _ : Fin M => coinMeasure) (cleanSet prim fac σ s M)ᶜ = 0 := by
  have hsub : (cleanSet prim fac σ s M)ᶜ ⊆ ⋃ k : Fin M, ⋃ w : ZMod P.N,
      Function.eval k ⁻¹' {c | IsUnit w ∧ ¬ TailClean prim σ fac s w c} := by
    intro b hb
    simp only [cleanSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hb
    obtain ⟨k, w, hw, hc⟩ := hb
    exact Set.mem_iUnion₂.2 ⟨k, w, hw, hc⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => measure_iUnion_null fun w => ?_)
  refine Measure.pi_eval_preimage_null _ ?_
  by_cases hw : IsUnit w
  · exact measure_mono_null (fun c hc => hc.2)
      (tailClean_ae prim σ fac hP hL hfac hfacOk hTF hch₁ hch₂ s hw)
  · exact measure_mono_null (fun c hc => absurd hc.1 hw) measure_empty

theorem pi_clean_inter [StatedStepCosts prim.C] [NeZero P.N] (hP : σ.X.C.P.Spec)
    (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac P.N) (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X)
    (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) (s : ℤ) (M : ℕ)
    (T : Set (Fin M → ℕ → Bool)) :
    (Measure.pi fun _ : Fin M => coinMeasure) (cleanSet prim fac σ s M ∩ T) =
      (Measure.pi fun _ : Fin M => coinMeasure) T := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc (Measure.pi fun _ : Fin M => coinMeasure) T
      ≤ (Measure.pi fun _ : Fin M => coinMeasure) (cleanSet prim fac σ s M ∩ T ∪
          (cleanSet prim fac σ s M)ᶜ) := measure_mono fun b hb => by
        by_cases hc : b ∈ cleanSet prim fac σ s M
        · exact Or.inl ⟨hc, hb⟩
        · exact Or.inr hc
    _ ≤ _ := (measure_union_le _ _).trans (by
        rw [pi_cleanSet_compl prim fac σ hP hL hfac hfacOk hTF hch₁ hch₂ s M, add_zero])

/-! ### The lower bound through the bridge -/

open Polynomial in
/-- **Steps 3–5 split with probability at least `∑_z Pr[draws give z] · Pr[clean ∧ succ_z]`**
(PDF p. 47: the draws are independent of the rest; the bridge `restC_split_of_frozen`). -/
theorem restC_ge_sum [StatedStepCosts prim.C] [NeZero P.N] (M : ℕ) (hfac : FacSpec fac P.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hN2 : 2 ≤ P.N) (hUo : UnitsOK σ)
    (hdU : ∀ ι, IsUnit
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N))
    (hfin : ∀ b, (frozenBlind σ prim fac (σ.X.C.P.sqrtHalf : ℤ) M b).FinishSpec) :
    ∑ z : Fin M → Fin (P.N - 1),
      (Measure.pi fun _ : Fin M => coinMeasure) (drawSet prim M z) *
        (Measure.pi fun _ : Fin M => coinMeasure)
          (cleanSet prim fac σ (σ.X.C.P.sqrtHalf : ℤ) M ∩
            succSet prim fac σ (σ.X.C.P.sqrtHalf : ℤ) M z) ≤
    (restC prim P fac (σ, (Rtot σ, M), (primesB (P := P), factorBase σ .one,
      factorBase σ .two))).outProb fun o => ∃ d, o = .split d := by
  classical
  set μb := Measure.pi fun _ : Fin M => coinMeasure with hμb
  set s : ℤ := (σ.X.C.P.sqrtHalf : ℤ) with hs
  set S := ⋃ z ∈ (univ : Finset (Fin M → Fin (P.N - 1))),
    drawSet prim M z ×ˢ (cleanSet prim fac σ s M ∩ succSet prim fac σ s M z) with hSdef
  have hS : (μb.prod μb) S = ∑ z, μb (drawSet prim M z) *
      μb (cleanSet prim fac σ s M ∩ succSet prim fac σ s M z) := by
    rw [hSdef, measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun z _ => Measure.prod_prod _ _
    · intro z _ z' _ hne
      refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun k => ?_)
      have h1 := (Set.mem_prod.1 hx).1 k (Set.mem_univ k)
      have h2 := (Set.mem_prod.1 hx').1 k (Set.mem_univ k)
      obtain ⟨v, hv, hve⟩ := h1
      obtain ⟨v', hv', hv'e⟩ := h2
      rw [hv] at hv'
      have e := hve.symm.trans ((Option.some.inj hv').trans hv'e)
      have := Option.some.inj e
      simp only [Blind.zval] at this
      exact Fin.ext (by omega)
    · intro z _
      exact (measurableSet_drawSet prim M z).prod
        ((measurableSet_cleanSet prim fac σ hfacOk s M).inter
          (measurableSet_succSet prim fac σ hfacOk s M z))
  rw [← hS]
  have hmp := measurePreserving_drawTail M
  have hSm : MeasurableSet S := MeasurableSet.biUnion (Set.to_countable _) fun z _ =>
    (measurableSet_drawSet prim M z).prod ((measurableSet_cleanSet prim fac σ hfacOk s M).inter
      (measurableSet_succSet prim fac σ hfacOk s M z))
  calc (μb.prod μb) S = coinMeasure (drawTail M ⁻¹' S) :=
        (hmp.measure_preimage hSm.nullMeasurableSet).symm
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨z, -, hz⟩ := Set.mem_iUnion₂.1 hω
        obtain ⟨hdraw, hcl, d, hd, hp⟩ := hz
        have hdr : ∀ k : Fin M, (drawZC prim (P := P)).out (evens (trialCoins ω k)) =
            some (some (Blind.zval z k)) := by
          intro k
          obtain ⟨v, hv, rfl⟩ := hdraw k (Set.mem_univ k)
          exact hv
        exact ⟨_, restC_split_of_frozen prim fac σ M hfac hfacOk hN2 hUo hdU ω z hdr
          (fun k w hw => hcl k w hw) (hfin _) hd hp, d, rfl⟩

/-! ### Half of the informative draws split (PDF p. 48) -/

open Classical in
theorem sum_measure_eq_lintegral {M : ℕ} (S : (Fin M → Fin (P.N - 1)) → Set (Fin M → ℕ → Bool))
    (hS : ∀ z, MeasurableSet (S z)) :
    ∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (S z) =
      ∫⁻ b, ((univ.filter fun z => b ∈ S z).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin M => coinMeasure) := by
  classical
  have e : ∀ b, ((univ.filter fun z => b ∈ S z).card : ℝ≥0∞) = ∑ z, (S z).indicator 1 b := by
    intro b
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : b ∈ S z <;> simp [h]
  simp_rw [e]
  rw [lintegral_finsetSum _ fun z _ => measurable_one.indicator (hS z)]
  exact Finset.sum_congr rfl fun z _ => (lintegral_indicator_one (hS z)).symm

open Classical in
theorem succ_ge_inf [StatedStepCosts prim.C] [NeZero P.N] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) (M : ℕ)
    (hinf : ∀ b : Fin M → ℕ → Bool, (univ.filter fun z : Fin M → Fin (P.N - 1) =>
      b ∈ infSet prim fac σ s M z).card ≤
      2 * (univ.filter fun z : Fin M → Fin (P.N - 1) => b ∈ succSet prim fac σ s M z).card) :
    ∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (infSet prim fac σ s M z) ≤
      2 * ∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (succSet prim fac σ s M z) := by
  rw [sum_measure_eq_lintegral _ (measurableSet_infSet prim fac σ hfacOk s M),
    sum_measure_eq_lintegral _ (measurableSet_succSet prim fac σ hfacOk s M),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun b => ?_
  exact_mod_cast hinf b

/-! ### Chebyshev over the trials (PDF p. 47) -/

theorem inf_ge [StatedStepCosts prim.C] [NeZero P.N] (hN2 : 2 ≤ P.N) (hfacOk : ∀ m, (fac m).Ok)
    (s : ℤ) (M : ℕ)
    (hfin : ∀ b, (frozenBlind σ prim fac s M b).FinishSpec) (p : ℝ)
    (hp : ENNReal.ofReal p ≤ (coinMeasure.prod (unifF (P.N - 1))) (hitSet prim fac σ s))
    (hR8 : 8 ≤ Rtot σ) (hM : 16 * (Rtot σ : ℝ) ≤ M * p) :
    ENNReal.ofReal (99 / 100) * ((P.N - 1 : ℕ) : ℝ≥0∞) ^ M ≤
      ∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (infSet prim fac σ s M z) := by
  classical
  have := isProb_unifF (n := P.N - 1) (by omega)
  set μX := coinMeasure.prod (unifF (P.N - 1)) with hμX
  set E := hitSet prim fac σ s with hE
  have hq : p ≤ (μX E).toReal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hp
  have hc := pi_count_ge μX (measurableSet_hitSet prim fac σ hfacOk s) p hq M (Rtot σ) hR8 hM
  set T : Set ((Fin M → ℕ → Bool) × (Fin M → Fin (P.N - 1))) :=
    ⋃ z ∈ (univ : Finset (Fin M → Fin (P.N - 1))), infSet prim fac σ s M z ×ˢ {z} with hT
  have hTm : MeasurableSet T := MeasurableSet.biUnion (Set.to_countable _) fun z _ =>
    (measurableSet_infSet prim fac σ hfacOk s M z).prod (measurableSet_singleton z)
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℕ → Bool) (Fin (P.N - 1)) (Fin M)
    (fun _ => coinMeasure) (fun _ => unifF (P.N - 1))
  have hsub : {x : Fin M → (ℕ → Bool) × Fin (P.N - 1) |
      Rtot σ ≤ (univ.filter fun i => x i ∈ E).card} ⊆
      MeasurableEquiv.arrowProdEquivProdArrow (ℕ → Bool) (Fin (P.N - 1)) (Fin M) ⁻¹' T := by
    intro x hx
    set b : Fin M → ℕ → Bool := fun i => (x i).1
    set z : Fin M → Fin (P.N - 1) := fun i => (x i).2
    refine Set.mem_iUnion₂.2 ⟨z, Finset.mem_univ _, ?_, rfl⟩
    have hcnt : Rtot σ ≤ (univ.filter fun m =>
        (frozenBlind σ prim fac s M b).IdxHit (some m) (wOf z m)).card := hx
    rw [Blind.card_filter_univ_eq_length] at hcnt
    have hne := (frozenBlind σ prim fac s M b).scan_ne_fail (hfin b) (fun m => some m) (wOf z)
      (List.finRange M) [] (by simp) (by simp; omega) (by simpa using hcnt)
    show (frozenBlind σ prim fac s M b).Informative (fun m => some m, z)
    unfold Blind.Informative Blind.run
    revert hne
    cases (frozenBlind σ prim fac s M b).scan (fun m => some m) (wOf z) (List.finRange M) [] <;>
      simp
  have h1 : ENNReal.ofReal (99 / 100) ≤ ((Measure.pi fun _ : Fin M => coinMeasure).prod
      (Measure.pi fun _ : Fin M => unifF (P.N - 1))) T :=
    hc.trans ((measure_mono hsub).trans (le_of_eq (hmp.measure_preimage hTm.nullMeasurableSet)))
  have h2 : ((Measure.pi fun _ : Fin M => coinMeasure).prod
      (Measure.pi fun _ : Fin M => unifF (P.N - 1))) T =
      ∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (infSet prim fac σ s M z) *
        (((P.N - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ M := by
    rw [hT, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.prod_prod, ← Set.univ_pi_singleton, Measure.pi_pi]
      simp only [unifF_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro z _ z' _ hne
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      exact (Set.mem_singleton_iff.1 (Set.mem_prod.1 hx).2).symm.trans
        (Set.mem_singleton_iff.1 (Set.mem_prod.1 hx').2)
    · intro z _
      exact (measurableSet_infSet prim fac σ hfacOk s M z).prod (measurableSet_singleton z)
  rw [h2, ← Finset.sum_mul] at h1
  have hK0 : ((P.N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show P.N - 1 ≠ 0 by omega)
  have hKt : ((P.N - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ENNReal.ofReal (99 / 100) * ((P.N - 1 : ℕ) : ℝ≥0∞) ^ M
      ≤ (∑ z, (Measure.pi fun _ : Fin M => coinMeasure) (infSet prim fac σ s M z)) *
          (((P.N - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ M * ((P.N - 1 : ℕ) : ℝ≥0∞) ^ M :=
        mul_le_mul_left h1 _
    _ = _ := by
        rw [mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hK0 hKt, one_pow, mul_one]

/-! ### Steps 3–5 split `N` (PDF pp. 47–48) -/

open Classical in
/-- **Steps 3–5 split with probability `≥ 99/200 · (1 − fU)^{M_cap}`** (PDF pp. 47–48): the draws
give `z` with probability `qU^{M_cap}` each, `qU (N − 1) = 1 − fU`; the tail coins are clean almost
surely; at least half of the informative `z` split (`frozen_informative_le`), and the informative
`z` have mass `≥ 99/100` (Chebyshev with `M_cap ≥ 16 R_tot/p`). -/
theorem restC_ge (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
      (∀ m, (fac m).Ok) → ∀ D, Good2 prim P fac D →
        ENNReal.ofReal (99 / 200) * (1 - prim.fU (P.N - 1) P.Tel) ^ (Mcap D.1) ≤
          (restC prim P fac D).outProb fun o => ∃ d, o = .split d := by
  obtain ⟨N₁, h1⟩ := frozen_informative_le hC
  obtain ⟨N₂, h2⟩ := frozenBlind_finishSpec hC
  obtain ⟨N₃, h3⟩ := hitSet_rate hC
  obtain ⟨N₆, h6⟩ := Params.evLargeN
  refine ⟨max (max N₁ N₂) (max N₃ (max N₆ 4)), fun P hP hN hodd hnp hpp hB prim _ fac hfac hfacOk
    D hD => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N₂ ≤ P.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ P.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN6 : N₆ ≤ P.N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN4 : 4 ≤ P.N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hL : LargeN P.N := h6 P hP hN6
  have : NeZero P.N := ⟨by omega⟩
  have hN2 : 2 ≤ P.N := by omega
  have hk := two_le_card_primeFactors (by omega) hpp
  obtain ⟨σ, ⟨R, M⟩, ps, fb₁, fb₂⟩ := D
  have hD' := hD
  obtain ⟨hg, -, -, -, hready, hch₁, hch₂, -, hps, hRM⟩ := hD'
  simp only [Prod.mk.injEq] at hps hRM
  obtain ⟨rfl, rfl⟩ := hRM
  obtain ⟨rfl, rfl, rfl⟩ := hps
  set s : ℤ := (σ.X.C.P.sqrtHalf : ℤ) with hsdef
  have hσP : σ.C.P = P := σ.hP
  have hPX : σ.X.C.P = P := hσP
  have hs0 : (P.sqrtHalf : ℤ) = s := by rw [hsdef, hPX]
  have hPs : σ.X.C.P.Spec := by rw [hPX]; exact hP
  have hLs : LargeN σ.X.C.P.N := by rw [hPX]; exact hL
  have hTF : TunedFacts σ.X := tunedFacts_of hPs hLs (by rw [hPX]; exact hg)
  obtain ⟨hUo, hdU⟩ := good2_units prim fac hB hD
  have hfin : ∀ b, (frozenBlind σ prim fac s (Mcap σ) b).FinishSpec :=
    h2 P hP hN2' hB prim fac _ hD s (Mcap σ)
  have hinf : ∀ b : Fin (Mcap σ) → ℕ → Bool, (univ.filter fun z : Fin (Mcap σ) → Fin (P.N - 1) =>
      (frozenBlind σ prim fac s (Mcap σ) b).Informative (fun m => some m, z)).card ≤
      2 * (univ.filter fun z : Fin (Mcap σ) → Fin (P.N - 1) =>
        ∃ d, (frozenBlind σ prim fac s (Mcap σ) b).outcome (fun m => some m) z = some d ∧
          Proper P.N d).card :=
    h1 P hP hN1 hB hodd hk prim fac _ hD s (Mcap σ)
  have hQc : 3 * (σ.C.P.rootPrimes σ.C.g₀ σ.C.g₁).card ≤
      4 * (σ.C.QgoodC prim fac σ.c₁ σ.c₂).card := hready.2.2.2
  rw [hσP] at hQc
  have hrate := h3 P hP hN3 hodd hnp hpp hB prim fac σ hfac hfacOk hg hQc hch₁ hch₂
  rw [hs0] at hrate
  have hT1 : 1 ≤ P.Tel := Params.one_le_Tel hP (by linarith [hL.logN])
  -- `R_tot ≥ 8` and `16 R_tot ≤ M_cap p`
  have hR8 : 8 ≤ Rtot σ := by simp only [Rtot, Drow, Lch]; omega
  set p : ℝ := 2 * exp (-(3.1 * P.Λ13h)) with hp
  have hM16 : 16 * (Rtot σ : ℝ) ≤ (Mcap σ : ℝ) * p := by
    have hΛ0 : (0 : ℝ) ≤ P.Λ13h := by
      have h1 := (abs_le.1 hP.Λ13h_near).1
      have h2 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
      linarith only [h1, h2]
    have hM : 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) ≤ Mcap σ := Mcap_ge σ hP hΛ0
    have he : exp (3.1 * (P.Λ13h : ℝ)) * exp (-(3.1 * P.Λ13h)) = 1 := by
      rw [← exp_add]; simp
    calc 16 * (Rtot σ : ℝ) = 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) * p := by
          rw [hp]; linear_combination (-16 * (Rtot σ : ℝ)) * he
      _ ≤ (Mcap σ : ℝ) * p := mul_le_mul_of_nonneg_right hM (by positivity)
  -- the pieces
  have hsum := restC_ge_sum prim fac σ (Mcap σ) hfac hfacOk hN2 hUo hdU hfin
  simp only [pi_drawSet prim hN2 hT1,
    pi_clean_inter prim fac σ hPs hLs hfac hfacOk hTF hch₁ hch₂] at hsum
  rw [← Finset.mul_sum] at hsum
  have hsi := succ_ge_inf prim fac σ hfacOk s (Mcap σ) fun b => by
    have e1 : (univ.filter fun z => b ∈ infSet prim fac σ s (Mcap σ) z) =
        univ.filter fun z : Fin (Mcap σ) → Fin (P.N - 1) =>
          (frozenBlind σ prim fac s (Mcap σ) b).Informative (fun m => some m, z) :=
      Finset.filter_congr fun z _ => Iff.rfl
    have e2 : (univ.filter fun z => b ∈ succSet prim fac σ s (Mcap σ) z) =
        univ.filter fun z : Fin (Mcap σ) → Fin (P.N - 1) =>
          ∃ d, (frozenBlind σ prim fac s (Mcap σ) b).outcome (fun m => some m) z = some d ∧
            Proper P.N d :=
      Finset.filter_congr fun z _ => Iff.rfl
    rw [e1, e2]
    exact hinf b
  have hig := inf_ge prim fac σ hN2 hfacOk s (Mcap σ) hfin p hrate hR8 hM16
  -- `qU (N − 1) = 1 − fU`
  have hK0 : ((P.N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show P.N - 1 ≠ 0 by omega)
  have hKt : ((P.N - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hq : prim.qU (P.N - 1) P.Tel * ((P.N - 1 : ℕ) : ℝ≥0∞) = 1 - prim.fU (P.N - 1) P.Tel := by
    unfold Primitives.qU
    exact ENNReal.div_mul_cancel hK0 hKt
  have e2 : ENNReal.ofReal (99 / 200) = 2⁻¹ * ENNReal.ofReal (99 / 100) := by
    rw [show (99 / 200 : ℝ) = 2⁻¹ * (99 / 100) by norm_num, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (99 / 200) * (1 - prim.fU (P.N - 1) P.Tel) ^ (Mcap σ)
      = prim.qU (P.N - 1) P.Tel ^ (Mcap σ) *
          (2⁻¹ * (ENNReal.ofReal (99 / 100) * ((P.N - 1 : ℕ) : ℝ≥0∞) ^ (Mcap σ))) := by
        rw [← hq, mul_pow, e2]; ring
    _ ≤ prim.qU (P.N - 1) P.Tel ^ (Mcap σ) * (2⁻¹ * ∑ z, (Measure.pi fun _ : Fin (Mcap σ) =>
          coinMeasure) (infSet prim fac σ s (Mcap σ) z)) := by gcongr
    _ ≤ prim.qU (P.N - 1) P.Tel ^ (Mcap σ) * ∑ z, (Measure.pi fun _ : Fin (Mcap σ) =>
          coinMeasure) (succSet prim fac σ s (Mcap σ) z) := by
        gcongr
        rw [ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
        exact hsi
    _ ≤ _ := hsum

/-! ### The union bound over the draws is `o(1)` (PDF p. 47) -/

/-- **The union bound over the `z`-draws is `o(1)`** (PDF p. 47: the draws time out with
probability `≤ M_cap 2^{−10(ln N)²}`): `M_cap · 2^{−T_el} ≤ 1/50` for large `N`, since
`M_cap ≤ 3600 e^{39.1 ln N + 43.1}` (`B ≤ e^{18 Λ_{1/3} + 20}`, `Λ_{1/3} ≤ ln N`) and
`T_el ≥ 10 (ln N)²`. -/
theorem Mcap_tel_le : EvParams fun P => ∀ σ : Setup P,
    (Mcap σ : ℝ) * (2⁻¹ : ℝ) ^ P.Tel ≤ 1 / 50 := by
  refine Params.evLargeN.mono fun P hP hL σ => ?_
  set L := log (P.N : ℝ) with hLdef
  have hL4 : (10 : ℝ) ^ 4 ≤ L := hL.logN
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨-, hBl, hB0⟩ := Params.B_log hP hL
  have hΛ := Lambda13_le_log hL1
  have hΛh := abs_le.1 hP.Λ13h_near
  have hL1h := abs_le.1 hP.L1h_near
  have hη := Params.eta_le (P := P)
  set X := exp (18 * L + 20) with hX
  have hX1 : 1 ≤ X := one_le_exp (by linarith)
  have hBX : (P.B : ℝ) ≤ X := by
    rw [← exp_log hB0]; exact exp_le_exp.2 (by linarith)
  have hLX : L + 2 ≤ X := by
    have := add_one_le_exp (L + 1)
    exact le_trans (by linarith) (this.trans (exp_le_exp.2 (by linarith)))
  -- `R_tot ≤ 200 X²`
  have hpB : ((primesB (P := P)).length : ℝ) ≤ P.B + 1 := by
    have : (primesB (P := P)).length ≤ P.B + 1 := by
      unfold primesB
      rw [Finset.length_sort]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hfb : ∀ ι, ((factorBase σ ι).length : ℝ) ≤ (P.B + 1) ^ 2 := by
    intro ι
    have : (factorBase σ ι).length ≤ (P.B + 1) ^ 2 := by
      classical
      have hnd := nodup_fbList (cdS σ ι) (σ.C.ftil (σ.X.vec ι)) (nodup_primesB (P := P))
      unfold factorBase
      rw [← List.toFinset_card_of_nodup hnd]
      refine (Finset.card_le_card (t := Finset.range (P.B + 1) ×ˢ Finset.range (P.B + 1))
        fun x hx => ?_).trans (by simp [Finset.card_product, sq])
      obtain ⟨hp, -, hs, -⟩ := mem_fbList.1 (List.mem_toFinset.1 hx)
      have := (mem_primesB_iff.1 hp).1
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    exact_mod_cast this
  have hLch : (Lch P : ℝ) ≤ 4 * ((L + 2) ^ 2 + 1) + 40 := by
    have hq0 : (0 : ℚ) ≤ (P.L1h + 1) ^ 2 := sq_nonneg _
    have hc : (⌈(P.L1h + 1) ^ 2⌉₊ : ℚ) < (P.L1h + 1) ^ 2 + 1 := Nat.ceil_lt_add_one hq0
    have hc' : (⌈(P.L1h + 1) ^ 2⌉₊ : ℝ) < ((P.L1h : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast hc
    have h2 : ((P.L1h : ℝ) + 1) ^ 2 ≤ (L + 2) ^ 2 := by
      have h0 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith
      nlinarith
    unfold Lch
    push_cast
    linarith
  have hR : (Rtot σ : ℝ) ≤ 200 * X ^ 2 := by
    have e : (Rtot σ : ℝ) = 6 + (primesB (P := P)).length + (factorBase σ .one).length +
        (factorBase σ .two).length + 2 * Lch P := by
      simp only [Rtot, Drow]; push_cast; ring
    rw [e]
    have h1 := hfb .one
    have h2 := hfb .two
    have hB1 : (P.B : ℝ) + 1 ≤ 2 * X := by linarith
    have hB2 : ((P.B : ℝ) + 1) ^ 2 ≤ 4 * X ^ 2 := by
      have := mul_le_mul hB1 hB1 (by positivity) (by positivity); nlinarith
    have hL2 : (L + 2) ^ 2 ≤ X ^ 2 := by
      have := mul_le_mul hLX hLX (by linarith) (by positivity); nlinarith
    nlinarith
  -- `Mcf ≤ 18 e^{3.1 (ln N + 1)}`
  have hMcf : (P.Mcf : ℝ) ≤ 18 * exp (3.1 * (L + 1)) := by
    obtain ⟨-, h⟩ := hP.Mcf_win
    have he : exp (log 16 + 3.1 * (P.Λ13h : ℝ)) = 16 * exp (3.1 * P.Λ13h) := by
      rw [exp_add, exp_log (by norm_num)]
    rw [he] at h
    have hE : exp (3.1 * (P.Λ13h : ℝ)) ≤ exp (3.1 * (L + 1)) := exp_le_exp.2 (by linarith)
    have hE1 : 1 ≤ exp (3.1 * (L + 1)) := one_le_exp (by linarith)
    have hE0 : 0 ≤ exp (3.1 * (P.Λ13h : ℝ)) := (exp_pos _).le
    nlinarith
  -- the product
  have hT := Params.Tel_ge hP hL1
  have h2T : (2⁻¹ : ℝ) ^ P.Tel ≤ exp (-(5 * L ^ 2)) :=
    (Params.eta_le_exp P.Tel).trans (exp_le_exp.2 (by linarith))
  have hMc : (Mcap σ : ℝ) ≤ 3600 * exp (39.1 * L + 43.1) := by
    have e : (Mcap σ : ℝ) = Rtot σ * P.Mcf := by simp only [Mcap]; push_cast; ring
    have eX : X ^ 2 * exp (3.1 * (L + 1)) = exp (39.1 * L + 43.1) := by
      rw [hX, sq, ← exp_add, ← exp_add]; ring_nf
    rw [e]
    calc (Rtot σ : ℝ) * P.Mcf ≤ (200 * X ^ 2) * (18 * exp (3.1 * (L + 1))) :=
          mul_le_mul hR hMcf (Nat.cast_nonneg _) (by positivity)
      _ = 3600 * (X ^ 2 * exp (3.1 * (L + 1))) := by ring
      _ = _ := by rw [eX]
  have h30 : (2 : ℝ) ^ 30 ≤ exp 30 := by
    rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) 30
  calc (Mcap σ : ℝ) * (2⁻¹ : ℝ) ^ P.Tel ≤ 3600 * exp (39.1 * L + 43.1) * exp (-(5 * L ^ 2)) :=
        mul_le_mul hMc h2T (by positivity) (by positivity)
    _ = 3600 * exp (39.1 * L + 43.1 - 5 * L ^ 2) := by rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ 3600 * exp (-30) := by
        gcongr
        nlinarith
    _ ≤ 1 / 50 := by
        rw [exp_neg]
        have : (0 : ℝ) < exp 30 := exp_pos _
        rw [← div_eq_mul_inv, div_le_div_iff₀ this (by norm_num)]
        nlinarith

/-! ### Step 3 of the proof of Theorem 1.1 (PDF pp. 47–48) -/

/-- **Steps 3–5 split with probability `≥ 99/100 · 1/2 − 1/100`** on Step 2's good event, for
large `N` (PDF p. 48: "for every `u`, the conditional split probability is at least
`99/100 · 1/2`", less the `o(1)` of the draws' timeouts, `M_cap 2^{−T_el} ≤ 1/50`). -/
theorem restC_ge_third (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
      (∀ m, (fac m).Ok) → ∀ D, Good2 prim P fac D →
        ENNReal.ofReal (99 / 100 * (1 / 2) - 1 / 100) ≤
          (restC prim P fac D).outProb fun o => ∃ d, o = .split d := by
  obtain ⟨N₁, h1⟩ := restC_ge hC
  obtain ⟨N₂, h2⟩ := Mcap_tel_le
  obtain ⟨N₆, h6⟩ := Params.evLargeN
  refine ⟨max (max N₁ N₂) (max N₆ 4), fun P hP hN hodd hnp hpp hB prim _ fac hfac hfacOk D hD =>
    le_trans ?_ (h1 P hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hodd hnp hpp
      hB prim fac hfac hfacOk D hD)⟩
  have hL : LargeN P.N := h6 P hP (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hN4 : 4 ≤ P.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hMT := h2 P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) D.1
  have hT1 : 1 ≤ P.Tel := Params.one_le_Tel hP (by linarith [hL.logN])
  set M := Mcap D.1
  set f := prim.fU (P.N - 1) P.Tel with hf
  have hflt : f < 2⁻¹ ^ P.Tel := drawZC_timeout_lt prim (by omega) hT1
  have hf1 : f ≤ 1 := prim.fU_le_one _ _
  have hft : f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hf1
  set fr := f.toReal with hfr
  have hfr0 : 0 ≤ fr := ENNReal.toReal_nonneg
  have hfr1 : fr ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hf1; simpa using this
  have hfrT : fr ≤ (2⁻¹ : ℝ) ^ P.Tel := by
    have := ENNReal.toReal_mono (by simp) hflt.le
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have hsub : 1 - f = ENNReal.ofReal (1 - fr) := by
    rw [ENNReal.ofReal_sub _ hfr0, ENNReal.ofReal_one, hfr, ENNReal.ofReal_toReal hft]
  rw [hsub, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -fr by linarith) M
  have hMf : (M : ℝ) * fr ≤ 1 / 50 :=
    (mul_le_mul_of_nonneg_left hfrT (Nat.cast_nonneg _)).trans hMT
  have : 1 - (M : ℝ) * fr ≤ (1 - fr) ^ M := by
    have e : (1 : ℝ) + M * -fr = 1 - M * fr := by ring
    rw [← e, show (1 : ℝ) - fr = 1 + -fr by ring]; exact hbern
  nlinarith

/-- **Step 3 of the proof of Theorem 1.1** (PDF pp. 47–48): for all large `N` that are odd,
composite, not prime powers, and have no prime factor `≤ B`, if `Factor` returns prime
factorizations (`FacSpec`) and return measurably, one outer phase returns a proper divisor of `N`
with probability `> 1/3`: "Overall, each outer phase splits `N` independently with probability at
least `3/4 · 98/100 · 99/100 · 1/2 − o(1) > 1/3`". -/
theorem phaseC_one_third (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
      (∀ m, (fac m).Ok) →
        1 / 3 < (phaseC prim P fac).outProb fun o => ∃ d, o = some d ∧ Proper P.N d :=
  ((phaseC_one_third_of_restC hC).and (restC_ge_third hC)).mono
    fun _ _ ⟨h1, h3⟩ hodd hnp hpp hB prim _ fac hfac hfacOk =>
      h1 hB prim fac hfac hfacOk (1 / 100) le_rfl fun D hD =>
        h3 hodd hnp hpp hB prim fac hfac hfacOk D hD

end PhaseC

end IntegerFactorization
