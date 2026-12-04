module

public import IntegerFactorization.Sec6.PhaseBlindC

@[expose] public section

/-!
# Step 3 over `Comp`: sanitising the trials is null, and the trials are measurable (PDF p. 48)

Proof of Theorem 1.1, Step 3 (PDF p. 48): "Because `Factor` has zero error, its returned
factorizations depend solely on `w_m`", so the collection of Steps 3–4 is the blind collector
`frozenBlind` for the trials' tail coins `b` (Sec6/PhaseBlindC.lean). That collector reads each
trial through `sanOut`, which turns an accepted record violating the invariant `AccRecordInv`,
storing a
parity vector other than `parity`, or storing a `w` other than `w_m` into a rejection. Here:

* `TailClean`, `tailClean_ae`: for a unit `w`, the tail coins on which sanitising changes the trial
  on `w` form a null set (the descents' invariants fail only on a null set, `aeOut_treesC`; the
  stored parity vector is `parity` on every coin sequence, `out_parityC`; the stored `w` is `w`);
* `tunedFacts_of`: the tuned-parameter facts the descents' invariants use hold for every
  `(g₀, g₁) ∈ G_box` (Lemma 2.8(4), `Params.alg_case`, `root_case`, `rat_case`);
* `CMeas` (countable range, every preimage measurable — what `Comp.Meas` says of a computation's
  value) and `cmeas_tailV`: the trial's value on `w` is such a function of its tail coins;
* `tailV_isSome`, `tailV_ne_restart`: the trial's value on `w` is always defined and is never a
  restart.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

/-- A map with countable range all of whose preimages are measurable (as `Comp.Meas` says of the
value of a computation). -/
def CMeas {X β : Type*} [MeasurableSpace X] (f : X → β) : Prop :=
  (Set.range f).Countable ∧ ∀ s, MeasurableSet (f ⁻¹' s)

namespace CMeas

variable {X Y β γ : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem const (v : β) : CMeas fun _ : X => v :=
  ⟨(Set.countable_singleton v).mono (Set.range_const_subset), fun _ => MeasurableSet.const _⟩

theorem comp_left {f : X → β} (h : CMeas f) (g : β → γ) : CMeas (g ∘ f) :=
  ⟨by rw [Set.range_comp]; exact h.1.image g, fun s => h.2 (g ⁻¹' s)⟩

theorem comp_measurable {f : X → β} (h : CMeas f) {ψ : Y → X} (hψ : Measurable ψ) :
    CMeas (f ∘ ψ) :=
  ⟨h.1.mono (Set.range_comp_subset_range ψ f), fun s => hψ (h.2 s)⟩

/-- A map built from the value of a first map and the argument. -/
theorem dep {g : X → β} (hg : CMeas g) {h : β → X → γ} (hh : ∀ y, CMeas (h y)) :
    CMeas fun x => h (g x) x := by
  refine ⟨(hg.1.biUnion fun y _ => (hh y).1).mono ?_, fun s => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion (Set.mem_range_self x) (Set.mem_range_self x)
  · have e : (fun x => h (g x) x) ⁻¹' s = ⋃ y ∈ Set.range g, g ⁻¹' {y} ∩ h y ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_range, exists_prop]
      exact ⟨fun hx => ⟨g x, ⟨x, rfl⟩, rfl, hx⟩, by rintro ⟨_, _, rfl, hx⟩; exact hx⟩
    rw [e]
    exact MeasurableSet.biUnion hg.1 fun y _ => (hg.2 {y}).inter ((hh y).2 s)

/-- Finitely many such maps, as one map into the functions on the index type. -/
theorem pi {ι : Type*} [Finite ι] {β : ι → Type*} {f : (i : ι) → X → β i} (h : ∀ i, CMeas (f i)) :
    CMeas fun x i => f i x := by
  have hc : (Set.range fun x i => f i x).Countable :=
    (Set.countable_pi fun i => (h i).1).mono (by rintro _ ⟨x, rfl⟩ i; exact Set.mem_range_self x)
  refine ⟨hc, fun s => ?_⟩
  have e : (fun x i => f i x) ⁻¹' s =
      ⋃ v ∈ Set.range (fun x i => f i x) ∩ s, ⋂ i, f i ⁻¹' {v i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff,
      Set.mem_inter_iff, Set.mem_range, exists_prop]
    refine ⟨fun hx => ⟨_, ⟨⟨x, rfl⟩, hx⟩, fun i => rfl⟩, ?_⟩
    rintro ⟨v, ⟨-, hv⟩, hx⟩
    have : (fun i => f i x) = v := funext hx
    rw [this]; exact hv
  rw [e]
  haveI := Fintype.ofFinite ι
  exact MeasurableSet.biUnion (hc.mono Set.inter_subset_left) fun v _ =>
    MeasurableSet.iInter fun i => (h i).2 {v i}

theorem measurableSet {f : X → β} (h : CMeas f) (p : β → Prop) : MeasurableSet {x | p (f x)} :=
  h.2 {y | p y}

end CMeas

theorem Comp.out_isSome {α : Type} {c : Comp α} (hc : c.Returns) (ω : ℕ → Bool) :
    (c.out ω).isSome := by
  unfold Comp.out
  rw [Option.isSome_map]
  exact hc ω

theorem Comp.Meas.cmeas_out {α : Type} {c : Comp α} (hc : c.Meas) : CMeas c.out :=
  CMeas.comp_left (f := c) hc _

namespace PhaseC

variable (prim : Primitives) {P : Params} (σ : Setup P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- **The tuned-parameter facts** the descents' invariants use (`TunedFacts`, Lemma 2.8(4),
PDF p. 12) hold for every `(g₀, g₁) ∈ G_box`: `Params.alg_case`, `root_case`, and `rat_case`
with `Y_J = B`. -/
theorem tunedFacts_of {X : DescCtx} (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hg : (X.C.g₀, X.C.g₁) ∈ X.C.P.Gbox) : TunedFacts X := by
  have hgm := (Finset.mem_filter.1 hg).1
  simp only [Finset.mem_product, Finset.mem_Icc] at hgm
  obtain ⟨⟨hg0, hg0'⟩, hg1, hg1'⟩ := hgm
  refine ⟨fun j q hj hq ab hab => Params.alg_case hP hL hj hq hab,
    fun q hq1 hq2 ab hab => Params.root_case hP hL hq1 hq2 hab, fun q hq w hw => ?_⟩
  have hqm := (Finset.mem_filter.1 hq).1
  rw [Finset.mem_Ioc] at hqm
  have hq1 : X.C.P.Q0 < 2 * q := by omega
  have hT := Params.rat_case hP hL hq1 hqm.2 hw hg0 hg0' hg1 hg1'
  obtain ⟨hy, hu⟩ := hT.bounds hP hL
  refine ⟨hy, hu, ?_⟩
  obtain ⟨-, -, -, hYk, -⟩ := hT
  rw [Params.Y_of_ge hP hL le_rfl] at hYk
  exact hYk

/-- The trial on `w` with the stored primes and factor bases (`tailV`). -/
noncomputable abbrev tailS [StatedStepCosts prim.C] (s : ℤ) (w : ℕ) (b : ℕ → Bool) : Option TrOut :=
  tailV prim σ fac (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) s w b

/-- **Tail coins clean on `w`**: an accepted record of the trial on `w` with tail coins `b`
satisfies what `sanOut` checks, so sanitising does not change the trial. -/
def TailClean [StatedStepCosts prim.C] (s : ℤ) (w : ZMod P.N) (b : ℕ → Bool) : Prop :=
  ∀ z a, tailS prim σ fac s w.val b = some (.accept z a) →
    AccRecordInv σ a ∧ a.2.2 = parity σ (accRel a) ∧ a.1 = w.val

/-- **Sanitising changes the trial on a unit `w` only on a null set of tail coins** (Definition 6.1,
Step 3(b)–(c), PDF pp. 45–46; used on PDF p. 48): the record stores `w`; its parity vector is
`parity` on every coin sequence (`out_parityC`, coprime pairs from `RelTreesPost`); and
`AccRecordInv` fails
only where the descents' invariants fail (`aeOut_treesC`), a null set of the coins
`evens (odds^[6] b)`, which are fair coins. -/
theorem tailClean_ae [StatedStepCosts prim.C] [NeZero P.N] (hP : σ.X.C.P.Spec)
    (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac P.N) (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X)
    (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) (s : ℤ)
    {w : ZMod P.N} (hw : IsUnit w) :
    coinMeasure {b | ¬ TailClean prim σ fac s w b} = 0 := by
  classical
  have hσP : σ.C.P = P := σ.hP
  have hfac' : FacSpec fac σ.X.C.N := by
    show FacSpec fac σ.C.P.N
    rw [hσP]; exact hfac
  set ψ : (ℕ → Bool) → (ℕ → Bool) := fun b => evens (odds^[6] b) with hψdef
  have hψm : Measurable ψ := measurable_evens.comp (Comp.measurable_odds_iterate 6)
  have hψ : coinMeasure.map ψ = coinMeasure := by
    rw [show ψ = evens ∘ odds^[6] from rfl, ← Measure.map_map measurable_evens
      (Comp.measurable_odds_iterate 6), Comp.map_odds_iterate, Comp.map_evens]
  rcases hpre : preV σ s w.val with _ | g | ⟨la, lb⟩
  · refine le_antisymm (le_of_eq ?_) bot_le
    rw [show {b | ¬ TailClean prim σ fac s w b} = ∅ from ?_, measure_empty]
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro z a h
    unfold tailS tailV at h
    rw [hpre] at h
    cases h
  · refine le_antisymm (le_of_eq ?_) bot_le
    rw [show {b | ¬ TailClean prim σ fac s w b} = ∅ from ?_, measure_empty]
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro z a h
    unfold tailS tailV at h
    rw [hpre] at h
    cases h
  let TI : DOut (List (ℕ × TreeOut)) → Prop := fun o => ∀ ts, o = .ok ts →
    ts.map Prod.fst = la ++ lb ∧
      ∀ x ∈ ts, σ.X.TreeInv x.1 (treeRel x.2) ∧ σ.X.TreePost (treeRel x.2)
  have hnull : coinMeasure (ψ ⁻¹'
      {b | ∃ v, (treesC prim σ fac (la ++ lb)).out b = some v ∧ ¬ TI v}) = 0 := by
    refine le_antisymm ((Measure.le_map_apply hψm.aemeasurable _).trans ?_) bot_le
    rw [hψ]
    have hroots := roots_of_preV σ hpre
    exact (aeOut_treesC prim σ fac hP hL hfac' hfacOk hTF (la ++ lb) fun q hq => by
      have := hroots q hq
      show q ∈ σ.C.P.rootPrimes σ.C.g₀ σ.C.g₁
      rw [hσP]; exact this).le
  refine le_antisymm ((measure_mono ?_).trans hnull.le) bot_le
  intro b hb
  simp only [Set.mem_setOf_eq, TailClean, not_forall] at hb
  obtain ⟨z, a, h, hna⟩ := hb
  unfold tailS tailV at h
  rw [hpre] at h
  dsimp only at h
  obtain ⟨o, hto, hpost⟩ := Option.bind_eq_some_iff.1 h
  rcases o with _ | d | ts
  · cases hpost
  · unfold postV at hpost
    have h' := Option.some.inj hpost
    split at h' <;> cases h'
  unfold postV at hpost
  obtain ⟨pv, hpv, hacc⟩ := Option.map_eq_some_iff.1 hpost
  cases hacc
  refine ⟨_, hto, fun hTI => hna ?_⟩
  obtain ⟨h1, h2⟩ := hTI ts rfl
  have hinv := accInv_of_parts σ (by rwa [ZMod.natCast_zmod_val]) (ZMod.val_lt w) hpre h1 h2 pv
  refine ⟨hinv, ?_, rfl⟩
  have hcop := pairs_cop_of_relInv2 hinv.2.2
  rw [show relOf la lb ts = accRel (w.val, ((la, lb), ts), pv) from rfl,
    out_parityC prim σ _ hch₁ hch₂ hcop] at hpv
  exact (Option.some.inj hpv).symm

variable (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))

/-- **The trial's value on `w` is a measurable function of its tail coins** with countable range
(`treesC` and `parityC` are measurable computations). -/
theorem cmeas_tailV [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) (w : ℕ) :
    CMeas (tailV prim σ fac ps fb₁ fb₂ s w) := by
  unfold tailV
  rcases preV σ s w with _ | g | ⟨la, lb⟩
  · exact CMeas.const _
  · exact CMeas.const _
  · dsimp only
    have hg : CMeas fun b => (treesC prim σ fac (la ++ lb)).out (evens (odds^[6] b)) :=
      (ok_treesC prim σ fac hfacOk _).1.cmeas_out.comp_measurable
        (measurable_evens.comp (Comp.measurable_odds_iterate 6))
    refine CMeas.dep hg (h := fun y b => y.bind fun o =>
      postV prim σ ps fb₁ fb₂ w la lb o (odds^[7] b)) fun y => ?_
    rcases y with _ | o
    · exact CMeas.const _
    · rcases o with _ | d | ts
      · exact CMeas.const _
      · exact CMeas.const _
      · simp only [Option.bind_some]
        unfold postV
        exact ((ok_parityC prim σ ps fb₁ fb₂ _).1.cmeas_out.comp_measurable
          (measurable_evens.comp (Comp.measurable_odds_iterate 7))).comp_left
          (Option.map fun pv => TrOut.accept 0 (w, ((la, lb), ts), pv))

/-- The trial's value on `w` is defined on every coin sequence (`treesC`, `parityC` halt). -/
theorem tailV_isSome [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) (w : ℕ)
    (b : ℕ → Bool) :
    (tailV prim σ fac ps fb₁ fb₂ s w b).isSome := by
  unfold tailV
  rcases preV σ s w with _ | g | ⟨la, lb⟩
  · rfl
  · rfl
  · dsimp only
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
      (Comp.out_isSome (ok_treesC prim σ fac hfacOk (la ++ lb)).2 (evens (odds^[6] b)))
    rw [ho, Option.bind_some]
    unfold postV
    rcases o with _ | d | ts
    · rfl
    · rfl
    · rw [Option.isSome_map]
      exact Comp.out_isSome (ok_parityC prim σ ps fb₁ fb₂ _).2 (evens (odds^[7] b))

/-- The trial's value on `w` is never a restart. -/
theorem tailV_ne_restart [StatedStepCosts prim.C] (s : ℤ) (w : ℕ) (b : ℕ → Bool) :
    tailV prim σ fac ps fb₁ fb₂ s w b ≠ some .restart := by
  intro h
  unfold tailV at h
  rcases hp : preV σ s w with _ | g | ⟨la, lb⟩ <;> rw [hp] at h
  · cases h
  · cases h
  · dsimp only at h
    obtain ⟨o, -, hpost⟩ := Option.bind_eq_some_iff.1 h
    unfold postV at hpost
    rcases o with _ | d | ts
    · cases hpost
    · have h' := Option.some.inj hpost
      split at h' <;> cases h'
    · obtain ⟨pv, -, hpv⟩ := Option.map_eq_some_iff.1 hpost
      cases hpv

end PhaseC

end IntegerFactorization
