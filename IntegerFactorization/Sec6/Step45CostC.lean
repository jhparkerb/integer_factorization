import IntegerFactorization.Sec6.PhaseC
import IntegerFactorization.Sec6.DescentCostC
import IntegerFactorization.Sec6.LapSamplerCost

/-!
# Steps 4–5 of the outer phase: expected time and worst-case space (PDF pp. 46–49)
-/

namespace IntegerFactorization

open Real Polynomial Phase
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace PhaseC

/-! ### The hypotheses on the input of Steps 4–5

Stated in the form Steps 1–3 produce them (to be derived from their output invariants). -/

/-- What Steps 4–5 use about their input, holding (at least almost surely) when Step 4 is
reached (for the expected time):
* `ctx`, `lnb₁`, `lnb₂`: the context hypotheses of Step 1 (`h₀` irreducible, `(g₀, g₁)` in the
  box) and `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` (Lemma 4.2(2)'s output), from which Lemma 5.2's hypotheses follow
  (`sideHyp_of`);
* `len`, `rtot`: at most `R_tot` accepted records, `R_tot ≤ L_N(1/3, 18.1)` (PDF p. 49);
* `trees`: every accepted record has `2 r₀` trees, each satisfying `DescCtx.TreeOK` (at most
  `exp((ln ln N)²)` nodes, at most `L_N(1/3, 0.1)` bits, every pair primitive in `[1, N]²`). -/
structure Step45Hyp {P : Params} (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    Prop where
  ctx : D.1.C.Hyp
  lnb₁ : D.1.c₁ ∈ D.1.C.LNBt
  lnb₂ : D.1.c₂ ∈ D.1.C.LNBt
  len : acc.length ≤ D.2.1.1
  rtot : (D.2.1.1 : ℝ) ≤ L13 P.N 18.1
  trees : ∀ x ∈ acc, x.2.2.1.2.length = 2 * P.r0 ∧ ∀ y ∈ x.2.2.1.2, D.1.X.TreeOK y.2

/-! ### Lemma 5.2's cost, from its statement -/

/-- **Lemma 5.2** (PDF p. 43) as `lemma52Comp` charges it: under its hypotheses, the time
`sqTime ≤ K d³ B_bit² + K`, the space `sqSpace ≤ K d² B_bit + K`, and a returned `β̂` has
`deg β̂ < d` and `|β̂_j| ≤ 2^{B_bit}` (`lemma_5_2_alg`, Sec5/Lemma52.lean), with `K ≥ 1`. -/
theorem lemma52_spec : ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : FormField), F.Hyp → ∀ (N M : ℕ), 1 ≤ M →
    (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) → Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    ((sqTime F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 3 * (FormField.Bbit F.d M N m : ℝ) ^ 2 + K) ∧
      ((sqSpace F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 2 * (FormField.Bbit F.d M N m : ℝ) + K) ∧
      ∀ β, sqAlg F N M m ab = some β →
        β.degree < F.d ∧ ∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N m := by
  obtain ⟨K, hK⟩ := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec lemma_5_2_alg))
  refine ⟨max K 1, le_max_right _ _, fun F hF N M hM hc hirr m ab hab => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hK F hF N M hM hc hirr m ab hab
  change _ ≤ ENNReal.ofReal (K * _ * (FormField.Bbit F.d M N m : ℝ) ^ 2 + K) at h1
  change _ ≤ ENNReal.ofReal (K * _ * (FormField.Bbit F.d M N m : ℝ) + K) at h2
  change _ → ∃ β : ℤ[X], _ = some β ∧ β.degree < F.d ∧
    (∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N m) ∧ _ at h4
  have hK' : K ≤ max K 1 := le_max_left _ _
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (ENNReal.ofReal_le_ofReal ?_),
    fun β hβ => ?_⟩
  · have : (0 : ℝ) ≤ (F.d : ℝ) ^ 3 * (FormField.Bbit F.d M N m : ℝ) ^ 2 := by positivity
    nlinarith
  · have : (0 : ℝ) ≤ (F.d : ℝ) ^ 2 * (FormField.Bbit F.d M N m : ℝ) := by positivity
    nlinarith
  · have hex : ∃ y : F.K, y ^ 2 = F.Γtil ab := by
      by_contra h
      have := h3.2 h
      change sqAlg F N M m ab = none at this
      rw [this] at hβ; cases hβ
    obtain ⟨β', hβ', hd, hcoef, -⟩ := h4 hex
    change sqAlg F N M m ab = some β' at hβ'
    rw [hβ] at hβ'
    cases hβ'
    exact ⟨hd, hcoef⟩

/-- The form field Lemma 5.2 runs on (`formOf`) satisfies `F.Hyp` and matches `c̃⁽ι⁾`. -/
theorem formOf_spec {P : Params} {σ : Setup P} {ι : Side} {F : FormField}
    (h : formOf σ ι = some F) : F.Hyp ∧ Matches σ.C (σ.X.vec ι) F := by
  classical
  unfold formOf at h
  split_ifs at h with hex
  · cases h; exact hex.choose_spec

/-- Lemma 5.2's hypotheses on side `ι` other than the form field (PDF p. 43). -/
def SideHyp {P : Params} (σ : Setup P) (ι : Side) : Prop :=
  1 ≤ P.M ∧ (∀ i, |σ.C.coeff (σ.X.vec ι) i| ≤ 2 * (P.M : ℤ)) ∧
    Irreducible ((σ.C.ftil (σ.X.vec ι)).map (Int.castRingHom (ZMod 3)))

variable {P : Params} (σ : Setup P)

theorem formOf_d {ι : Side} {F : FormField} (h : formOf σ ι = some F) : F.d = P.d := by
  rw [(formOf_spec h).2.1]; exact congrArg Params.d σ.hP

/-- **Time of one Lemma 5.2 invocation** (`sqrtSideC`), on primitive pairs in `[1, N]²`. -/
theorem tb_sqrtSideC {K : ℝ} (hK : 1 ≤ K ∧ ∀ (F : FormField), F.Hyp → ∀ (N M : ℕ), 1 ≤ M →
    (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) → Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    ((sqTime F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 3 * (FormField.Bbit F.d M N m : ℝ) ^ 2 + K) ∧
      ((sqSpace F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 2 * (FormField.Bbit F.d M N m : ℝ) + K) ∧
      ∀ β, sqAlg F N M m ab = some β →
        β.degree < F.d ∧ ∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N m)
    {ι : Side} (hS : SideHyp σ ι) (ab : List (ℤ × ℤ)) (hab : ∀ w ∈ ab, PairOK P.N w) :
    (sqrtSideC σ ι ab).TB
      (ENNReal.ofReal (K * P.d ^ 3 * (FormField.Bbit P.d P.M P.N ab.length : ℝ) ^ 2 + K))
      (fun _ => True) := by
  unfold sqrtSideC
  split
  · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
  · next F hF =>
    obtain ⟨hFH, hM⟩ := formOf_spec hF
    have hd := formOf_d σ hF
    have hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ) := by
      intro i hi
      have hd' := hM.1
      have := hM.2.1 ⟨i, by omega⟩
      simp only at this
      rw [this]; exact hS.2.1 _
    have hirr : Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) := by
      rw [hM.ftil_eq]; exact hS.2.2
    obtain ⟨ht, -, -⟩ := hK.2 F hFH P.N P.M hS.1 hc hirr ab.length (fun ν => ab.get ν)
      (fun ν => hab _ (List.get_mem ab ν))
    rw [hd] at ht
    refine (Comp.tb_charge _ _ _).mono ?_ fun _ _ => trivial
    simpa using ht

/-! ### The pairs of `Γ̃_{x,ι}` come from the accepted trees -/

/-- The number of pairs carried by the trees of an accepted record (the root pair and the node
pairs of each tree). -/
def recCount (y : ℕ × Acc) : ℕ := (y.2.2.1.2.map fun t => t.2.nodes.length + 1).sum

omit σ in
theorem rsOf_sublist (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) :
    (rsOf L x).Sublist (L.map Prod.snd) := by
  classical
  unfold rsOf
  have : L.map Prod.snd = (List.finRange L.length).map fun r => (L[r]).2 := by
    conv_lhs => rw [← List.map_getElem_finRange L]
    rw [List.map_map]; rfl
  rw [this]
  exact (List.filter_sublist).map _

omit σ in
theorem accList_snd (acc : List (ℕ × Acc)) :
    (accList (P := P) acc).map Prod.snd = acc.map fun y => accRel y.2 := by
  simp [accList, List.map_map, Function.comp_def]

theorem sideList_length_le (y : ℕ × Acc) (ι : Side) :
    (sideList (accRel y.2) ι).length ≤ recCount y := by
  unfold sideList accRel relOf recCount
  simp only [List.length_flatMap, List.map_map]
  apply List.sum_le_sum
  intro t _
  simp only [Function.comp_apply, List.length_append, List.length_map, treeRel]
  split <;> simp [Nat.add_comm]

omit σ in
theorem pairs_length_le (acc : List (ℕ × Acc)) (ι : Side)
    (x : Fin (accList (P := P) acc).length → ZMod 2) :
    (pairs (rsOf (accList (P := P) acc) x) ι).length ≤ (acc.map recCount).sum := by
  unfold pairs
  rw [List.length_map, List.length_flatMap]
  calc ((rsOf (accList (P := P) acc) x).map fun r => (sideList r ι).length).sum
      ≤ (((accList (P := P) acc).map Prod.snd).map fun r => (sideList r ι).length).sum :=
        ((rsOf_sublist _ x).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = (acc.map fun y => (sideList (accRel y.2) ι).length).sum := by
        rw [accList_snd, List.map_map]; rfl
    _ ≤ (acc.map recCount).sum := List.sum_le_sum fun y _ => sideList_length_le y ι

omit σ in
theorem pairs_mem (acc : List (ℕ × Acc)) (ι : Side)
    (x : Fin (accList (P := P) acc).length → ZMod 2) {w : ℤ × ℤ}
    (hw : w ∈ pairs (rsOf (accList (P := P) acc) x) ι) :
    ∃ y ∈ acc, ∃ t ∈ y.2.2.1.2, w ∈ DescCtx.treePairs t.2 := by
  unfold pairs at hw
  obtain ⟨⟨w', s⟩, hmem, rfl⟩ := List.mem_map.1 hw
  obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.1 hmem
  have hr' := (rsOf_sublist _ x).subset hr
  rw [accList_snd] at hr'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr'
  refine ⟨y, hy, ?_⟩
  unfold sideList accRel relOf at hrs
  obtain ⟨⟨q, d⟩, hqd, hmem2⟩ := List.mem_flatMap.1 hrs
  obtain ⟨⟨q', t⟩, ht, he⟩ := List.mem_map.1 hqd
  cases he
  refine ⟨(q', t), ht, ?_⟩
  simp only [treeRel] at hmem2
  rcases List.mem_append.1 hmem2 with h | h
  · split at h
    · rcases List.mem_singleton.1 h with h
      cases h; exact List.mem_cons_self
    · simp at h
  · obtain ⟨nd, hnd, he⟩ := List.mem_map.1 h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    cases he
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨n, hn, rfl⟩)

/-! ### Expected time of Steps 4–5 -/

/-- The hypotheses `lemma52_spec` gives, for a fixed constant `K`. -/
def L52 (K : ℝ) : Prop := 1 ≤ K ∧ ∀ (F : FormField), F.Hyp → ∀ (N M : ℕ), 1 ≤ M →
    (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) → Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    ((sqTime F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 3 * (FormField.Bbit F.d M N m : ℝ) ^ 2 + K) ∧
      ((sqSpace F N M m ab : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 2 * (FormField.Bbit F.d M N m : ℝ) + K) ∧
      ∀ β, sqAlg F N M m ab = some β →
        β.degree < F.d ∧ ∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N m

omit σ in
theorem Bbit_mono (d M N : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) {m m' : ℕ} (h : m ≤ m') :
    FormField.Bbit d M N m ≤ FormField.Bbit d M N m' := by
  unfold FormField.Bbit
  apply Nat.ceil_mono
  have h2N : (1 : ℝ) ≤ logb 2 (2 * N) := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp; linarith
  have h2M : (0 : ℝ) ≤ logb 2 (2 * M) := by
    apply logb_nonneg one_lt_two
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have : (0 : ℝ) ≤ logb 2 (2 * N) + d * logb 2 (2 * M) := by positivity
  nlinarith

theorem tb_withTime {α : Type} (t : ℕ∞) {c : Comp α} (hc : c.Ok) :
    (withTime t c).TB (t : ℝ≥0∞) (fun _ => True) := by
  refine ⟨(ok_withTime t hc).1, Comp.expTime_le_of_time_le fun ω => ?_,
    Comp.aeOut_of_allOut fun _ _ _ => trivial⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hc.2 (evens ω))
  simp [withTime, Comp.seqWith, Comp.time, hp, Comp.pure]

theorem ok_lamCont (lam : Fin 3 → ZMod 2) (rs : List PRel)
    (o₁ : Option ℤ[X]) :
    (sqrtSideC σ .two (pairs rs .two) >>=ᶜ fun o₂ =>
      (match o₁, o₂ with
      | some β₁, some β₂ => Comp.pure (some (lam, (β₁, β₂)))
      | _, _ => Comp.pure none : Comp (Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))))).Ok := by
  refine Comp.ok_bind (ok_sqrtSideC σ _ _) fun o₂ => ?_
  rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;> exact Comp.ok_pure _

/-- One pass of the `λ` loop: at most two invocations of Lemma 5.2. -/
theorem tb_lamPass (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) {e : ℝ≥0∞}
    (h : ∀ ι, (sqrtSideC σ ι (pairs (rsOf L (xvec xs lam)) ι)).TB e (fun _ => True)) :
    (lamPass σ L xs lam st).TB (e + e) (fun _ => True) := by
  rcases st with _ | f
  · refine (h .one).bind (e₂ := e) (fun o₁ => (ok_lamCont σ lam _ o₁).1) fun o₁ _ =>
      ((h .two).bind (e₂ := 0) (R := fun _ => True) (fun o₂ => ?_)
        fun o₂ (_ : True) => ?_).mono (by simp) fun _ _ => trivial
    · rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;> exact Comp.meas_pure _
    · rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;>
        exact Comp.tb_pure (Q := fun _ => True) trivial
  · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial

theorem ok_step45Cont (zs : List ℕ) (acc : List (ℕ × Acc)) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (found : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])))
    (prim : Primitives) :
    (match found with
      | none => Comp.pure .fail
      | some (lam, (β₁, β₂)) => yzC prim σ zs (acc.map Prod.fst) L xs lam β₁ β₂ :
        Comp (DOut Bool)).Ok := by
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.ok_pure _
  · exact ok_withTime _ (ok_yzComp prim σ _ _ _ _ _ _ _)

/-- **Expected time of Steps 4–5** for given per-invocation hypotheses of Lemma 5.2:
`C R³` (Gaussian elimination) `+ 14` invocations of Lemma 5.2 `+ ⌈L_N(1/3, 19)⌉` (`Y, Z, gcd`). -/
theorem tb_step45C_gen (prim : Primitives) {K : ℝ} (hK : L52 K) (D : SetupData P) (zs : List ℕ)
    (acc : List (ℕ × Acc)) (hN : 1 ≤ P.N) (hS : ∀ ι, SideHyp D.1 ι)
    (hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w)
    {mm : ℕ} (hmm : (acc.map recCount).sum ≤ mm) :
    (step45C prim D zs acc).TB
      ((((prim.C * acc.length ^ 3 : ℕ) : ℕ∞) : ℝ≥0∞) +
        (14 * ENNReal.ofReal (K * P.d ^ 3 * (FormField.Bbit P.d P.M P.N mm : ℝ) ^ 2 + K) +
          (((⌈L13 P.N 19⌉₊ : ℕ) : ℕ∞) : ℝ≥0∞)))
      (fun _ => True) := by
  set e := ENNReal.ofReal (K * P.d ^ 3 * (FormField.Bbit P.d P.M P.N mm : ℝ) ^ 2 + K)
  have hside : ∀ (L : List (ZMod P.N × PRel)) (_ : L = accList (P := P) acc)
      (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (ι : Side),
      (sqrtSideC D.1 ι (pairs (rsOf L (xvec xs lam)) ι)).TB e (fun _ => True) := by
    intro L hL xs lam ι
    subst hL
    refine (tb_sqrtSideC D.1 hK (hS ι) _ fun w hw => ?_).mono ?_ fun _ _ => trivial
    · obtain ⟨y, hy, t, ht, hwt⟩ := pairs_mem acc ι _ hw
      exact hpair y hy t ht w hwt
    · apply ENNReal.ofReal_le_ofReal
      have hB := Bbit_mono P.d P.M P.N hN (hS ι).1
        ((pairs_length_le (P := P) acc ι (xvec xs lam)).trans hmm)
      have hB' : (FormField.Bbit P.d P.M P.N (pairs (rsOf (accList acc) (xvec xs lam)) ι).length
          : ℝ) ≤ FormField.Bbit P.d P.M P.N mm := by exact_mod_cast hB
      have h0 : (0 : ℝ) ≤ FormField.Bbit P.d P.M P.N
          (pairs (rsOf (accList acc) (xvec xs lam)) ι).length := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K * P.d ^ 3 := by have := hK.1; positivity
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hB' 2) hK0
      linarith
  have hlen : (accList (P := P) acc).length = acc.length := List.length_map _
  unfold step45C
  refine Comp.TB.bind (Q := (· = Gauss.gaussKernel (storedV acc (D.2.1.1 - 3))))
    (by unfold gaussC; rw [← hlen]; exact Comp.tb_charge _ _ _) (fun ok => ?_) (fun ok hok => ?_)
  · rcases ok with _ | xs
    · exact Comp.meas_pure _
    · exact (Comp.ok_bind (Comp.ok_iterate (ok_lamPass D.1 _ xs) _ _) fun found =>
        ok_step45Cont D.1 zs acc _ xs found prim).1
  rcases ok with _ | xs
  · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
  dsimp only
  have hit := Comp.tb_iterate (fun lam st => (ok_lamPass D.1 _ xs lam st).1) (fun _ => True)
    (fun _ => e + e) (fun lam st _ => tb_lamPass D.1 _ xs lam st (hside _ rfl xs lam))
    lambdas none trivial
  refine (hit.bind (e₂ := (((⌈L13 P.N 19⌉₊ : ℕ) : ℕ∞) : ℝ≥0∞)) (R := fun _ => True)
    (fun found => (ok_step45Cont D.1 zs acc _ xs found prim).1)
    (fun found (_ : True) => ?_)).mono ?_ fun _ _ => trivial
  · rcases found with _ | ⟨lam, β₁, β₂⟩
    · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
    · exact tb_withTime _ (ok_yzComp prim D.1 _ _ _ _ _ _ _)
  · simp only [lambdas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    apply le_of_eq
    ring

/-! ### Numerics (PDF p. 49) -/

/-- The parameter sizes the bounds use, for `P` with `P.Spec` and `LargeN P.N`. -/
theorem param_sizes {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    1 ≤ P.d ∧ (P.d : ℝ) + 1 ≤ log P.N ∧ 1 ≤ P.M ∧ P.M ≤ P.N ∧ (P.r0 : ℝ) ≤ 2 * log P.N ∧
      exp (log (log (P.N : ℝ)) ^ 2) ≤ exp (1e-5 * Lambda13 P.N) ∧ 10 ^ 4 ≤ log (P.N : ℝ) ∧
      10 ^ 4 ≤ Lambda13 (P.N : ℝ) := by
  have hl := Params.latLarge hP hL
  obtain ⟨-, -, hM1⟩ := Params.M_log hP hL
  have hMN := Params.M_add_le_N hP hL
  have hlog := hL.logN
  have hΥ := abs_le.1 hP.Υh_near
  have hU := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlog)
  have hΥ0 : (0 : ℝ) ≤ P.Υh := by linarith [hL.U]
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by exact_mod_cast hΥ0
  obtain ⟨-, hr⟩ := Params.r0_bounds hΥ0'
  have hr' : (P.r0 : ℝ) ≤ 3 * (P.Υh : ℝ) / 2 + 1 := by exact_mod_cast hr
  refine ⟨hl.d1, hl.dlog, by exact_mod_cast hM1, ?_, by linarith [hL.U], ?_, hlog, hL.lam⟩
  · have : (P.M : ℝ) ≤ P.N := by
      have : (0 : ℝ) ≤ P.W := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  · apply exp_le_exp.2
    have h1 := hL.lamloglog
    have h2 := hL.loglog
    nlinarith

/-- `L_N(1/3, a) L_N(1/3, b) = L_N(1/3, a + b)`. -/
theorem L13_mul (x a b : ℝ) : L13 x a * L13 x b = L13 x (a + b) := by
  unfold L13; rw [← exp_add]; ring_nf

theorem logb_two_le {x : ℝ} (hx : 1 ≤ x) : logb 2 x ≤ 2 * log x := by
  have h2 := Real.log_two_gt_d9
  have h0 : 0 ≤ log x := log_nonneg hx
  rw [logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- `B_bit` of Lemma 5.2 for `M_fac = mm` pairs: `≤ 57 ℓ⁴ (R + 1) X` when
`mm ≤ R · 2 r₀ (X + 1)`, `ℓ = ln N`, `X = exp((ln ln N)²)`. -/
theorem Bbit_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {R : ℝ} (hR : 0 ≤ R) {mm : ℕ}
    (hmm : (mm : ℝ) ≤ R * (2 * P.r0 * (exp (log (log (P.N : ℝ)) ^ 2) + 1))) :
    (FormField.Bbit P.d P.M P.N mm : ℝ) ≤
      57 * log (P.N : ℝ) ^ 4 * (R + 1) * exp (log (log (P.N : ℝ)) ^ 2) := by
  obtain ⟨hd1, hdl, hM1, hMN, hr, -, hlog, -⟩ := param_sizes hP hL
  set ℓ := log (P.N : ℝ)
  set X := exp (log (log (P.N : ℝ)) ^ 2)
  have hX : 1 ≤ X := one_le_exp (sq_nonneg _)
  have hN1 : (1 : ℝ) ≤ P.N := by
    have := hP.four_le_N; exact_mod_cast (show 1 ≤ P.N by omega)
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast hd1
  have hM : (1 : ℝ) ≤ P.M := by exact_mod_cast hM1
  have hMN' : (P.M : ℝ) ≤ P.N := by exact_mod_cast hMN
  have hdN : (P.d : ℝ) ≤ P.N := by
    have := add_one_le_exp (log (P.N : ℝ))
    rw [exp_log (by linarith)] at this; linarith
  -- the three logarithms
  have hA : logb 2 (2 * P.d * P.M) ≤ 6 * ℓ := by
    have h := logb_two_le (show (1 : ℝ) ≤ 2 * P.d * P.M by nlinarith)
    have : log (2 * (P.d : ℝ) * P.M) ≤ 3 * ℓ := by
      rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
      have := log_le_log (by linarith) hdN
      have := log_le_log (by linarith) hMN'
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hB : logb 2 (2 * P.N) ≤ 3 * ℓ := by
    have h := logb_two_le (show (1 : ℝ) ≤ 2 * P.N by linarith)
    have : log (2 * (P.N : ℝ)) ≤ ℓ + 1 := by
      rw [log_mul (by norm_num) (by positivity)]; have := Real.log_two_lt_d9; linarith
    linarith
  have hC : logb 2 (2 * P.M) ≤ 3 * ℓ := by
    have h := logb_two_le (show (1 : ℝ) ≤ 2 * P.M by linarith)
    have : log (2 * (P.M : ℝ)) ≤ ℓ + 1 := by
      rw [log_mul (by norm_num) (by positivity)]
      have := log_le_log (by linarith) hMN'
      have := Real.log_two_lt_d9; linarith
    linarith
  have hlb : 0 ≤ logb 2 (2 * P.d * P.M) :=
    logb_nonneg one_lt_two (by nlinarith)
  have hlB : 0 ≤ logb 2 (2 * P.N) := logb_nonneg one_lt_two (by linarith)
  have hlC : 0 ≤ logb 2 (2 * P.M) := logb_nonneg one_lt_two (by linarith)
  have hdl' : (P.d : ℝ) ≤ ℓ := by linarith
  have hmm' : (mm : ℝ) ≤ 8 * ℓ * R * X := by
    have h1 : (P.r0 : ℝ) * (X + 1) ≤ 2 * ℓ * (2 * X) := by
      apply mul_le_mul hr (by linarith) (by linarith) (by linarith)
    nlinarith
  have hx0 : 0 ≤ 4 * (P.d : ℝ) ^ 3 * logb 2 (2 * P.d * P.M) +
      mm * (logb 2 (2 * P.N) + P.d * logb 2 (2 * P.M)) := by positivity
  have hceil := Nat.ceil_lt_add_one hx0
  unfold FormField.Bbit
  have h1 : 4 * (P.d : ℝ) ^ 3 * logb 2 (2 * P.d * P.M) ≤ 24 * ℓ ^ 4 := by
    have : (P.d : ℝ) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by linarith) hdl' 3
    have : (P.d : ℝ) ^ 3 * logb 2 (2 * P.d * P.M) ≤ ℓ ^ 3 * (6 * ℓ) :=
      mul_le_mul this hA hlb (by positivity)
    nlinarith
  have h2 : logb 2 (2 * P.N) + P.d * logb 2 (2 * P.M) ≤ 4 * ℓ ^ 2 := by
    have : (P.d : ℝ) * logb 2 (2 * P.M) ≤ ℓ * (3 * ℓ) := mul_le_mul hdl' hC hlC (by linarith)
    nlinarith
  have h3 : (mm : ℝ) * (logb 2 (2 * P.N) + P.d * logb 2 (2 * P.M)) ≤ 8 * ℓ * R * X * (4 * ℓ ^ 2) :=
    mul_le_mul hmm' h2 (by positivity) (by positivity)
  have hℓ : 1 ≤ ℓ := by linarith
  have h4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have h5 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have h6 : 0 ≤ ℓ ^ 4 * R * X := by positivity
  have h7 : ℓ ^ 3 * R * X ≤ ℓ ^ 4 * R * X := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hR) (by linarith)
  nlinarith

/-- **The time sum of Steps 4–5** (PDF p. 49): `C R³ ≤ C L_N(1/3, 54.3)` (Gaussian
elimination), `14 (K d³ B_bit² + K) ≤ L_N(1/3, 38)` (Lemma 5.2) and `⌈L_N(1/3, 19)⌉`
(`Y, Z, gcd`) add up to `≤ L_N(1/3, 55.05)` for `R ≤ L_N(1/3, 18.1)`. -/
theorem time_numeric (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ (R : ℝ) (mm : ℕ), 0 ≤ R → R ≤ L13 N 18.1 →
    (mm : ℝ) ≤ R * (2 * (Params.stage4 N).r0 * (exp (log (log (N : ℝ)) ^ 2) + 1)) →
    C * R ^ 3 + 14 * (K * (Params.stage4 N).d ^ 3 *
        (FormField.Bbit (Params.stage4 N).d (Params.stage4 N).M N mm : ℝ) ^ 2 + K) +
      (L13 N 19 + 1) ≤ L13 N 55.05 := by
  filter_upwards [eventually_LargeN, Filter.eventually_gt_atTop Nalg,
    polylog_le_L13 (C + 14 * 13000 * K + 2) 11 (show (0 : ℝ) < 0.74 by norm_num)]
    with N hL hN hpoly R mm hR0 hR hmm
  set P := Params.stage4 N
  have hP : P.Spec := Params.stage4_spec N hN
  have hPN : P.N = N := rfl
  obtain ⟨-, hdl, -, -, -, hX, hlog, hlam⟩ := param_sizes hP hL
  rw [hPN] at hdl hX hlog hlam
  have hB := Bbit_le hP hL hR0 (mm := mm) (by rw [hPN]; exact hmm)
  rw [hPN] at hB
  clear_value P
  clear hN hP hL hmm
  set ℓ := log (N : ℝ)
  set X := exp (log (log (N : ℝ)) ^ 2)
  set Λ := Lambda13 (N : ℝ)
  have hΛ : 0 ≤ Λ := by linarith
  have hℓ : 1 ≤ ℓ := by linarith
  have hd : (P.d : ℝ) ≤ ℓ := by linarith
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := one_le_exp (sq_nonneg _)
  have hL1 : 1 ≤ L13 N 18.1 := one_le_exp (by positivity)
  set A := L13 N 18.1
  -- `B_bit ≤ 114 ℓ⁴ A X`
  have hB2 : (FormField.Bbit P.d P.M N mm : ℝ) ≤ 114 * ℓ ^ 4 * A * X := by
    have : R + 1 ≤ 2 * A := by linarith
    have h0 : 0 ≤ 57 * ℓ ^ 4 := by positivity
    calc _ ≤ 57 * ℓ ^ 4 * (R + 1) * X := hB
      _ ≤ 57 * ℓ ^ 4 * (2 * A) * X := by gcongr
      _ = _ := by ring
  have hBn : (0 : ℝ) ≤ FormField.Bbit P.d P.M N mm := Nat.cast_nonneg _
  -- the Lemma 5.2 part: `≤ 13000 K ℓ^11 A² X²`
  have h52 : K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K ≤
      13000 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
    have h1 : (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 ≤ (114 * ℓ ^ 4 * A * X) ^ 2 :=
      pow_le_pow_left₀ hBn hB2 2
    have h2 : (P.d : ℝ) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ hd0 hd 3
    have h3 : K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 ≤
        K * ℓ ^ 3 * (114 * ℓ ^ 4 * A * X) ^ 2 := by gcongr
    have h4 : 1 ≤ ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hX1))
    have : K * ℓ ^ 3 * (114 * ℓ ^ 4 * A * X) ^ 2 = 12996 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
      ring
    nlinarith
  -- every term is `≤ (const) ℓ^11 · L_N(1/3, 54.31)`
  set L5 := L13 N 54.31
  have hXL : X ^ 2 ≤ L13 N 0.01 := by
    calc X ^ 2 ≤ exp (1e-5 * Λ) ^ 2 := pow_le_pow_left₀ (by linarith) hX 2
      _ = exp (2e-5 * Λ) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ L13 N 0.01 := exp_le_exp.2 (by nlinarith)
  have hA2 : A ^ 2 * X ^ 2 ≤ L5 := by
    have : A ^ 2 = L13 N 36.2 := by rw [sq, L13_mul]; norm_num
    rw [this]
    calc L13 N 36.2 * X ^ 2 ≤ L13 N 36.2 * L13 N 0.01 :=
          mul_le_mul_of_nonneg_left hXL (L13_pos _ _).le
      _ = L13 N 36.21 := by rw [L13_mul]; norm_num
      _ ≤ L5 := L13_mono_arg hΛ (by norm_num)
  have hR3 : R ^ 3 ≤ L5 := by
    calc R ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hR0 hR 3
      _ = L13 N 54.3 := by
        rw [pow_succ, sq, L13_mul, L13_mul]; norm_num
      _ ≤ L5 := L13_mono_arg hΛ (by norm_num)
  have h19 : L13 N 19 + 1 ≤ 2 * L5 := by
    have : L13 N 19 ≤ L5 := L13_mono_arg hΛ (by norm_num)
    have : 1 ≤ L5 := one_le_exp (by positivity)
    linarith
  have hℓ11 : 1 ≤ ℓ ^ 11 := one_le_pow₀ hℓ
  have hL50 : 0 ≤ L5 := (L13_pos _ _).le
  have hsum : C * R ^ 3 + 14 * (K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K) +
      (L13 N 19 + 1) ≤ (C + 14 * 13000 * K + 2) * ℓ ^ 11 * L5 := by
    have e1 : C * R ^ 3 ≤ C * ℓ ^ 11 * L5 := by
      have : R ^ 3 ≤ ℓ ^ 11 * L5 := by nlinarith
      calc C * R ^ 3 ≤ C * (ℓ ^ 11 * L5) := mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
    have e2 : 13000 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) ≤ 13000 * K * ℓ ^ 11 * L5 :=
      mul_le_mul_of_nonneg_left hA2 (by positivity)
    have e3 : 2 * L5 ≤ 2 * ℓ ^ 11 * L5 := by nlinarith
    nlinarith
  have hpoly' : (C + 14 * 13000 * K + 2) * ℓ ^ 11 ≤ exp (0.74 * Λ) := by
    have h1 : ℓ ^ 11 ≤ (ℓ + 1) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    have : 0 ≤ C + 14 * 13000 * K + 2 := by positivity
    calc (C + 14 * 13000 * K + 2) * ℓ ^ 11 ≤ (C + 14 * 13000 * K + 2) * (ℓ + 1) ^ 11 :=
          mul_le_mul_of_nonneg_left h1 this
      _ ≤ _ := hpoly
  calc _ ≤ (C + 14 * 13000 * K + 2) * ℓ ^ 11 * L5 := hsum
    _ ≤ exp (0.74 * Λ) * L5 := mul_le_mul_of_nonneg_right hpoly' hL50
    _ = L13 N 55.05 := by
      show exp (0.74 * Λ) * exp (54.31 * Λ) = exp (55.05 * Λ)
      rw [← exp_add]; ring_nf

/-! ### Steps 1–3's facts give Lemma 5.2's hypotheses and the pair count -/

/-- **Lemma 5.2's hypotheses on both sides** (PDF p. 43, from Lemma 4.2(1), PDF p. 29): for
`c̃⁽ι⁾ ∈ L̃_N ∩ B̃` and the context hypotheses (`h₀` irreducible), `M ≥ 1`, `|c_i| ≤ 2M`
(`step_6_3_form_bounds`) and `f̃_ι ≡ h₀ (mod 3)` irreducible. -/
theorem sideHyp_of : ∃ N₀ : ℕ, ∀ P : Params, P.Spec → N₀ ≤ P.N → LargeN P.N →
    ∀ σ : Setup P, σ.C.Hyp → σ.c₁ ∈ σ.C.LNBt → σ.c₂ ∈ σ.C.LNBt → ∀ ι, SideHyp σ ι := by
  obtain ⟨N₀, h⟩ := step_6_3_form_bounds
  refine ⟨N₀, fun P hP hN hL σ hH h₁ h₂ ι => ⟨(param_sizes hP hL).2.2.1, ?_, ?_⟩⟩
  · have hc : σ.X.vec ι ∈ σ.C.LNBt := by cases ι <;> assumption
    exact h P hP hN σ.C σ.hP hH _ hc
  · rw [(PolyCtx.ftil_map_three σ.C (σ.X.vec ι)).trans (σ.C.fX_map_three (σ.X.vec ι))]
    exact hH.2.2.2

omit σ in
/-- The pair count: `∑_m (pairs of record m) ≤ R · 2 r₀ (exp((ln ln N)²) + 1)`. -/
theorem recCount_sum_le (acc : List (ℕ × Acc)) (r : ℕ) (X : ℝ)
    (h : ∀ y ∈ acc, y.2.2.1.2.length = 2 * r ∧ ∀ t ∈ y.2.2.1.2, (t.2.nodes.length : ℝ) ≤ X) :
    (((acc.map recCount).sum : ℕ) : ℝ) ≤ acc.length * (2 * r * (X + 1)) := by
  rw [Nat.cast_list_sum, List.map_map]
  have : ∀ y ∈ acc, ((Nat.cast ∘ recCount) y : ℝ) ≤ 2 * r * (X + 1) := by
    intro y hy
    obtain ⟨hl, hn⟩ := h y hy
    simp only [Function.comp_apply, recCount, Nat.cast_list_sum, List.map_map]
    have := List.sum_le_length_nsmul ((y.2.2.1.2).map (Nat.cast ∘ fun t : ℕ × TreeOut =>
      t.2.nodes.length + 1)) (X + 1) (fun z hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        linarith [hn t ht])
    rw [List.length_map, hl, nsmul_eq_mul] at this
    push_cast at this ⊢
    exact this
  have := List.sum_le_length_nsmul (acc.map (Nat.cast ∘ recCount)) (2 * r * (X + 1))
    (fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact this y hy)
  rw [List.length_map, nsmul_eq_mul] at this
  exact this

/-- **Expected time of Steps 4–5** (PDF p. 49): "Gaussian elimination takes `O(R_tot³) ≤
L_N(1/3, 55)`, at most 14 invocations of Lemma 5.2 take `≤ L_N(1/3, 38)`, and evaluating `Y, Z,
gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`"; together `≤ L_N(1/3, 55.05)`. -/
theorem step45C_tb (prim : Primitives) : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (D : SetupData (Params.stage4 N)) (zs : List ℕ) (acc : List (ℕ × Acc)), Step45Hyp D zs acc →
    (PhaseC.step45C prim D zs acc).TB (ENNReal.ofReal (L13 N 55.05)) (fun _ => True) := by
  obtain ⟨K, hK⟩ := lemma52_spec
  obtain ⟨N₀, hside⟩ := sideHyp_of
  obtain ⟨N₂, hnum⟩ := Filter.eventually_atTop.1
    ((time_numeric K prim.C (by linarith [hK.1]) (Nat.cast_nonneg _)).and eventually_LargeN)
  refine ⟨max N₀ N₂, fun N hN hSS D zs acc hH => ?_⟩
  have hP : (Params.stage4 N).Spec := Params.stage4_spec N hSS.1
  obtain ⟨hnum', hL⟩ := hnum N (le_of_max_le_right hN)
  have hXN : D.1.X.C.N = N := by show D.1.C.P.N = N; rw [D.1.hP]; rfl
  have hS := hside _ hP (le_of_max_le_left hN) hL D.1 hH.ctx hH.lnb₁ hH.lnb₂
  have hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2,
      PairOK (Params.stage4 N).N w := by
    intro y hy t ht w hw
    have := ((hH.trees y hy).2 t ht).2 w hw
    rw [hXN] at this
    exact this
  have hcnt := recCount_sum_le acc (Params.stage4 N).r0 (exp (log (log (N : ℝ)) ^ 2))
    (fun y hy => ⟨(hH.trees y hy).1, fun t ht => by
      have := ((hH.trees y hy).2 t ht).1.1
      rw [hXN] at this; exact this⟩)
  have hN1 : 1 ≤ (Params.stage4 N).N := by have := hP.four_le_N; omega
  have hR : (acc.length : ℝ) ≤ L13 N 18.1 :=
    le_trans (by exact_mod_cast hH.len) hH.rtot
  refine (tb_step45C_gen prim ⟨hK.1, hK.2⟩ D zs acc hN1 hS hpair le_rfl).mono ?_
    fun _ _ => trivial
  have key := hnum' acc.length (acc.map recCount).sum (Nat.cast_nonneg _) hR hcnt
  set x := K * ((Params.stage4 N).d : ℝ) ^ 3 *
    (FormField.Bbit (Params.stage4 N).d (Params.stage4 N).M N (acc.map recCount).sum : ℝ) ^ 2 + K
  have hx0 : 0 ≤ x := by have := hK.1; positivity
  have hceil : ((⌈L13 N 19⌉₊ : ℕ) : ℝ) ≤ L13 N 19 + 1 :=
    (Nat.ceil_lt_add_one (L13_pos _ _).le).le
  simp only [ENat.toENNReal_coe]
  rw [show (Params.stage4 N).N = N from rfl]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (⌈L13 N 19⌉₊),
    show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  show (prim.C : ℝ) * (acc.length : ℝ) ^ 3 + (14 * x + (⌈L13 N 19⌉₊ : ℝ)) ≤ L13 N 55.05
  linarith

end PhaseC

end IntegerFactorization
