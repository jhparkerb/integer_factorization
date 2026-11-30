import IntegerFactorization.Sec6.PhaseC
import IntegerFactorization.Sec6.DescentCostC
import IntegerFactorization.Sec6.LapSamplerCost

/-!
# Steps 4–5 of the outer phase: expected time and worst-case space (PDF pp. 46–49)

Step 4 of the proof of Theorem 1.1 (PDF p. 49): "*Steps 4 and 5:* Gaussian elimination takes
`O(R_tot³) ≤ L_N(1/3, 55)`, at most 14 invocations of Lemma 5.2 take `≤ L_N(1/3, 38)`, and
evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`." Step 2 (PDF p. 47): "Step 4 performs
Gaussian elimination in `O(R_tot²) ≤ L_N(1/3, 37)` space and calls Lemma 5.2 … in space
`≤ L_N(1/3, 19)`." Lemma 5.2 (PDF p. 43): "`O(d³ B_bit²)` bit operations and `O(d² B_bit)`
space".

* `step45C_tb`: expected time `≤ L_N(1/3, 55.05)` under `Step45Hyp` (almost-sure facts);
* `step45C_sb`: space `≤ L_N(1/3, 37.3)` on every coin sequence under `Step45HypAll`.

Lemma 5.2's cost enters only through `SqrtCostBound prim K` (from `exists_sqrtCostBound`, via
`Primitives.detB_sqrtC`), used in `tb_sqrtSideC` and `sb_sqrtSideC`. The space of `yzC` is that
of its §2.1 primitives (`yzComp`, costs.md §B row `yzC`): every integer formed is below `2^E`,
so each primitive call costs `≤ C E`; the held lists of residues add `(length)(lg N + 1)` bits.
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

/-- What Steps 4–5 use of **Lemma 5.2** (PDF p. 43: "`O(d³ B_bit²)` bit operations and
`O(d² B_bit)` space"), for a constant `K ≥ 1`: under its hypotheses, the one cost of
`sqrtChargeC` has time `≤ K d³ B_bit² + K` and space `≤ K d² B_bit + K`, and a returned `β̂`
has `deg β̂ < d` and `|β̂_j| ≤ 2^{B_bit}`. This is the one place the cost of Lemma 5.2 enters. -/
def SqrtCostBound (prim : Primitives) (K : ℝ) : Prop := 1 ≤ K ∧ ∀ (F : FormField), F.Hyp →
    ∀ (N M : ℕ), 1 ≤ M →
    (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    ((sqrtCost prim F N M m ab).time : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 3 * (FormField.Bbit F.d M N m : ℝ) ^ 2 + K) ∧
      ((sqrtCost prim F N M m ab).space : ℝ≥0∞) ≤
        ENNReal.ofReal (K * F.d ^ 2 * (FormField.Bbit F.d M N m : ℝ) + K) ∧
      ∀ β, Primitives.sqrtCV F N M m ab = some β →
        β.degree < F.d ∧ ∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N m

/-- **Lemma 5.2's cost** (`Primitives.detB_sqrtC`, Sec6/Lemma52Main.lean): on every coin sequence
`prim.sqrtC` (`= sqrtChargeC`, `sqrtChargeC_eq`) runs in time
`≤ sqrtTimeConst d³ B² + sqrtTimeConst` and space
`≤ sqrtSpaceConst d² B + sqrtSpaceConst`; `K = sqrtTimeConst + sqrtSpaceConst + 1`. -/
theorem exists_sqrtCostBound (prim : Primitives) : ∃ K : ℝ, SqrtCostBound prim K := by
  refine ⟨((prim.sqrtTimeConst + prim.sqrtSpaceConst + 1 : ℕ) : ℝ),
      by exact_mod_cast Nat.le_add_left 1 _,
    fun F hF N M hM hc m ab hab => ?_⟩
  have hab' : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N :=
    fun ν => ⟨(hab ν).1, (hab ν).2.1, (hab ν).2.2.1, (hab ν).2.2.2.1⟩
  have hdb := prim.detB_sqrtC F hF N M hM hc m ab hab'
  set B := FormField.Bbit F.d M N m
  have hcomp := sqrtChargeC_eq prim F N M m ab
  have hc0 : ∀ ω, sqrtChargeC prim F N M m ab ω =
      some (Primitives.sqrtCV F N M m ab, sqrtCost prim F N M m ab) := fun _ => rfl
  have ht := hdb.time (fun _ => false)
  have hs := hdb.space (fun _ => false)
  rw [← hcomp] at ht hs
  simp only [Comp.time, Comp.space, hc0, Option.elim_some] at ht hs
  have hK1 : (prim.sqrtTimeConst : ℝ) ≤ ((prim.sqrtTimeConst + prim.sqrtSpaceConst + 1 : ℕ) : ℝ) :=
      by
    push_cast; linarith [(Nat.cast_nonneg prim.sqrtSpaceConst : (0 : ℝ) ≤ _)]
  have hK2 : (prim.sqrtSpaceConst : ℝ) ≤ ((prim.sqrtTimeConst + prim.sqrtSpaceConst + 1 : ℕ) : ℝ) :=
      by
    push_cast; linarith [(Nat.cast_nonneg prim.sqrtTimeConst : (0 : ℝ) ≤ _)]
  refine ⟨?_, ?_, fun β hβ => ?_⟩
  · refine (ENat.toENNReal_le.2 ht).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have : (0 : ℝ) ≤ (F.d : ℝ) ^ 3 * (B : ℝ) ^ 2 := by positivity
    nlinarith
  · refine (ENat.toENNReal_le.2 hs).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have : (0 : ℝ) ≤ (F.d : ℝ) ^ 2 * (B : ℝ) := by positivity
    nlinarith
  · -- the value `sqrtV f̃ Γ̃ B` has `deg < d` and `|β̂_j| ≤ 2^B` by its final test (PDF p. 44)
    rw [Primitives.sqrtCV_eq F hF N M hM m ab (Primitives.pairs_N hab')] at hβ
    obtain ⟨-, hd, hb⟩ := HenselSqrt.sqrtV_some F.ftil_monic hβ
    exact ⟨F.natDegree_ftil ▸ hd, hb⟩

/-- The form field Lemma 5.2 runs on (`formOf`) satisfies `F.Hyp` and matches `c̃⁽ι⁾`. -/
theorem formOf_spec {P : Params} {σ : Setup P} {ι : Side} {F : FormField}
    (h : formOf σ ι = some F) : F.Hyp ∧ Matches σ.C (σ.X.vec ι) F := by
  classical
  unfold formOf at h
  split_ifs at h with hex
  · cases h; exact hex.choose_spec

/-- Lemma 5.2's hypotheses on side `ι` other than the form field (PDF p. 43). -/
def SideHyp {P : Params} (σ : Setup P) (ι : Side) : Prop :=
  1 ≤ P.M ∧ ∀ i, |σ.C.coeff (σ.X.vec ι) i| ≤ 2 * (P.M : ℤ)

variable {P : Params} (σ : Setup P)

theorem formOf_d {ι : Side} {F : FormField} (h : formOf σ ι = some F) : F.d = P.d := by
  rw [(formOf_spec h).2.1]; exact congrArg Params.d σ.hP

/-- **Time of one Lemma 5.2 invocation** (`sqrtSideC`), on primitive pairs in `[1, N]²`. -/
theorem tb_sqrtSideC (prim : Primitives) {K : ℝ} (hK : SqrtCostBound prim K)
    {ι : Side} (hS : SideHyp σ ι) (ab : List (ℤ × ℤ)) (hab : ∀ w ∈ ab, PairOK P.N w) :
    (sqrtSideC prim σ ι ab).TB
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
      rw [this]; exact hS.2 _
    obtain ⟨ht, -, -⟩ := hK.2 F hFH P.N P.M hS.1 hc ab.length (fun ν => ab.get ν)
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

theorem ok_lamCont (prim : Primitives) (lam : Fin 3 → ZMod 2) (rs : List PRel)
    (o₁ : Option ℤ[X]) :
    (sqrtSideC prim σ .two (pairs rs .two) >>=ᶜ fun o₂ =>
      (match o₁, o₂ with
      | some β₁, some β₂ => Comp.pure (some (lam, (β₁, β₂)))
      | _, _ => Comp.pure none : Comp (Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))))).Ok := by
  refine Comp.ok_bind (ok_sqrtSideC prim σ _ _) fun o₂ => ?_
  rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;> exact Comp.ok_pure _

/-- One pass of the `λ` loop: at most two invocations of Lemma 5.2. -/
theorem tb_lamPass (prim : Primitives) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) {e : ℝ≥0∞}
    (h : ∀ ι, (sqrtSideC prim σ ι (pairs (rsOf L (xvec xs lam)) ι)).TB e (fun _ => True)) :
    (lamPass prim σ L xs lam st).TB (e + e) (fun _ => True) := by
  rcases st with _ | f
  · refine (h .one).bind (e₂ := e) (fun o₁ => (ok_lamCont σ prim lam _ o₁).1) fun o₁ _ =>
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
theorem tb_step45C_gen (prim : Primitives) {K : ℝ} (hK : SqrtCostBound prim K) (D : SetupData P)
    (zs : List ℕ)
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
      (sqrtSideC prim D.1 ι (pairs (rsOf L (xvec xs lam)) ι)).TB e (fun _ => True) := by
    intro L hL xs lam ι
    subst hL
    refine (tb_sqrtSideC D.1 prim hK (hS ι) _ fun w hw => ?_).mono ?_ fun _ _ => trivial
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
    · exact (Comp.ok_bind (Comp.ok_iterate (ok_lamPass prim D.1 _ xs) _ _) fun found =>
        ok_step45Cont D.1 zs acc _ xs found prim).1
  rcases ok with _ | xs
  · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
  dsimp only
  have hit := Comp.tb_iterate (fun lam st => (ok_lamPass prim D.1 _ xs lam st).1) (fun _ => True)
    (fun _ => e + e) (fun lam st _ => tb_lamPass D.1 prim _ xs lam st (hside _ rfl xs lam))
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
    (mm : ℝ) ≤ R * (2 * (Params.ofN N).r0 * (exp (log (log (N : ℝ)) ^ 2) + 1)) →
    C * R ^ 3 + 14 * (K * (Params.ofN N).d ^ 3 *
        (FormField.Bbit (Params.ofN N).d (Params.ofN N).M N mm : ℝ) ^ 2 + K) +
      (L13 N 19 + 1) ≤ L13 N 55.05 := by
  filter_upwards [eventually_LargeN, Filter.eventually_gt_atTop Nalg,
    polylog_le_L13 (C + 14 * 13000 * K + 2) 11 (show (0 : ℝ) < 0.74 by norm_num)]
    with N hL hN hpoly R mm hR0 hR hmm
  set P := Params.ofN N
  have hP : P.Spec := Params.ofN_spec N hN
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

/-- **Lemma 5.2's hypotheses on both sides** used for its cost (PDF p. 43, from Lemma 4.2(1),
PDF p. 29): for `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` and the context hypotheses, `M ≥ 1` and `|c_i| ≤ 2M`
(`abs_coeff_le_two_M`). (The cost and the bounds on the output need no irreducibility mod 3,
`Primitives.detB_sqrtC`, `HenselSqrt.sqrtV_some`.) -/
theorem sideHyp_of : ∃ N₀ : ℕ, ∀ P : Params, P.Spec → N₀ ≤ P.N → LargeN P.N →
    ∀ σ : Setup P, σ.C.Hyp → σ.c₁ ∈ σ.C.LNBt → σ.c₂ ∈ σ.C.LNBt → ∀ ι, SideHyp σ ι := by
  obtain ⟨N₀, h⟩ := abs_coeff_le_two_M
  refine ⟨N₀, fun P hP hN hL σ hH h₁ h₂ ι => ⟨(param_sizes hP hL).2.2.1, ?_⟩⟩
  have hc : σ.X.vec ι ∈ σ.C.LNBt := by cases ι <;> assumption
  exact h P hP hN σ.C σ.hP hH _ hc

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
    ∀ (D : SetupData (Params.ofN N)) (zs : List ℕ) (acc : List (ℕ × Acc)), Step45Hyp D zs acc →
    (PhaseC.step45C prim D zs acc).TB (ENNReal.ofReal (L13 N 55.05)) (fun _ => True) := by
  obtain ⟨K, hK⟩ := exists_sqrtCostBound prim
  obtain ⟨N₀, hside⟩ := sideHyp_of
  obtain ⟨N₂, hnum⟩ := Filter.eventually_atTop.1
    ((time_numeric K prim.C (by linarith [hK.1]) (Nat.cast_nonneg _)).and eventually_LargeN)
  refine ⟨max N₀ N₂, fun N hN hSS D zs acc hH => ?_⟩
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  obtain ⟨hnum', hL⟩ := hnum N (le_of_max_le_right hN)
  have hXN : D.1.X.C.N = N := by show D.1.C.P.N = N; rw [D.1.hP]; rfl
  have hS := hside _ hP (le_of_max_le_left hN) hL D.1 hH.ctx hH.lnb₁ hH.lnb₂
  have hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2,
      PairOK (Params.ofN N).N w := by
    intro y hy t ht w hw
    have := ((hH.trees y hy).2 t ht).2 w hw
    rw [hXN] at this
    exact this
  have hcnt := recCount_sum_le acc (Params.ofN N).r0 (exp (log (log (N : ℝ)) ^ 2))
    (fun y hy => ⟨(hH.trees y hy).1, fun t ht => by
      have := ((hH.trees y hy).2 t ht).1.1
      rw [hXN] at this; exact this⟩)
  have hN1 : 1 ≤ (Params.ofN N).N := by have := hP.four_le_N; omega
  have hR : (acc.length : ℝ) ≤ L13 N 18.1 :=
    le_trans (by exact_mod_cast hH.len) hH.rtot
  refine (tb_step45C_gen prim ⟨hK.1, hK.2⟩ D zs acc hN1 hS hpair le_rfl).mono ?_
    fun _ _ => trivial
  have key := hnum' acc.length (acc.map recCount).sum (Nat.cast_nonneg _) hR hcnt
  set x := K * ((Params.ofN N).d : ℝ) ^ 3 *
    (FormField.Bbit (Params.ofN N).d (Params.ofN N).M N (acc.map recCount).sum : ℝ) ^ 2 + K
  have hx0 : 0 ≤ x := by have := hK.1; positivity
  have hceil : ((⌈L13 N 19⌉₊ : ℕ) : ℝ) ≤ L13 N 19 + 1 :=
    (Nat.ceil_lt_add_one (L13_pos _ _).le).le
  simp only [ENat.toENNReal_coe]
  rw [show (Params.ofN N).N = N from rfl]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (⌈L13 N 19⌉₊),
    show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  show (prim.C : ℝ) * (acc.length : ℝ) ^ 3 + (14 * x + (⌈L13 N 19⌉₊ : ℝ)) ≤ L13 N 55.05
  linarith

/-! ### Space: general rules -/

section SpaceRules

open LapCost

variable {α β γ τ : Type}

/-- `SB.bind` with natural-number bounds: the first part's space, plus the held value's bits,
plus the continuation's space. -/
theorem sb_bindN [Sized α] {c : Comp α} {f : α → Comp β} {s₁ b s₂ : ℕ} {Q : α → Prop}
    {R : β → Prop} (hc : c.SB s₁ Q) (hb : ∀ x, Q x → Sized.bits x ≤ b)
    (hf : ∀ x, Q x → (f x).SB s₂ R) : (c >>=ᶜ f).SB ((s₁ + (b + s₂) : ℕ) : ℕ∞) R :=
  hc.bind (by exact_mod_cast Nat.le_add_right _ _) fun x hx => ⟨s₂, by
    have := hb x hx
    exact_mod_cast (show Sized.bits x + s₂ ≤ s₁ + (b + s₂) by omega), hf x hx⟩

/-- `sb_bindN` within a budget `S`: the continuation gets what is left. -/
theorem sb_bindT [Sized α] {c : Comp α} {f : α → Comp β} {S s₁ b : ℕ} {Q : α → Prop}
    {R : β → Prop} (hc : c.SB s₁ Q) (hb : ∀ x, Q x → Sized.bits x ≤ b) (hle : s₁ + b ≤ S)
    (hf : ∀ x, Q x → (f x).SB (S - (s₁ + b) : ℕ) R) : (c >>=ᶜ f).SB (S : ℕ∞) R := by
  have := sb_bindN hc hb hf
  rwa [show s₁ + (b + (S - (s₁ + b))) = S by omega] at this

theorem sb_mono {c : Comp α} {s s' : ℕ} {Q Q' : α → Prop} (h : c.SB s Q) (hs : s ≤ s')
    (hQ : ∀ x, Q x → Q' x) : c.SB s' Q' := h.mono (by exact_mod_cast hs) hQ

theorem DetB_sb {c : Comp α} {v : α} {t s : ℕ} (h : Comp.DetB c v t s) :
    c.SB s (· = v) := fun ω => by
  obtain ⟨q, hq, -, hs⟩ := h.eq_some ω
  exact ⟨v, q, hq, rfl, by exact_mod_cast hs⟩

theorem sb_withTime {c : Comp α} {s : ℕ∞} {Q : α → Prop} (t : ℕ∞) (hc : c.SB s Q) :
    (withTime t c).SB s Q := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := hc (evens ω)
  exact ⟨x, ⟨t, k.space⟩, by simp [withTime, Comp.seqWith, h1, Comp.pure], h2, h3⟩

/-- **The overwrite loop with an invariant on the remaining list.** -/
theorem sb_iterate_rem [Sized τ] {step : γ → τ → Comp τ} (I : List γ → τ → Prop) (S : ℕ)
    (h : ∀ x xs s, I (x :: xs) s → ∃ sp : ℕ, Sized.bits s + sp ≤ S ∧ (step x s).SB sp (I xs)) :
    ∀ (xs : List γ) (s : τ), I xs s → (Comp.iterate step xs s).SB S (I [])
  | [], s, hI => by rw [Comp.iterate_nil]; exact (Comp.sb_pure hI).mono zero_le fun _ h => h
  | x :: xs, s, hI => fun ω => by
    obtain ⟨sp, hsp, hb⟩ := h x xs s hI
    obtain ⟨s', c, h1, h2, h3⟩ := hb (evens ω)
    obtain ⟨s'', c', g1, g2, g3⟩ := sb_iterate_rem I S h xs s' h2 (odds ω)
    refine ⟨s'', Comp.overCost s s' c c', ?_, g2, ?_⟩
    · simp [Comp.iterate_cons, Comp.seqWith_eq, Comp.seqRest, h1, g1]
    · exact max_le ((add_le_add le_rfl h3).trans (by exact_mod_cast hsp)) g3

/-- **The overwrite loop with an indexed invariant** (`I k` after `k` passes). -/
theorem sb_iterate_idx [Sized τ] {step : γ → τ → Comp τ} (I : ℕ → τ → Prop) (Px : γ → Prop)
    (K S : ℕ) (h : ∀ k x s, k < K → Px x → I k s →
      ∃ sp : ℕ, Sized.bits s + sp ≤ S ∧ (step x s).SB sp (I (k + 1))) :
    ∀ (xs : List γ) (k : ℕ) (s : τ), (∀ x ∈ xs, Px x) → k + xs.length ≤ K → I k s →
      (Comp.iterate step xs s).SB S (I (k + xs.length))
  | [], k, s, _, _, hI => by
    rw [Comp.iterate_nil]; exact (Comp.sb_pure hI).mono zero_le fun _ h => h
  | x :: xs, k, s, hx, hk, hI => fun ω => by
    simp only [List.length_cons] at hk
    obtain ⟨sp, hsp, hb⟩ := h k x s (by omega) (hx x List.mem_cons_self) hI
    obtain ⟨s', c, h1, h2, h3⟩ := hb (evens ω)
    obtain ⟨s'', c', g1, g2, g3⟩ := sb_iterate_idx I Px K S h xs (k + 1) s'
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by omega) h2 (odds ω)
    refine ⟨s'', Comp.overCost s s' c c', ?_, ?_, ?_⟩
    · simp [Comp.iterate_cons, Comp.seqWith_eq, Comp.seqRest, h1, g1]
    · rw [List.length_cons, show k + (xs.length + 1) = k + 1 + xs.length by omega]; exact g2
    · exact max_le ((add_le_add le_rfl h3).trans (by exact_mod_cast hsp)) g3

/-- **`[f x | x ∈ l]`** (`listC`): the list built so far is the overwritten state. -/
theorem sb_listC [Sized β] {f : γ → Comp β} {l : List γ} {s b : ℕ} {Pv : β → Prop}
    (hf : ∀ x ∈ l, (f x).SB s fun y => Pv y ∧ Sized.bits y ≤ b) :
    (listC f l).SB (l.length * b + 1 + s : ℕ)
      fun r => (∀ y ∈ r, Pv y) ∧ Sized.bits r ≤ l.length * b + 1 ∧ r.length = l.length := by
  have key := sb_iterate_rem (step := listPass f)
    (fun rem (acc : List β) => (∀ x ∈ rem, x ∈ l) ∧ (∀ y ∈ acc, Pv y ∧ Sized.bits y ≤ b) ∧
      acc.length + rem.length = l.length) (l.length * b + 1 + s)
    (fun x xs acc ⟨hrem, hacc, hlen⟩ => by
      refine ⟨s + b, ?_, ?_⟩
      · have h1 := bits_list_le (fun y hy => (hacc y hy).2)
        simp only [List.length_cons] at hlen
        have : acc.length * b ≤ (l.length - 1) * b := Nat.mul_le_mul_right _ (by omega)
        have : (l.length - 1) * b + b = l.length * b := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      · have hQ : ∀ y, Pv y ∧ Sized.bits y ≤ b → (∀ x ∈ xs, x ∈ l) ∧
            (∀ z ∈ acc ++ [y], Pv z ∧ Sized.bits z ≤ b) ∧
            (acc ++ [y]).length + xs.length = l.length := by
          intro y hy
          refine ⟨fun z hz => hrem z (List.mem_cons_of_mem _ hz), fun z hz => ?_, ?_⟩
          · rcases List.mem_append.1 hz with hz | hz
            · exact hacc z hz
            · rw [List.mem_singleton.1 hz]; exact hy
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
        have := sb_bindN (hf x (hrem x List.mem_cons_self)) (fun y hy => hy.2)
          (fun y hy => Comp.sb_pure (a := acc ++ [y]) (Q := fun acc' : List β =>
            (∀ x ∈ xs, x ∈ l) ∧ (∀ z ∈ acc', Pv z ∧ Sized.bits z ≤ b) ∧
              acc'.length + xs.length = l.length) (hQ y hy))
        exact sb_mono this (by omega) fun _ h => h)
    l [] ⟨fun _ h => h, by simp, by simp⟩
  refine sb_mono key le_rfl fun r hr' => ?_
  obtain ⟨-, hr, hlen⟩ := hr'
  simp only [List.length_nil, add_zero] at hlen
  refine ⟨fun y hy => (hr y hy).1, ?_, hlen⟩
  have := bits_list_le (fun y hy => (hr y hy).2)
  rw [hlen] at this; exact this

end SpaceRules

/-! ### Space of the §2.1 arithmetic of `Y, Z, gcd(Z − Y, N)` (`yzComp`)

Every integer formed is below `2^E` in absolute value; each §2.1 primitive on such operands
uses space `≤ C E` (§2.1, PDF p. 7), and every bound is a multiple of the unit
`U = (C+1)² (E+1)`. -/

section YZSpace

open LapCost

/-- The unit of the space bounds. -/
def UE (C E : ℕ) : ℕ := (C + 1) ^ 2 * (E + 1)

theorem UE_facts (C E : ℕ) :
    C * E ≤ UE C E ∧ E + 1 ≤ UE C E ∧ C * (C * E + E) ≤ UE C E ∧ 1 ≤ UE C E := by
  unfold UE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le C, Nat.zero_le E, Nat.zero_le (C * E)]

variable (prim : Primitives) {N E : ℕ}

/-- A residue mod `N` is below `2^E`. -/
def InR (N : ℕ) (r : ℤ) : Prop := 0 ≤ r ∧ r < N

theorem InR.natAbs_lt {r : ℤ} (h : InR N r) (hNE : N < 2 ^ E) : r.natAbs < 2 ^ E := by
  have := h.1; have := h.2; omega

theorem InR.bits_le {r : ℤ} (h : InR N r) (hNE : N < 2 ^ E) : Sized.bits r ≤ E + 1 :=
  bits_int_le (h.natAbs_lt hNE)

theorem sb_det {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.SB s (· = v) := Comp.DetCost.sb_run k

theorem sb_modC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) {p : ℤ} (hp : p.natAbs < 2 ^ E) :
    (prim.modC p N).SB (3 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  refine sb_mono (DetB_sb (prim.detB_modC p (by omega) (by omega) hp hNE)) (by omega) ?_
  rintro r rfl
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem sb_mulModC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) {a b : ℤ}
    (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) (hab : (a * b).natAbs < 2 ^ E) :
    (mulModC prim N a b).SB (5 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  refine sb_mono (sb_bindN (DetB_sb (prim.detB_mul (by omega) ha hb))
    (fun x hx => hx ▸ bits_int_le hab) fun x hx => hx ▸ sb_modC prim hN hE hNE hab)
    (by omega) fun _ h => h

theorem sb_invModC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) {a : ℤ}
    (ha : a.natAbs < 2 ^ E) : (invModC prim N a).SB (7 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  have hN' : ((N : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hNE
  have hs := prim.xgcd_s_lt (by omega) ha hN'
  have hv : Sized.bits (prim.xgcd a N).val ≤ prim.C * E :=
    (prim.xgcd a N).cost.fits.trans (prim.cost_le (by omega) ha hN').2
  have hs' : (prim.xgcd a N).val.2.1.natAbs < 2 ^ (prim.C * E + E) := natAbs_mono hs (by omega)
  have hNE' : N < 2 ^ (prim.C * E + E) :=
    lt_of_lt_of_le hNE (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm := DetB_sb (prim.detB_modC (N := N) (E := prim.C * E + E) _ (by omega) (by omega)
    hs' hNE')
  refine sb_mono (sb_bindN (s₂ := 2 * (prim.C * E + E + 1) + prim.C * (prim.C * E + E))
    (DetB_sb (prim.detB_xgcd (by omega) ha hN'))
    (R := InR N) (fun x hx => hx ▸ hv) fun x hx => by
      subst hx
      exact sb_mono hm le_rfl fun r hr => by
        subst hr; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩)
    (by omega) fun _ h => h

theorem sb_modpowC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) (b : ℤ) (k : ℕ) :
    (modpowC prim N b k).SB (2 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  have hlg : prim.C * lg N ≤ prim.C * E := Nat.mul_le_mul_left _ (lg_le_of_lt hNE (by omega))
  unfold modpowC
  split
  · next h =>
    refine sb_mono (sb_bindN (sb_det (prim.modpow b.toNat k N h.1 h.2))
      (fun x hx => hx ▸ (prim.modpow b.toNat k N h.1 h.2).fits)
      fun x _ => Comp.sb_pure (Q := InR N) (a := (x : ℤ)) ?_) (by omega) fun _ h => h
    · rename_i hx
      subst hx
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ (by omega)⟩
  · exact sb_mono (Comp.sb_pure (Q := InR N) ⟨le_rfl, by exact_mod_cast (show 0 < N by omega)⟩)
      (Nat.zero_le _) fun _ h => h

theorem sb_zpowC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) {x : ℤ} (hx : x.natAbs < 2 ^ E)
    (e : ℤ) : (zpowC prim N x e).SB (10 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  have h1 : (if 0 ≤ e then prim.modC x N else invModC prim N x).SB (7 * UE prim.C E : ℕ)
      (InR N) := by
    split
    · exact sb_mono (sb_modC prim hN hE hNE hx) (by omega) fun _ h => h
    · exact sb_invModC prim hN hE hNE hx
  exact sb_mono (sb_bindN h1 (fun b hb => hb.bits_le hNE)
    fun b _ => sb_modpowC prim hN hE hNE b _) (by omega) fun _ h => h

theorem sb_sumC (hE : 2 ≤ E) (l : List ℤ) (hl : (l.map Int.natAbs).sum < 2 ^ E) :
    (sumC prim l).SB (2 * UE prim.C E : ℕ) fun s => s.natAbs < 2 ^ E := by
  have hU := UE_facts prim.C E
  have key := sb_iterate_rem (step := sumPass prim)
    (fun rem (s : ℤ) => s.natAbs + (rem.map Int.natAbs).sum < 2 ^ E) (2 * UE prim.C E)
    (fun x xs s hs => by
      simp only [List.map_cons, List.sum_cons] at hs
      refine ⟨prim.C * E, ?_, ?_⟩
      · have := bits_int_le (show s.natAbs < 2 ^ E by omega); omega
      · refine sb_mono (DetB_sb (prim.detB_add (by omega) (show s.natAbs < 2 ^ E by omega)
          (show x.natAbs < 2 ^ E by omega))) le_rfl ?_
        rintro v rfl
        have := Int.natAbs_add_le s x
        omega)
    l 0 (by simpa using hl)
  exact sb_mono key le_rfl fun s hs => by simpa using hs

theorem sb_halfSumC (hE : 2 ≤ E) (l : List ℤ) (hl : (l.map Int.natAbs).sum < 2 ^ E) :
    (halfSumC prim l).SB (6 * UE prim.C E : ℕ) fun q => q.natAbs < 2 ^ E := by
  have hU := UE_facts prim.C E
  have h2 := Primitives.two_natAbs_lt hE
  refine sb_mono (sb_bindN (sb_sumC prim hE l hl) (fun s hs => bits_int_le hs) fun S hS =>
    sb_bindN (DetB_sb (prim.detB_divmod two_ne_zero (by omega) hS h2))
      (fun qr hqr => hqr ▸ Primitives.bits_divmod_le hS (by norm_num) h2)
      fun qr hqr => Comp.sb_pure (Q := fun q : ℤ => q.natAbs < 2 ^ E) ?_) (by omega)
    fun _ h => h
  subst hqr
  exact lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hS

theorem sb_prodModC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) (l : List ℤ)
    (hl : ∀ x ∈ l, x.natAbs * N < 2 ^ E) :
    (prodModC prim N l).SB (6 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  have key := sb_iterate_rem (step := prodModPass prim N)
    (fun rem (acc : ℤ) => (∀ x ∈ rem, x.natAbs * N < 2 ^ E) ∧ InR N acc) (6 * UE prim.C E)
    (fun x xs acc ⟨hx, hacc⟩ => by
      have h1 := hx x List.mem_cons_self
      have ha := hacc.natAbs_lt hNE
      have hxE : x.natAbs < 2 ^ E := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h1
      have hax : (acc * x).natAbs < 2 ^ E := by
        rw [Int.natAbs_mul]
        have : acc.natAbs ≤ N := by have := hacc.1; have := hacc.2; omega
        calc acc.natAbs * x.natAbs ≤ N * x.natAbs := Nat.mul_le_mul_right _ this
          _ = x.natAbs * N := Nat.mul_comm _ _
          _ < 2 ^ E := h1
      refine ⟨5 * UE prim.C E, by have := hacc.bits_le hNE; omega, ?_⟩
      exact sb_mono (sb_mulModC prim hN hE hNE ha hxE hax) le_rfl fun r hr =>
        ⟨fun y hy => hx y (List.mem_cons_of_mem _ hy), hr⟩)
    l 1 ⟨hl, by constructor <;> omega⟩
  exact sb_mono key le_rfl fun _ h => h.2

theorem sb_hornModC (hN : 2 ≤ N) (hE : 2 ≤ E) (hNE : N < 2 ^ E) (β : ℤ[X]) {t : ℤ}
    (hβ : ∀ j, t.natAbs * N + (β.coeff j).natAbs < 2 ^ E) :
    (hornModC prim N β t).SB (8 * UE prim.C E : ℕ) (InR N) := by
  have hU := UE_facts prim.C E
  have key := sb_iterate_rem (step := hornModPass prim N t)
    (fun rem (acc : ℤ) => (∀ c ∈ rem, t.natAbs * N + c.natAbs < 2 ^ E) ∧ InR N acc)
    (8 * UE prim.C E)
    (fun c cs acc ⟨hc, hacc⟩ => by
      have h1 := hc c List.mem_cons_self
      have ha := hacc.natAbs_lt hNE
      have htN : t.natAbs ≤ t.natAbs * N := Nat.le_mul_of_pos_right _ (by omega)
      have hat : (acc * t).natAbs ≤ t.natAbs * N := by
        rw [Int.natAbs_mul, Nat.mul_comm t.natAbs]
        exact Nat.mul_le_mul_right _ (by have := hacc.1; have := hacc.2; omega)
      have hy : (acc * t).natAbs < 2 ^ E := by omega
      have hs : (acc * t + c).natAbs < 2 ^ E := by have := Int.natAbs_add_le (acc * t) c; omega
      refine ⟨7 * UE prim.C E, by have := hacc.bits_le hNE; omega, ?_⟩
      refine sb_mono (sb_bindN (DetB_sb (prim.detB_mul (by omega) ha (by omega)))
        (fun y hy' => hy' ▸ bits_int_le hy) fun y hy' => hy' ▸ sb_bindN
          (DetB_sb (prim.detB_add (by omega) hy (by omega)))
          (fun z hz => hz ▸ bits_int_le hs) fun z hz => hz ▸ sb_modC prim hN hE hNE hs)
        (by omega) fun r hr => ⟨fun y hy => hc y (List.mem_cons_of_mem _ hy), hr⟩)
    ((List.range (β.natDegree + 1)).reverse.map β.coeff) 0 ⟨fun c hc => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc; exact hβ j, by constructor <;> omega⟩
  exact sb_mono key le_rfl fun _ h => h.2

theorem sb_subC (hE : 1 ≤ E) {a b : ℤ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.subC a b).SB (prim.C * E : ℕ) (· = a - b) :=
  sb_mono (DetB_sb (prim.detB_add hE ha (show (-b).natAbs < 2 ^ E by simpa using hb))) le_rfl
    fun x hx => by rw [hx, sub_eq_add_neg]

variable {P : Params} (σ : Setup P)

theorem sb_gamInvC (hN : 2 ≤ P.N) (hE : 2 ≤ E) (hNE : P.N < 2 ^ E) {m : ℤ} (hm : InR P.N m)
    {ab : ℤ × ℤ} (ha : ab.1.natAbs ≤ P.N) (hb : ab.2.natAbs ≤ P.N) (ι : Side)
    (hcd : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ E) (hNN : P.N * P.N + P.N < 2 ^ E) :
    (gamInvC prim σ m ι ab).SB (13 * UE prim.C E : ℕ) (InR P.N) := by
  have hU := UE_facts prim.C E
  have hm' : m.natAbs ≤ P.N := by have := hm.1; have := hm.2; omega
  have hu : (ab.2 * m).natAbs ≤ P.N * P.N := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hb hm'
  have hv : (ab.1 - ab.2 * m).natAbs ≤ P.N * P.N + P.N := by
    have := Int.natAbs_sub_le ab.1 (ab.2 * m); omega
  have hw : (cdS σ ι * (ab.1 - ab.2 * m)).natAbs < 2 ^ E := by
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) hcd
  have hcd' : (cdS σ ι).natAbs < 2 ^ E := by
    rcases Nat.eq_zero_or_pos (cdS σ ι).natAbs with h | h
    · rw [h]; exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hcd
  unfold gamInvC
  have hb' : ab.2.natAbs < 2 ^ E := by omega
  have hm'' : m.natAbs < 2 ^ E := by omega
  have ha' : ab.1.natAbs < 2 ^ E := by omega
  refine sb_mono (sb_bindN (DetB_sb (prim.detB_mul (by omega) hb' hm''))
    (fun u hu' => hu' ▸ bits_int_le (show (ab.2 * m).natAbs < 2 ^ E by omega))
    fun u hu' => hu' ▸ sb_bindN (sb_subC prim (by omega) ha'
      (show (ab.2 * m).natAbs < 2 ^ E by omega))
    (fun v hv' => hv' ▸ bits_int_le (show (ab.1 - ab.2 * m).natAbs < 2 ^ E by omega))
    fun v hv' => hv' ▸ sb_bindN (DetB_sb (prim.detB_mul (by omega) hcd'
      (show (ab.1 - ab.2 * m).natAbs < 2 ^ E by omega)))
    (fun w hw' => hw' ▸ bits_int_le hw) fun w hw' => hw' ▸ sb_invModC prim hN hE hNE hw)
    (by omega) fun _ h => h

omit σ in
/-- **`f̃′_ι(x)`** by Horner without reduction (`fdC`): after `j` passes the accumulator is
below `2^{(2j+1)a}` and the power of `c_d` below `2^{ja+1}`, `a` bounding the bits of the
inputs. -/
theorem sb_fdC (hE : 2 ≤ E) (C : PolyCtx) (c : C.Vec) (x : ℤ) {a : ℕ} (ha : 2 ≤ a)
    (hcf : ∀ i, (cfN C c i).natAbs < 2 ^ a) (hcd : (C.cd c).natAbs < 2 ^ a)
    (hx : x.natAbs < 2 ^ a) (hd : C.d < 2 ^ a) (hdE : (2 * C.d + 3) * a ≤ E) :
    (fdC prim C c x).SB (14 * UE prim.C E : ℕ) fun v => v.natAbs < 2 ^ E := by
  have hU := UE_facts prim.C E
  have hdE' : (2 * C.d + 3) * a = 2 * (C.d * a) + 3 * a := by ring
  have key := sb_iterate_idx (step := fdPass prim C c x)
    (fun j (st : ℤ × ℤ) => st.1.natAbs < 2 ^ (2 * (j * a) + a) ∧ st.2.natAbs < 2 ^ (j * a + 1))
    (fun k => k < C.d - 1) (C.d - 1) (12 * UE prim.C E)
    (fun j k st hj hk ⟨h1, h2⟩ => by
      have hja : j * a ≤ C.d * a := Nat.mul_le_mul_right _ (by omega)
      have hsucc : (j + 1) * a = j * a + a := by ring
      have hm := fun e (h : e ≤ E) => (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h)
      have hk1 : ((k : ℤ) + 1).natAbs < 2 ^ a := by
        have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
        rw [this]; omega
      have e1 : (cfN C c (k + 1) * st.2).natAbs < 2 ^ (a + (j * a + 1)) :=
        natAbs_mul_lt (hcf _) h2
      have e2 : (((k : ℤ) + 1) * (cfN C c (k + 1) * st.2)).natAbs <
          2 ^ (2 * (j * a) + 2 * a + 1) := natAbs_mono (natAbs_mul_lt hk1 e1) (by nlinarith)
      have e3 : (st.1 * x).natAbs < 2 ^ (2 * (j * a) + 2 * a + 1) :=
        natAbs_mono (natAbs_mul_lt h1 hx) (by omega)
      have e4 : (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2)).natAbs <
          2 ^ (2 * (j * a) + 2 * a + 2) := natAbs_add_lt e3 e2
      have e5 : (st.2 * C.cd c).natAbs < 2 ^ (j * a + 1 + a) := natAbs_mul_lt h2 hcd
      have hE1 : 2 * (j * a) + 2 * a + 2 ≤ E := by omega
      have L := fun {z : ℤ} {e : ℕ} (hz : z.natAbs < 2 ^ e) (he : e ≤ E) => natAbs_mono hz he
      refine ⟨10 * UE prim.C E, ?_, ?_⟩
      · have := bits_int_le (L h1 (by omega)); have := bits_int_le (L h2 (by omega))
        show Sized.bits st.1 + Sized.bits st.2 + _ ≤ _
        omega
      · unfold fdPass
        have hb := fun {z : ℤ} {e : ℕ} (hz : z.natAbs < 2 ^ e) (he : e ≤ E) =>
          bits_int_le (natAbs_mono hz he)
        refine sb_mono (sb_bindN (s₂ := 8 * UE prim.C E) (b := E + 1)
          (DetB_sb (prim.detB_mul (by omega) (L (hcf _) (by omega)) (L h2 (by omega))))
          (fun y hy => hy ▸ hb e1 (by omega)) fun y hy => ?_) (by omega) fun _ h => h
        subst hy
        refine sb_mono (sb_bindN (s₂ := 6 * UE prim.C E) (b := E + 1)
          (DetB_sb (prim.detB_mul (by omega) (L hk1 (by omega)) (L e1 (by omega))))
          (fun y hy => hy ▸ hb e2 (by omega)) fun z hz => ?_) (by omega) fun _ h => h
        subst hz
        refine sb_mono (sb_bindN (s₂ := 4 * UE prim.C E) (b := E + 1)
          (DetB_sb (prim.detB_mul (by omega) (L h1 (by omega)) (L hx (by omega))))
          (fun y hy => hy ▸ hb e3 (by omega)) fun w hw => ?_) (by omega) fun _ h => h
        subst hw
        refine sb_mono (sb_bindN (s₂ := 2 * UE prim.C E) (b := E + 1)
          (DetB_sb (prim.detB_add (by omega) (L e3 (by omega)) (L e2 (by omega))))
          (fun y hy => hy ▸ hb e4 (by omega)) fun u hu => ?_) (by omega) fun _ h => h
        subst hu
        refine sb_mono (sb_bindN (s₂ := 0) (b := E + 1)
          (DetB_sb (prim.detB_mul (by omega) (L h2 (by omega)) (L hcd (by omega))))
          (fun y hy => hy ▸ hb e5 (by omega)) fun v hv => ?_) (by omega) fun _ h => h
        subst hv
        exact Comp.sb_pure ⟨natAbs_mono e4 (by rw [hsucc]; omega),
          natAbs_mono e5 (by rw [hsucc]; omega)⟩)
    (List.range (C.d - 1)).reverse 0 ((C.d : ℤ), 1)
    (fun k hk => List.mem_range.1 (List.mem_reverse.1 hk)) (by simp)
    ⟨by simpa using hd, by simp⟩
  unfold fdC
  refine sb_mono (sb_bindN key (b := 2 * UE prim.C E) (fun st hst => ?_)
    fun st hst => Comp.sb_pure (Q := fun v : ℤ => v.natAbs < 2 ^ E) ?_) (by omega) fun _ h => h
  · have hlen : 0 + ((List.range (C.d - 1)).reverse).length = C.d - 1 := by simp
    rw [hlen] at hst
    have hja : (C.d - 1) * a ≤ C.d * a := Nat.mul_le_mul_right _ (by omega)
    have := bits_int_le (natAbs_mono hst.1 (show 2 * ((C.d - 1) * a) + a ≤ E by omega))
    have := bits_int_le (natAbs_mono hst.2 (show (C.d - 1) * a + 1 ≤ E by omega))
    show Sized.bits st.1 + Sized.bits st.2 ≤ _
    omega
  · have hlen : 0 + ((List.range (C.d - 1)).reverse).length = C.d - 1 := by simp
    rw [hlen] at hst
    have hja : (C.d - 1) * a ≤ C.d * a := Nat.mul_le_mul_right _ (by omega)
    exact natAbs_mono hst.1 (by omega)

omit σ in
/-- **`v_p(n)`** by repeated division (`vpC`, at most `lg |n|` passes of `divmod`). -/
theorem sb_vpC (hE : 2 ≤ E) {p : ℕ} (hp : 0 < p) (hpE : p < 2 ^ E) {n : ℤ}
    (hn : n.natAbs < 2 ^ E) :
    (vpC prim p n).SB (9 * UE prim.C E : ℕ) fun v => v ≤ lg n.natAbs := by
  have hU := UE_facts prim.C E
  unfold vpC
  split
  · exact sb_mono (Comp.sb_pure (Q := fun v : ℕ => v ≤ lg n.natAbs) (Nat.zero_le _))
      (Nat.zero_le _) fun _ h => h
  have hK : lg n.natAbs ≤ E := lg_le_of_lt hn (by omega)
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hpE' : ((p : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hpE
  have hbits : ∀ (s : ℤ × ℕ × Bool), s.1.natAbs ≤ n.natAbs → s.2.1 ≤ E →
      Sized.bits s ≤ 3 * UE prim.C E := by
    intro s h1 h2
    have := bits_int_le (show s.1.natAbs < 2 ^ E by omega)
    have := bits_nat_le (show s.2.1 < 2 ^ E from lt_of_le_of_lt h2 Nat.lt_two_pow_self)
    show Sized.bits s.1 + (Sized.bits s.2.1 + 1) ≤ _
    omega
  have key := sb_iterate_idx (step := prim.vcapPass (p : ℤ))
    (fun j (s : ℤ × ℕ × Bool) => s.1.natAbs ≤ n.natAbs ∧ s.2.1 ≤ j) (fun _ => True)
    (lg n.natAbs) (6 * UE prim.C E)
    (fun j x s hj _ ⟨h1, h2⟩ => by
      refine ⟨3 * UE prim.C E, by have := hbits s h1 (by omega); omega, ?_⟩
      unfold Primitives.vcapPass
      split
      · exact sb_mono (Comp.sb_pure (Q := fun s' : ℤ × ℕ × Bool =>
          s'.1.natAbs ≤ n.natAbs ∧ s'.2.1 ≤ j + 1) ⟨h1, by omega⟩) (Nat.zero_le _) fun _ h => h
      · unfold Primitives.divC
        simp only [hp0, ↓reduceDIte]
        have hs1 : s.1.natAbs < 2 ^ E := by omega
        refine sb_mono (sb_bindN (s₂ := 0) (DetB_sb (prim.detB_divmod hp0 (by omega) hs1 hpE'))
          (fun qr hqr => hqr ▸ Primitives.bits_divmod_le hs1 (by omega) hpE') fun qr hqr => ?_)
          (by omega) fun _ h => h
        subst hqr
        split
        · exact Comp.sb_pure (Q := fun s' : ℤ × ℕ × Bool =>
            s'.1.natAbs ≤ n.natAbs ∧ s'.2.1 ≤ j + 1)
            ⟨(Int.natAbs_ediv_le_natAbs _ _).trans h1, by simp only; omega⟩
        · exact Comp.sb_pure (Q := fun s' : ℤ × ℕ × Bool =>
            s'.1.natAbs ≤ n.natAbs ∧ s'.2.1 ≤ j + 1) ⟨h1, by simp only; omega⟩)
    (List.replicate (lg n.natAbs) ()) 0 (n, 0, false) (fun _ _ => trivial) (by simp)
    ⟨le_rfl, le_rfl⟩
  simp only [List.length_replicate, zero_add] at key
  unfold Primitives.vcapC
  exact sb_mono (sb_bindN (s₂ := 0) key (fun s hs => hbits s hs.1 (hs.2.trans hK))
    fun s hs => Comp.sb_pure (Q := fun v : ℕ => v ≤ lg n.natAbs) hs.2) (by omega) fun _ h => h

theorem pow_facts {N n : ℕ} (hNn : N < 2 ^ n) :
    2 * N < 2 ^ (n + 1) ∧ N * N < 2 ^ (2 * n) ∧ N * N + N < 2 ^ (2 * n + 1) := by
  have h1 : N * N < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hNn hNn
  rw [← pow_add] at h1
  refine ⟨by rw [pow_succ]; omega, by rw [two_mul]; exact h1, ?_⟩
  have : N ≤ 2 ^ (n + n) := le_trans hNn.le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [pow_succ, two_mul]; omega

/-- **Side `ι`'s factor of `Y`** (`sideYC`): `t = c_{ι,d} m_N`, `β̂_ι(t) mod N` (Horner),
`f̃′_ι(t)` and its inverse, the inverses of `c_{ι,d}(a − b m_N)` (a list of residues), their
product. -/
theorem sb_sideYC {n nb : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hE3 : 3 * n + nb + 3 ≤ E) (hEfd : (2 * P.d + 3) * (2 * n + 2) ≤ E) (hdN : P.d ≤ P.N)
    {m : ℤ} (hm : InR P.N m) (rs : List PRel) (ι : Side) (β : ℤ[X])
    (hcd : (cdS σ ι).natAbs ≤ 2 * P.N) (hcf : ∀ i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β.coeff j).natAbs < 2 ^ nb)
    (hpr : ∀ y ∈ rs.flatMap fun r => sideList r ι, y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N) :
    (sideYC prim σ m rs ι β).SB
      (53 * UE prim.C E + 2 * ((rs.flatMap fun r => sideList r ι).length * (n + 1) + 1) : ℕ)
      (InR P.N) := by
  have hU := UE_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hNn; omega
    · exact h
  have hm1 : m.natAbs < 2 ^ n := by have := hm.1; have := hm.2; omega
  have hcd1 : (cdS σ ι).natAbs < 2 ^ (n + 1) := by omega
  have ht : (cdS σ ι * m).natAbs < 2 ^ (n + 1 + n) := natAbs_mul_lt hcd1 hm1
  have L := fun {z : ℤ} {e : ℕ} (hz : z.natAbs < 2 ^ e) (he : e ≤ E) => natAbs_mono hz he
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNnat : ((P.N : ℤ)).natAbs < 2 ^ n := natAbs_natCast_lt hNn
  -- Horner's hypothesis
  have hhorn : ∀ j, (cdS σ ι * m).natAbs * P.N + (β.coeff j).natAbs < 2 ^ E := by
    intro j
    have h1 : (cdS σ ι * m).natAbs * P.N < 2 ^ (n + 1 + n + n) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' ht hNn
    have h2 := hβ j
    have e1 : 2 ^ (n + 1 + n + n) ≤ 2 ^ (E - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ nb ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ E = 2 ^ (E - 1) + 2 ^ (E - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega
  -- `f̃′_ι(t)`
  have hcdC : σ.C.cd (σ.X.vec ι) = cdS σ ι := rfl
  have hdC : σ.C.d = P.d := congrArg Params.d σ.hP
  have hfd := sb_fdC prim hE σ.C (σ.X.vec ι) (cdS σ ι * m) (a := 2 * n + 2) (by omega)
    (fun i => lt_of_lt_of_le (show (cfN σ.C (σ.X.vec ι) i).natAbs < 2 ^ (n + 1) by
      have := hcf i; omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (by rw [hcdC]; exact lt_of_lt_of_le hcd1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (natAbs_mono ht (by omega))
    (by rw [hdC]; exact lt_of_le_of_lt hdN (lt_of_lt_of_le hNn
      (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (by rw [hdC]; exact hEfd)
  -- the list of inverses
  set l := (rs.flatMap fun r => sideList r ι).filter fun y => y.2 = -1
  have hl : l.length ≤ (rs.flatMap fun r => sideList r ι).length := List.length_filter_le _ _
  have hcdN : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ E := by
    have : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ (n + 1 + (2 * n + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hcd1 p3
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNN : P.N * P.N + P.N < 2 ^ E :=
    lt_of_lt_of_le p3 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlist := sb_listC (l := l) (s := 13 * UE prim.C E) (b := n + 1) (Pv := InR P.N)
    (f := fun y : (ℤ × ℤ) × ℤ => gamInvC prim σ m ι y.1) fun y hy => by
      have hy' := hpr y (List.mem_filter.1 hy).1
      exact sb_mono (sb_gamInvC prim σ hN hE hNE hm hy'.1 hy'.2 ι hcdN hNN) le_rfl
        fun r hr => ⟨hr, hr.bits_le hNn⟩
  have hprod : ∀ gs : List ℤ, (∀ y ∈ gs, InR P.N y) → ∀ bv fi, InR P.N bv → InR P.N fi →
      (prodModC prim P.N (bv :: fi :: gs)).SB (6 * UE prim.C E : ℕ) (InR P.N) := by
    intro gs hgs bv fi hbv hfi
    refine sb_prodModC prim hN hE hNE _ fun x hx => ?_
    have hx' : InR P.N x := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hbv
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hfi
      · exact hgs x hx
    have : x.natAbs * P.N < 2 ^ (2 * n) := by
      have : x.natAbs ≤ P.N := by have := hx'.1; have := hx'.2; omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ this) p2
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  set X := (rs.flatMap fun r => sideList r ι).length * (n + 1) + 1
  have hlX : l.length * (n + 1) ≤ (rs.flatMap fun r => sideList r ι).length * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) hl
  unfold sideYC
  refine sb_mono (sb_bindN (b := E + 1) (s₂ := 51 * UE prim.C E + 2 * X)
    (DetB_sb (prim.detB_mul (by omega) (L hcd1 (by omega)) (L hm1 (by omega))))
    (fun t ht' => ht' ▸ bits_int_le (L ht (by omega))) fun t ht' => ?_) (by omega) fun _ h => h
  subst ht'
  refine sb_mono (sb_bindN (b := E + 1) (s₂ := 42 * UE prim.C E + 2 * X)
    (sb_hornModC prim hN hE hNE β hhorn)
    (fun bv hbv => hbv.bits_le hNE) fun bv hbv => ?_) (by omega) fun _ h => h
  refine sb_mono (sb_bindN (b := E + 1) (s₂ := 27 * UE prim.C E + 2 * X) hfd
    (fun fd hfd' => bits_int_le hfd') fun fd hfd' => ?_) (by omega) fun _ h => h
  refine sb_mono (sb_bindN (b := E + 1) (s₂ := 19 * UE prim.C E + 2 * X)
    (sb_invModC prim hN hE hNE hfd')
    (fun fi hfi => hfi.bits_le hNE) fun fi hfi => ?_) (by omega) fun _ h => h
  exact sb_mono (sb_bindN hlist (fun gs hgs => hgs.2.1) fun gs hgs =>
    hprod gs hgs.1 bv fi hbv hfi) (by omega) fun _ h => h

omit σ in
/-- **`p^{U_p/2} mod N`** (`primeYC`): `v_p(|n_rat|)` per tree (a list of small entries), their
half sum, the power. -/
theorem sb_primeYC {n T : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E) (hnE : n ≤ E)
    (hT : 1 ≤ T) (hTE : T ≤ E) (rs : List PRel) {p : ℕ} (hp : 0 < p) (hpN : p < P.N)
    (hnr : ∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E) :
    (primeYC prim (P := P) rs p).SB (27 * UE prim.C E +
      2 * ((rs.flatMap fun r => r.trees.map fun x => (r, x)).length * (T + 1) + 1) : ℕ)
      (InR P.N) := by
  have hU := UE_facts prim.C E
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hpE : p < 2 ^ E := by omega
  set l := rs.flatMap fun r => r.trees.map fun x => (r, x)
  have hl : ∀ x ∈ l, x.2.2.nrat.natAbs < 2 ^ T := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hnr r hr y hy
  have hlist := sb_listC (l := l) (s := 10 * UE prim.C E) (b := T + 1)
    (Pv := fun y : ℤ => y.natAbs ≤ T)
    (f := fun x : PRel × (ℕ × DescRel) => vpC prim p x.2.2.nrat >>=ᶜ fun v =>
      Comp.pure (-(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * v)) fun x hx => by
      have hv := sb_vpC prim hE hp hpE (natAbs_mono (hl x hx) hTE)
      have hlg : lg x.2.2.nrat.natAbs ≤ T := lg_le_of_lt (hl x hx) hT
      refine sb_mono (sb_bindN (b := E + 1) hv (fun v hv' => bits_nat_le
          (lt_of_le_of_lt (hv'.trans (hlg.trans hTE)) Nat.lt_two_pow_self))
        fun v hv' => Comp.sb_pure (Q := fun y : ℤ => y.natAbs ≤ T ∧ Sized.bits y ≤ T + 1) ?_)
        (by omega) fun _ h => h
      have hvT : v ≤ T := hv'.trans hlg
      have habs : (-(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * (v : ℤ)).natAbs = v := by
        split <;> simp
      exact ⟨by rw [habs]; exact hvT,
        bits_int_le (by rw [habs]; exact lt_of_le_of_lt hvT Nat.lt_two_pow_self)⟩
  unfold primeYC
  refine sb_bindT (b := l.length * (T + 1) + 1) hlist (fun ts h => h.2.1) (by omega)
    fun ts hts => ?_
  have hsum : (ts.map Int.natAbs).sum < 2 ^ E := by
    have := List.sum_le_length_nsmul (ts.map Int.natAbs) T (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hts.1 y hy)
    rw [List.length_map, hts.2.2, smul_eq_mul] at this
    omega
  refine sb_bindT (b := E + 1) (sb_halfSumC prim hE ts hsum) (fun e he => bits_int_le he)
    (by omega) fun e he => ?_
  exact sb_mono (sb_zpowC prim hN hE hNE (natAbs_natCast_lt hpE) e) (by omega) fun _ h => h

omit σ in
theorem prime_and_le_B_of_mem_primesB {p : ℕ} (h : p ∈ primesB (P := P)) : p.Prime ∧ p ≤ P.B := by
  classical
  unfold primesB at h
  rw [Finset.mem_sort] at h
  have := Finset.mem_filter.1 h
  exact ⟨by convert this.2, Nat.lt_succ_iff.1 (Finset.mem_range.1 this.1)⟩

/-- **`Y mod N`** (`yC`). -/
theorem sb_yC {n nb T : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hE3 : 3 * n + nb + 3 ≤ E) (hEfd : (2 * P.d + 3) * (2 * n + 2) ≤ E)
    (hEm : prim.C * n + n + 1 ≤ E) (hdN : P.d ≤ P.N) (hBN : P.B < P.N)
    (hg₀ : σ.C.g₀ ≤ P.N) (hg₁ : σ.C.g₁ ≤ P.N) (hT : 1 ≤ T) (hTE : T ≤ E)
    (rs : List PRel) (β₁ β₂ : ℤ[X])
    (hcd : ∀ ι, (cdS σ ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β₁.coeff j).natAbs < 2 ^ nb ∧ (β₂.coeff j).natAbs < 2 ^ nb)
    (hpr : ∀ ι, ∀ y ∈ rs.flatMap fun r => sideList r ι,
      y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N)
    (hnr : ∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E)
    (hsC : ∀ ι, ((rs.flatMap (cdExponentTerms · ι)).map Int.natAbs).sum < 2 ^ E)
    (hsG : ((rs.flatMap expGTerms).map Int.natAbs).sum < 2 ^ E) :
    (yC prim σ rs β₁ β₂).SB (210 * UE prim.C E +
      2 * ((primesB (P := P)).length * (n + 1) + 1) +
      2 * ((rs.flatMap fun r => r.trees.map fun x => (r, x)).length * (T + 1) + 1) +
      2 * ((rs.flatMap fun r => sideList r .one).length * (n + 1) + 1) +
      2 * ((rs.flatMap fun r => sideList r .two).length * (n + 1) + 1) : ℕ) (InR P.N) := by
  have hU := UE_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hNn; omega
    · exact h
  have hnE : n ≤ E := by omega
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hCN : σ.C.N = P.N := congrArg Params.N σ.hP
  obtain ⟨m, hmB, hmN⟩ := σ.C.detB_mNC prim (E := E) (L := n) (by rw [hCN]; omega)
    (by rw [hCN]; exact hNn) hn (by rw [hCN]; exact hg₀) (by rw [hCN]; exact hg₁) hEm
  rw [hCN] at hmN
  have hcdE : ∀ ι, (cdS σ ι).natAbs < 2 ^ E := fun ι =>
    lt_of_lt_of_le (show (cdS σ ι).natAbs < 2 ^ (n + 1) by have := hcd ι; omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg1E : ((σ.C.g₁ : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt (by omega)
  have hmR : InR P.N (m : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast hmN⟩
  have hside := fun ι β (hb : ∀ j, (β.coeff j).natAbs < 2 ^ nb) =>
    sb_sideYC prim σ hN hNn hE hE3 hEfd hdN hmR rs ι β (hcd ι) (hcf ι) hb (hpr ι)
  have hplist := sb_listC (l := primesB (P := P)) (b := n + 1) (Pv := InR P.N)
    (s := 27 * UE prim.C E +
      2 * ((rs.flatMap fun r => r.trees.map fun x => (r, x)).length * (T + 1) + 1))
    (f := primeYC prim (P := P) rs) fun p hp => by
      obtain ⟨hpp, hpB⟩ := prime_and_le_B_of_mem_primesB hp
      exact sb_mono (sb_primeYC prim hN hNn hE hnE hT hTE rs hpp.pos (by omega) hnr hcnt)
        le_rfl fun r hr => ⟨hr, hr.bits_le hNn⟩
  have hprod : ∀ l : List ℤ, (∀ y ∈ l, InR P.N y) →
      (prodModC prim P.N l).SB (6 * UE prim.C E : ℕ) (InR P.N) := by
    intro l hl
    refine sb_prodModC prim hN hE hNE _ fun x hx => ?_
    have : x.natAbs ≤ P.N := by have := (hl x hx).1; have := (hl x hx).2; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ this) p2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold yC
  refine sb_bindT (b := E + 1) (sb_mono (DetB_sb hmB) (show _ ≤ 7 * UE prim.C E by omega)
    fun x hx => hx) (fun x hx => hx ▸ bits_nat_le (by omega)) (by omega) fun x hx => ?_
  subst hx
  refine sb_bindT (b := E + 1) (sb_halfSumC prim hE _ (hsC .one)) (fun e he => bits_int_le he)
    (by omega) fun e₁ _ => ?_
  refine sb_bindT (b := E + 1) (sb_zpowC prim hN hE hNE (hcdE .one) e₁)
    (fun y hy => hy.bits_le hNE) (by omega) fun y₁ hy₁ => ?_
  refine sb_bindT (b := E + 1) (sb_halfSumC prim hE _ (hsC .two)) (fun e he => bits_int_le he)
    (by omega) fun e₂ _ => ?_
  refine sb_bindT (b := E + 1) (sb_zpowC prim hN hE hNE (hcdE .two) e₂)
    (fun y hy => hy.bits_le hNE) (by omega) fun y₂ hy₂ => ?_
  refine sb_bindT (b := E + 1) (sb_halfSumC prim hE _ hsG) (fun e he => bits_int_le he)
    (by omega) fun eg _ => ?_
  refine sb_bindT (b := E + 1) (sb_zpowC prim hN hE hNE hg1E eg)
    (fun y hy => hy.bits_le hNE) (by omega) fun yg hyg => ?_
  refine sb_bindT (b := (primesB (P := P)).length * (n + 1) + 1) hplist (fun y hy => hy.2.1)
    (by omega) fun yp hyp => ?_
  refine sb_bindT (b := E + 1) (hside .one β₁ fun j => (hβ j).1)
    (fun y hy => hy.bits_le hNE) (by omega) fun s₁ hs₁ => ?_
  refine sb_bindT (b := E + 1) (hside .two β₂ fun j => (hβ j).2)
    (fun y hy => hy.bits_le hNE) (by omega) fun s₂ hs₂ => ?_
  refine sb_mono (hprod _ fun y hy => ?_) (by omega) fun _ h => h
  simp only [List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | hy
  · exact hy₁
  · exact hy₂
  · exact hyg
  · exact hs₁
  · exact hs₂
  · exact hyp.1 y hy

omit σ in
theorem sb_gcdC (hE : 1 ≤ E) {a b : ℤ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.gcdC a b).SB (2 * UE prim.C E : ℕ) fun g => Sized.bits g ≤ UE prim.C E := by
  have hU := UE_facts prim.C E
  have hv : Sized.bits (prim.xgcd a b).val ≤ prim.C * E :=
    (prim.xgcd a b).cost.fits.trans (prim.cost_le hE ha hb).2
  unfold Primitives.gcdC
  refine sb_mono (sb_bindN (s₂ := 0) (DetB_sb (prim.detB_xgcd hE ha hb)) (fun v hv' => hv' ▸ hv)
    fun v hv' => Comp.sb_pure (Q := fun g : ℕ => Sized.bits g ≤ UE prim.C E) ?_)
    (by omega) fun _ h => h
  subst hv'
  have : Sized.bits (prim.xgcd a b).val.1 ≤ Sized.bits (prim.xgcd a b).val := by
    show _ ≤ Sized.bits (prim.xgcd a b).val.1 + Sized.bits (prim.xgcd a b).val.2
    omega
  omega

/-- **`Y`, its checks, `Z`, `gcd(Z − Y, N)`** (`yzComp`, PDF p. 46) by §2.1 primitives. -/
theorem sb_yzComp {n nb T : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hE3 : 3 * n + nb + 3 ≤ E) (hEfd : (2 * P.d + 3) * (2 * n + 2) ≤ E)
    (hEm : prim.C * n + n + 1 ≤ E) (hdN : P.d ≤ P.N) (hBN : P.B < P.N)
    (hg₀ : σ.C.g₀ ≤ P.N) (hg₁ : σ.C.g₁ ≤ P.N) (hT : 1 ≤ T) (hTE : T ≤ E) (hTnE : T + n ≤ E)
    (zs ms : List ℕ) (hzs : ∀ z ∈ zs, z < 2 ^ T) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X])
    (hcd : ∀ ι, (cdS σ ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β₁.coeff j).natAbs < 2 ^ nb ∧ (β₂.coeff j).natAbs < 2 ^ nb)
    (hpr : ∀ ι, ∀ y ∈ (rsOf L (xvec xs lam)).flatMap fun r => sideList r ι,
      y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N)
    (hnr : ∀ r ∈ rsOf L (xvec xs lam), ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : ((rsOf L (xvec xs lam)).flatMap fun r => r.trees.map fun x => (r, x)).length * T <
      2 ^ E)
    (hsC : ∀ ι, (((rsOf L (xvec xs lam)).flatMap (cdExponentTerms · ι)).map Int.natAbs).sum < 2 ^ E)
    (hsG : (((rsOf L (xvec xs lam)).flatMap expGTerms).map Int.natAbs).sum < 2 ^ E) :
    (yzComp prim σ zs ms L xs lam β₁ β₂).SB (240 * UE prim.C E +
      2 * ((primesB (P := P)).length * (n + 1) + 1) +
      2 * (((rsOf L (xvec xs lam)).flatMap fun r => r.trees.map fun x => (r, x)).length *
        (T + 1) + 1) +
      2 * (((rsOf L (xvec xs lam)).flatMap fun r => sideList r .one).length * (n + 1) + 1) +
      2 * (((rsOf L (xvec xs lam)).flatMap fun r => sideList r .two).length * (n + 1) + 1) : ℕ)
      (fun _ => True) := by
  have hU := UE_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hnE : n ≤ E := by omega
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hNE' : ((P.N : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hNE
  have hy := sb_yC prim σ hN hNn hE hE3 hEfd hEm hdN hBN hg₀ hg₁ hT hTE (rsOf L (xvec xs lam))
    β₁ β₂ hcd hcf hβ hpr hnr hcnt hsC hsG
  have hprod : ∀ l : List ℤ, (∀ y ∈ l, InR P.N y) →
      (prodModC prim P.N l).SB (6 * UE prim.C E : ℕ) (InR P.N) := by
    intro l hl
    refine sb_prodModC prim hN hE hNE _ fun x hx => ?_
    have : x.natAbs ≤ P.N := by have := (hl x hx).1; have := (hl x hx).2; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ this) p2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have : NeZero P.N := ⟨by omega⟩
  unfold yzComp
  refine sb_bindT (b := E + 1) hy (fun Y hY => hY.bits_le hNE) (by omega) fun Y hY => ?_
  refine sb_bindT (b := UE prim.C E) (sb_gcdC prim (by omega) (hY.natAbs_lt hNE) hNE')
    (fun g hg => hg) (by omega) fun gY _ => ?_
  refine sb_bindT (b := E + 1) (sb_mulModC prim hN hE hNE (hY.natAbs_lt hNE) (hY.natAbs_lt hNE)
    (by
      rw [Int.natAbs_mul]
      have : Y.natAbs ≤ P.N := by have := hY.1; have := hY.2; omega
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul this this) p2)
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (fun y hy => hy.bits_le hNE) (by omega) fun Y2 _ => ?_
  refine sb_bindT (b := E + 1) (hprod _ fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩)
    (fun y hy => hy.bits_le hNE) (by omega) fun W _ => ?_
  split
  · refine sb_bindT (b := E + 1) (sb_prodModC prim hN hE hNE _ fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        have : zs.getD (ms.getD i 0) 0 < 2 ^ T := by
          rw [List.getD_eq_getElem?_getD]
          rcases h : zs[ms.getD i 0]? with _ | z
          · simp
          · simp only [Option.getD_some]; exact hzs z (List.mem_of_getElem? h)
        rw [Int.natAbs_natCast]
        calc zs.getD (ms.getD i 0) 0 * P.N < 2 ^ T * 2 ^ n := Nat.mul_lt_mul'' this hNn
          _ = 2 ^ (T + n) := (pow_add _ _ _).symm
          _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hTnE)
      (fun y hy => hy.bits_le hNE) (by omega) fun Z hZ => ?_
    have hZY : (Z - Y).natAbs < 2 ^ E := by
      have := hZ.1; have := hZ.2; have := hY.1; have := hY.2
      have : (Z - Y).natAbs < 2 ^ (n + 1) := by omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine sb_bindT (b := E + 1)
      (sb_subC prim (by omega) (hZ.natAbs_lt hNE) (hY.natAbs_lt hNE))
      (fun D hD => hD ▸ bits_int_le hZY) (by omega) fun D hD => ?_
    subst hD
    refine sb_bindT (b := UE prim.C E) (sb_gcdC prim (by omega) hZY hNE') (fun g hg => hg)
      (by omega) fun d _ => ?_
    exact sb_mono (Comp.sb_pure trivial) (Nat.zero_le _) fun _ h => h
  · exact sb_mono (Comp.sb_pure trivial) (Nat.zero_le _) fun _ h => h

end YZSpace

/-! ### The data of `T_x` comes from the accepted records -/

omit σ in
theorem rs_mem {acc : List (ℕ × Acc)} {x : Fin (accList (P := P) acc).length → ZMod 2}
    {r : PRel} (hr : r ∈ rsOf (accList (P := P) acc) x) : ∃ y ∈ acc, r = accRel y.2 := by
  have hr' := (rsOf_sublist _ x).subset hr
  rw [accList_snd] at hr'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr'
  exact ⟨y, hy, rfl⟩

theorem accRel_trees (y : ℕ × Acc) :
    (accRel y.2).trees = y.2.2.1.2.map fun t => (t.1, treeRel t.2) := rfl

theorem bits_nrat_le (t : TreeOut) : Sized.bits t.nrat ≤ Sized.bits t := by
  show _ ≤ Sized.bits t.a0 + Sized.bits t.nrat + Sized.bits t.facRat + Sized.bits t.facAlg +
    Sized.bits t.facAlg' + Sized.bits t.nodes
  omega

theorem bits_sig_le (t : TreeOut) {nd : NodeOut} (h : nd ∈ t.nodes) :
    Sized.bits nd.σ ≤ Sized.bits t := by
  have h1 : Sized.bits nd ≤ Sized.bits t.nodes := by
    show _ ≤ (t.nodes.map Sized.bits).sum + 1
    have := List.single_le_sum (l := t.nodes.map Sized.bits) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := Sized.bits) h)
    omega
  have h2 : Sized.bits nd.σ ≤ Sized.bits nd := by
    show _ ≤ 1 + Sized.bits nd.a + Sized.bits nd.σ + Sized.bits nd.facS + Sized.bits nd.facO
    omega
  have h3 : Sized.bits t.nodes ≤ Sized.bits t := by
    show _ ≤ Sized.bits t.a0 + Sized.bits t.nrat + Sized.bits t.facRat + Sized.bits t.facAlg +
      Sized.bits t.facAlg' + Sized.bits t.nodes
    omega
  omega

omit σ in
/-- The trees of `T_x`'s relations: at most as many as all accepted records carry. -/
theorem trees_length_le (acc : List (ℕ × Acc)) (x : Fin (accList (P := P) acc).length → ZMod 2) :
    ((rsOf (accList (P := P) acc) x).flatMap fun r => r.trees.map fun t => (r, t)).length ≤
      (acc.map recCount).sum := by
  rw [List.length_flatMap]
  calc ((rsOf (accList (P := P) acc) x).map fun r => (r.trees.map fun t => (r, t)).length).sum
      ≤ (((accList (P := P) acc).map Prod.snd).map
          fun r => (r.trees.map fun t => (r, t)).length).sum :=
        ((rsOf_sublist _ x).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = (acc.map fun y => (y.2.2.1.2).length).sum := by
        rw [accList_snd, List.map_map]
        congr 1; apply List.map_congr_left; intro y _
        simp [accRel_trees]
    _ ≤ (acc.map recCount).sum := List.sum_le_sum fun y _ => by
        unfold recCount
        have := List.length_le_sum_of_one_le (y.2.2.1.2.map fun t => t.2.nodes.length + 1)
          (fun z hz => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz; omega)
        rwa [List.length_map] at this

omit σ in
theorem sideList_flat_length_le (acc : List (ℕ × Acc)) (ι : Side)
    (x : Fin (accList (P := P) acc).length → ZMod 2) :
    ((rsOf (accList (P := P) acc) x).flatMap fun r => sideList r ι).length ≤
      (acc.map recCount).sum := by
  have := pairs_length_le (P := P) acc ι x
  unfold pairs at this
  rwa [List.length_map] at this

/-! ### Space of Steps 4–5 -/

section Space45

open LapCost

/-- A square root returned by Lemma 5.2: `deg β̂ < d` and `|β̂_j| ≤ 2^B`. -/
def Qβ (d B : ℕ) (o : Option ℤ[X]) : Prop :=
  ∀ β, o = some β → β.degree < d ∧ ∀ j, |β.coeff j| ≤ 2 ^ B

theorem natAbs_coeff_lt {β : ℤ[X]} {B : ℕ} (h : ∀ j, |β.coeff j| ≤ 2 ^ B) (j : ℕ) :
    (β.coeff j).natAbs < 2 ^ (B + 1) := by
  have h1 := h j
  rw [Int.abs_eq_natAbs] at h1
  have : (β.coeff j).natAbs ≤ 2 ^ B := by exact_mod_cast h1
  rw [pow_succ]; have := Nat.one_le_two_pow (n := B); omega

theorem bits_poly_le {β : ℤ[X]} {d B : ℕ} (hd1 : 1 ≤ d) (hd : β.degree < d)
    (hc : ∀ j, |β.coeff j| ≤ 2 ^ B) : Sized.bits β ≤ d * (B + 2) + 1 := by
  show ((List.range (β.natDegree + 1)).map fun i => Sized.bits (β.coeff i)).sum + 1 ≤ _
  have hdeg : β.natDegree + 1 ≤ d := by
    by_cases h0 : β = 0
    · subst h0; simp; omega
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).2 hd; omega
  have := List.sum_le_length_nsmul ((List.range (β.natDegree + 1)).map fun i =>
    Sized.bits (β.coeff i)) (B + 2) (fun z hz => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
      exact bits_int_le (natAbs_coeff_lt hc j))
  rw [List.length_map, List.length_range, smul_eq_mul] at this
  have := Nat.mul_le_mul_right (B + 2) hdeg
  omega

theorem bits_opt_le {d B : ℕ} (hd1 : 1 ≤ d) {o : Option ℤ[X]} (h : Qβ d B o) :
    Sized.bits o ≤ d * (B + 2) + 2 := by
  rcases o with _ | β
  · show 1 + 0 ≤ _; omega
  · obtain ⟨h1, h2⟩ := h β rfl
    have := bits_poly_le hd1 h1 h2
    show 1 + Sized.bits β ≤ _; omega

variable {P : Params} (σ : Setup P)

/-- **Space of one Lemma 5.2 invocation** (`sqrtSideC`): `≤ ⌈K d² B_bit + K⌉`, `B_bit` that of
`mm ≥ |ab|` pairs. -/
theorem sb_sqrtSideC (prim : Primitives) {K : ℝ} (hK : SqrtCostBound prim K) {ι : Side}
    (hS : SideHyp σ ι)
    (hN : 1 ≤ P.N)
    (ab : List (ℤ × ℤ)) (hab : ∀ w ∈ ab, PairOK P.N w) {mm : ℕ} (hmm : ab.length ≤ mm) :
    (sqrtSideC prim σ ι ab).SB (⌈K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N mm : ℝ) + K⌉₊ : ℕ)
      (Qβ P.d (FormField.Bbit P.d P.M P.N mm)) := by
  have hBm := Bbit_mono P.d P.M P.N hN hS.1 hmm
  unfold sqrtSideC
  split
  · exact sb_mono (Comp.sb_pure (Q := Qβ P.d (FormField.Bbit P.d P.M P.N mm))
      fun β h => by cases h) (Nat.zero_le _) fun _ h => h
  · next F hF =>
    obtain ⟨hFH, hM⟩ := formOf_spec hF
    have hd := formOf_d σ hF
    have hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ) := by
      intro i hi
      have hd' := hM.1
      have := hM.2.1 ⟨i, by omega⟩
      simp only at this
      rw [this]; exact hS.2 _
    obtain ⟨-, hsp, hval⟩ := hK.2 F hFH P.N P.M hS.1 hc ab.length (fun ν => ab.get ν)
      (fun ν => hab _ (List.get_mem ab ν))
    rw [hd] at hsp hval
    have hsp' : (sqrtCost prim F P.N P.M ab.length (fun ν => ab.get ν)).space ≤
        ((⌈K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N mm : ℝ) + K⌉₊ : ℕ) : ℕ∞) := by
      have hB' : (FormField.Bbit P.d P.M P.N ab.length : ℝ) ≤ FormField.Bbit P.d P.M P.N mm := by
        exact_mod_cast hBm
      have : K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N ab.length : ℝ) ≤
          K * P.d ^ 2 * FormField.Bbit P.d P.M P.N mm :=
        mul_le_mul_of_nonneg_left hB' (by have := hK.1; positivity)
      have hc' := Nat.le_ceil (K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N mm : ℝ) + K)
      have h2 : ENNReal.ofReal (K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N ab.length : ℝ) + K) ≤
          (((⌈K * P.d ^ 2 * (FormField.Bbit P.d P.M P.N mm : ℝ) + K⌉₊ : ℕ) : ℕ∞) : ℝ≥0∞) := by
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENat.toENNReal_le.1 (hsp.trans h2)
    refine (Comp.sb_charge _ _ _).mono hsp' fun o ho => ?_
    intro β hβ
    rw [ho] at hβ
    obtain ⟨h1, h2⟩ := hval β hβ
    exact ⟨h1, fun j => (h2 j).trans (pow_le_pow_right₀ (by norm_num) hBm)⟩

omit σ in
theorem rs_sum_le (acc : List (ℕ × Acc)) (x : Fin (accList (P := P) acc).length → ZMod 2)
    (f : PRel → ℕ) :
    ((rsOf (accList (P := P) acc) x).map f).sum ≤ (acc.map fun y => f (accRel y.2)).sum := by
  calc ((rsOf (accList (P := P) acc) x).map f).sum
      ≤ (((accList (P := P) acc).map Prod.snd).map f).sum :=
        ((rsOf_sublist _ x).map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ = _ := by rw [accList_snd, List.map_map]; rfl

theorem expCTerms_length_le (y : ℕ × Acc) (ι : Side) :
    (cdExponentTerms (accRel y.2) ι).length ≤ recCount y := by
  unfold cdExponentTerms recCount
  rw [accRel_trees, List.length_flatMap, List.map_map]
  apply List.sum_le_sum
  intro t _
  simp [treeRel]

theorem expGTerms_length_le (y : ℕ × Acc) : (expGTerms (accRel y.2)).length ≤ recCount y := by
  unfold expGTerms recCount
  rw [accRel_trees, List.length_map, List.length_map]
  have := List.length_le_sum_of_one_le (y.2.2.1.2.map fun t => t.2.nodes.length + 1)
    (fun z hz => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz; omega)
  rwa [List.length_map] at this

omit σ in
/-- The facts `sb_yzComp` uses about `T_x`'s relations, from the accepted records. -/
theorem yz_data (acc : List (ℕ × Acc)) (x : Fin (accList (P := P) acc).length → ZMod 2)
    {T mm E : ℕ} (hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w)
    (hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T)
    (hmm : (acc.map recCount).sum ≤ mm) (hTm : mm * T < 2 ^ E) (hTE : T + mm ≤ E) :
    let rs := rsOf (accList (P := P) acc) x
    (∀ ι, ∀ y ∈ rs.flatMap fun r => sideList r ι, y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N) ∧
    (∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T) ∧
    (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E ∧
    (∀ ι, ((rs.flatMap (cdExponentTerms · ι)).map Int.natAbs).sum < 2 ^ E) ∧
    ((rs.flatMap expGTerms).map Int.natAbs).sum < 2 ^ E := by
  intro rs
  have htr : ∀ r ∈ rs, ∀ z ∈ r.trees, ∃ y ∈ acc, ∃ t ∈ y.2.2.1.2, z = (t.1, treeRel t.2) := by
    intro r hr z hz
    obtain ⟨y, hy, rfl⟩ := rs_mem hr
    rw [accRel_trees] at hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    exact ⟨y, hy, t, ht, rfl⟩
  have hsig : ∀ r ∈ rs, ∀ z ∈ r.trees, ∀ nd ∈ z.2.nodes, nd.σ.natAbs < 2 ^ T := by
    intro r hr z hz nd hnd
    obtain ⟨y, hy, t, ht, rfl⟩ := htr r hr z hz
    simp only [treeRel] at hnd
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    exact natAbs_lt_of_bits ((bits_sig_le t.2 hn).trans (hbits y hy t ht))
  have hmmE : mm < 2 ^ E := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨fun ι y hy => ?_, fun r hr z hz => ?_, ?_, fun ι => ?_, ?_⟩
  · have hw : y.1 ∈ pairs rs ι := List.mem_map_of_mem hy
    obtain ⟨y', hy', t, ht, hwt⟩ := pairs_mem acc ι x hw
    obtain ⟨h1, h2, h3, h4, -⟩ := hpair y' hy' t ht y.1 hwt
    omega
  · obtain ⟨y, hy, t, ht, rfl⟩ := htr r hr z hz
    exact natAbs_lt_of_bits ((bits_nrat_le t.2).trans (hbits y hy t ht))
  · have := trees_length_le (P := P) acc x
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (this.trans hmm)) hTm
  · have hlen : (rs.flatMap (cdExponentTerms · ι)).length ≤ mm := by
      rw [List.length_flatMap]
      exact (rs_sum_le acc x _).trans ((List.sum_le_sum fun y _ =>
        expCTerms_length_le y ι).trans hmm)
    have hle : ∀ z ∈ (rs.flatMap (cdExponentTerms · ι)).map Int.natAbs, z ≤ 2 ^ T := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      unfold cdExponentTerms at hu
      obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
      rcases List.mem_append.1 hu with hu | hu
      · rw [List.mem_singleton.1 hu]
        have := Nat.one_le_two_pow (n := T)
        split_ifs <;> simp <;> omega
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hu
        have := hsig r hr w hw nd hnd
        split_ifs <;> simp <;> omega
    have := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, smul_eq_mul] at this
    have h2 : mm * 2 ^ T < 2 ^ E := by
      have : mm * 2 ^ T < 2 ^ mm * 2 ^ T :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
      rw [← pow_add] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := Nat.mul_le_mul_right (2 ^ T) hlen
    omega
  · have hlen : (rs.flatMap expGTerms).length ≤ mm := by
      rw [List.length_flatMap]
      exact (rs_sum_le acc x _).trans ((List.sum_le_sum fun y _ =>
        expGTerms_length_le y).trans hmm)
    have hle : ∀ z ∈ (rs.flatMap expGTerms).map Int.natAbs, z ≤ 1 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      unfold expGTerms at hu
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
      split_ifs <;> simp
    have := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, smul_eq_mul, mul_one] at this
    omega

/-- The `λ` loop's state holds square roots returned by Lemma 5.2. -/
def Ist (d B : ℕ) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) : Prop :=
  ∀ f, st = some f → Qβ d B (some f.2.1) ∧ Qβ d B (some f.2.2)

theorem bits_st_le {d B : ℕ} (hd1 : 1 ≤ d) {st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))}
    (h : Ist d B st) : Sized.bits st ≤ 2 * (d * (B + 2) + 2) + 4 := by
  rcases st with _ | ⟨lam, β₁, β₂⟩
  · show 1 + 0 ≤ _; omega
  · obtain ⟨h1, h2⟩ := h _ rfl
    have b1 := bits_opt_le hd1 h1
    have b2 := bits_opt_le hd1 h2
    have bl : Sized.bits lam ≤ 3 * 1 := bits_vec_le fun _ => le_rfl
    change 1 + Sized.bits β₁ ≤ _ at b1
    change 1 + Sized.bits β₂ ≤ _ at b2
    show 1 + (Sized.bits lam + (Sized.bits β₁ + Sized.bits β₂)) ≤ _
    omega

/-- **One pass of the `λ` loop, space**: two Lemma 5.2 invocations, the first result held. -/
theorem sb_lamPass (prim : Primitives) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) {d B S52 : ℕ} (hd1 : 1 ≤ d)
    (h : ∀ ι, (sqrtSideC prim σ ι (pairs (rsOf L (xvec xs lam)) ι)).SB S52 (Qβ d B))
    (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) (hst : Ist d B st) :
    (lamPass prim σ L xs lam st).SB
      (S52 + ((d * (B + 2) + 2) + (S52 + ((d * (B + 2) + 2) + 0))) : ℕ)
      (Ist d B) := by
  rcases st with _ | f
  · unfold lamPass
    refine sb_bindN (h .one) (fun o ho => bits_opt_le hd1 ho) fun o₁ h₁ => ?_
    refine sb_bindN (h .two) (fun o ho => bits_opt_le hd1 ho) fun o₂ h₂ => ?_
    rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂
    · exact Comp.sb_pure (Q := Ist d B) fun f hf => by cases hf
    · exact Comp.sb_pure (Q := Ist d B) fun f hf => by cases hf
    · exact Comp.sb_pure (Q := Ist d B) fun f hf => by cases hf
    · exact Comp.sb_pure (Q := Ist d B) fun f hf => by cases hf; exact ⟨h₁, h₂⟩
  · exact sb_mono (Comp.sb_pure hst) (Nat.zero_le _) fun _ h => h

/-- **Space of Steps 4–5** for given sizes: Gaussian elimination `C R²`, the stored null vectors
`1 + 3R`, the `λ` loop (state and two Lemma 5.2 invocations), the found square roots and
`yzComp`. -/
theorem sb_step45C_gen (prim : Primitives) {K : ℝ} (hK : SqrtCostBound prim K) (D : SetupData P)
    (zs : List ℕ)
    (acc : List (ℕ × Acc)) {n T mm E : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hd1 : 1 ≤ P.d)
    (hE3 : 3 * n + (FormField.Bbit P.d P.M P.N mm + 1) + 3 ≤ E)
    (hEfd : (2 * P.d + 3) * (2 * n + 2) ≤ E) (hEm : prim.C * n + n + 1 ≤ E) (hdN : P.d ≤ P.N)
    (hBN : P.B < P.N) (hg₀ : D.1.C.g₀ ≤ P.N) (hg₁ : D.1.C.g₁ ≤ P.N) (hT : 1 ≤ T)
    (hTE : T ≤ E) (hTm : mm * T < 2 ^ E) (hTmE : T + mm ≤ E)
    (hS : ∀ ι, SideHyp D.1 ι) (hcd : ∀ ι, (cdS D.1 ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN D.1.C (D.1.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w)
    (hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T)
    (hmm : (acc.map recCount).sum ≤ mm) (hTnE : T + n ≤ E) (hzs : ∀ z ∈ zs, z < 2 ^ T) :
    let B := FormField.Bbit P.d P.M P.N mm
    let S52 := ⌈K * P.d ^ 2 * (B : ℝ) + K⌉₊
    let bo := P.d * (B + 2) + 2
    (step45C prim D zs acc).SB (prim.C * acc.length ^ 2 + ((1 + 3 * acc.length) +
      (((2 * bo + 4) + (S52 + (bo + (S52 + (bo + 0))))) + ((2 * bo + 4) +
        (240 * UE prim.C E + 2 * ((primesB (P := P)).length * (n + 1) + 1) +
          2 * (mm * (T + 1) + 1) + 2 * (mm * (n + 1) + 1) + 2 * (mm * (n + 1) + 1))))) : ℕ)
      (fun _ => True) := by
  intro B S52 bo
  have hN1 : 1 ≤ P.N := by omega
  have hlen : (accList (P := P) acc).length = acc.length := List.length_map _
  have hside : ∀ (xs : Fin 3 → Fin (accList (P := P) acc).length → ZMod 2)
      (lam : Fin 3 → ZMod 2) (ι : Side),
      (sqrtSideC prim D.1 ι (pairs (rsOf (accList (P := P) acc) (xvec xs lam)) ι)).SB S52
        (Qβ P.d B) := fun xs lam ι =>
    sb_sqrtSideC D.1 prim hK (hS ι) hN1 _
      (fun w hw => by
        obtain ⟨y, hy, t, ht, hwt⟩ := pairs_mem acc ι _ hw
        exact hpair y hy t ht w hwt)
      ((pairs_length_le (P := P) acc ι _).trans hmm)
  have hg : (gaussC prim (storedV (P := P) acc (D.2.1.1 - 3))).SB
      (prim.C * acc.length ^ 2 : ℕ)
      (· = Gauss.gaussKernel (storedV (P := P) acc (D.2.1.1 - 3))) := by
    unfold gaussC; rw [← hlen]; exact Comp.sb_charge _ _ _
  unfold step45C
  refine sb_bindN (b := 1 + 3 * acc.length) hg (fun ok _ => ?_) fun ok _ => ?_
  · rcases ok with _ | xs
    · show 1 + 0 ≤ _; omega
    · have : Sized.bits xs ≤ 3 * ((accList (P := P) acc).length * 1) :=
        bits_vec_le fun i => bits_vec_le fun _ => le_rfl
      show 1 + Sized.bits xs ≤ _
      have h3 : 3 * ((accList (P := P) acc).length * 1) = 3 * acc.length := by rw [hlen]; ring
      omega
  rcases ok with _ | xs
  · exact sb_mono (Comp.sb_pure trivial) (Nat.zero_le _) fun _ h => h
  dsimp only
  have hit := Comp.sb_iterate (step := lamPass prim D.1 (accList (P := P) acc) xs) (Ist P.d B)
    (((2 * bo + 4) + (S52 + (bo + (S52 + (bo + 0)))) : ℕ)) (fun lam st hst =>
      ⟨(S52 + (bo + (S52 + (bo + 0))) : ℕ), by
        have := bits_st_le hd1 hst
        exact_mod_cast (show Sized.bits st + (S52 + (bo + (S52 + (bo + 0)))) ≤
          (2 * bo + 4) + (S52 + (bo + (S52 + (bo + 0)))) by omega),
       sb_lamPass D.1 prim _ xs lam hd1 (hside xs lam) st hst⟩) lambdas none
    (fun f hf => by cases hf)
  refine sb_bindN hit (fun st hst => bits_st_le hd1 hst) fun found hfound => ?_
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact sb_mono (Comp.sb_pure trivial) (Nat.zero_le _) fun _ h => h
  obtain ⟨hq₁, hq₂⟩ := hfound _ rfl
  obtain ⟨-, hc₁⟩ := hq₁ β₁ rfl
  obtain ⟨-, hc₂⟩ := hq₂ β₂ rfl
  obtain ⟨d1, d2, d3, d4, d5⟩ := yz_data (P := P) acc (xvec xs lam) hpair hbits hmm hTm hTmE
  have hyz := sb_yzComp prim D.1 (nb := B + 1) hN hNn hE hE3 hEfd hEm hdN hBN hg₀ hg₁ hT hTE
    hTnE zs (acc.map Prod.fst) hzs (accList (P := P) acc) xs lam β₁ β₂ hcd hcf
    (fun j => ⟨natAbs_coeff_lt hc₁ j, natAbs_coeff_lt hc₂ j⟩) d1 d2 d3 d4 d5
  have l1 := trees_length_le (P := P) acc (xvec xs lam)
  have l2 := sideList_flat_length_le (P := P) acc .one (xvec xs lam)
  have l3 := sideList_flat_length_le (P := P) acc .two (xvec xs lam)
  have m1 := Nat.mul_le_mul_right (T + 1) (l1.trans hmm)
  have m2 := Nat.mul_le_mul_right (n + 1) (l2.trans hmm)
  have m3 := Nat.mul_le_mul_right (n + 1) (l3.trans hmm)
  exact sb_mono (sb_withTime _ hyz) (by omega) fun _ h => h

end Space45

/-! ### Space numerics (PDF p. 47) -/

/-- The real arithmetic of the space sum: every term is `≤ c ℓ⁶ a² x l` with
`a = L_N(1/3, 18.1)`, `x = exp((ln ln N)²)`, `l = L_N(1/3, 0.1)`, `ℓ = ln N`. -/
theorem space_real {C K ℓ a x l R mm n T Bb d nB s E : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a) (hx : 1 ≤ x) (hl : 1 ≤ l) (hR0 : 0 ≤ R) (hR : R ≤ a)
    (_hmm0 : 0 ≤ mm) (hmm : mm ≤ 8 * ℓ * a * x) (hBb0 : 0 ≤ Bb) (hBb : Bb ≤ 114 * ℓ ^ 4 * a * x)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * l) (hn0 : 0 ≤ n) (hn : n ≤ 4 * ℓ) (hd0 : 0 ≤ d) (hd : d ≤ ℓ)
    (_hnB0 : 0 ≤ nB) (hnB : nB ≤ 10 ^ 9 * a) (hs0 : 0 ≤ s) (hs : s ≤ K * d ^ 2 * Bb + K + 1)
    (hE : E = 3 * n + (Bb + 1) + 3 + (2 * d + 3) * (2 * n + 2) + C * n + n + 1 + T + mm +
      mm * T + 2) :
    C * R ^ 2 + ((1 + 3 * R) + (((2 * (d * (Bb + 2) + 2) + 4) + (s + ((d * (Bb + 2) + 2) +
      (s + ((d * (Bb + 2) + 2) + 0))))) + ((2 * (d * (Bb + 2) + 2) + 4) +
        (240 * ((C + 1) ^ 2 * (E + 1)) + 2 * (nB * (n + 1) + 1) + 2 * (mm * (T + 1) + 1) +
          2 * (mm * (n + 1) + 1) + 2 * (mm * (n + 1) + 1))))) ≤
      (C + 10 ^ 11 + 300 * K + 240 * (C + 1) ^ 2 * (220 + 4 * C)) *
        (ℓ ^ 6 * (a ^ 2 * x * l)) := by
  set W := ℓ ^ 4 * (a * x * l) with hWdef
  set Z := ℓ ^ 6 * (a ^ 2 * x * l) with hZdef
  have hℓ4 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ (by norm_num)
  have hℓ2 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have hℓ1 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hax : 1 ≤ a * x := one_le_mul_of_one_le_of_one_le ha hx
  have haxl : 1 ≤ a * x * l := one_le_mul_of_one_le_of_one_le hax hl
  have h4W : ℓ ^ 4 ≤ W := le_mul_of_one_le_right (by positivity) haxl
  have hW1 : 1 ≤ W := hℓ1.trans h4W
  have hℓW : ℓ ≤ W := hℓ4.trans h4W
  have hℓ2W : ℓ ^ 2 ≤ W := hℓ2.trans h4W
  have haW : a ≤ W := by
    have h1 : a ≤ a * x * l := by
      have := le_mul_of_one_le_right (show 0 ≤ a by linarith) (one_le_mul_of_one_le_of_one_le hx hl)
      linarith [show a * (x * l) = a * x * l by ring]
    exact h1.trans (le_mul_of_one_le_left (by positivity) hℓ1)
  have hlW : l ≤ W := by
    have h1 : l ≤ a * x * l := le_mul_of_one_le_left (by linarith) hax
    exact h1.trans (le_mul_of_one_le_left (by positivity) hℓ1)
  have hℓax : ℓ * a * x ≤ W := by
    have h1 : ℓ * (a * x) ≤ ℓ ^ 4 * (a * x) := mul_le_mul_of_nonneg_right hℓ4 (by positivity)
    have h2 : ℓ ^ 4 * (a * x) ≤ ℓ ^ 4 * (a * x * l) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl) (by positivity)
    linarith [show ℓ * a * x = ℓ * (a * x) by ring]
  have hℓaxl : ℓ * a * x * l ≤ W := by
    have h1 : ℓ * (a * x * l) ≤ ℓ ^ 4 * (a * x * l) :=
      mul_le_mul_of_nonneg_right hℓ4 (by positivity)
    linarith [show ℓ * a * x * l = ℓ * (a * x * l) by ring]
  have hℓ2ax : ℓ ^ 2 * a * x ≤ W := by
    have h1 : ℓ ^ 2 * (a * x) ≤ ℓ ^ 4 * (a * x) := mul_le_mul_of_nonneg_right hℓ2 (by positivity)
    have h2 : ℓ ^ 4 * (a * x) ≤ ℓ ^ 4 * (a * x * l) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl) (by positivity)
    linarith [show ℓ ^ 2 * a * x = ℓ ^ 2 * (a * x) by ring]
  have hℓ4ax : ℓ ^ 4 * a * x ≤ W := by
    have h2 : ℓ ^ 4 * (a * x) ≤ ℓ ^ 4 * (a * x * l) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl) (by positivity)
    linarith [show ℓ ^ 4 * a * x = ℓ ^ 4 * (a * x) by ring]
  have hBW : Bb ≤ 114 * W := by linarith [show 114 * ℓ ^ 4 * a * x = 114 * (ℓ ^ 4 * a * x) by ring]
  have hmW : mm ≤ 8 * W := by linarith [show 8 * ℓ * a * x = 8 * (ℓ * a * x) by ring]
  have hmT : mm * T ≤ 16 * W := by
    have := mul_le_mul hmm hT hT0 (by positivity)
    linarith [show 8 * ℓ * a * x * (2 * l) = 16 * (ℓ * a * x * l) by ring]
  have hdn : (2 * d + 3) * (2 * n + 2) ≤ 50 * W := by
    have h1 : 2 * d + 3 ≤ 5 * ℓ := by linarith
    have h2 : 2 * n + 2 ≤ 10 * ℓ := by linarith
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show 5 * ℓ * (10 * ℓ) = 50 * ℓ ^ 2 by ring]
  have hCn : C * n ≤ C * (4 * W) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hEW : E + 1 ≤ (220 + 4 * C) * W := by
    rw [hE]; linarith [show C * (4 * W) = 4 * (C * W) by ring,
      show (220 + 4 * C) * W = 220 * W + 4 * (C * W) by ring]
  set Cc := (C + 1) ^ 2 * (220 + 4 * C)
  have hCc : 0 ≤ Cc := by positivity
  have hU : (C + 1) ^ 2 * (E + 1) ≤ Cc * W := by
    have := mul_le_mul_of_nonneg_left hEW (show 0 ≤ (C + 1) ^ 2 by positivity)
    linarith [show (C + 1) ^ 2 * ((220 + 4 * C) * W) = Cc * W by ring]
  have hnBn : nB * (n + 1) ≤ 5 * 10 ^ 9 * (ℓ * W) := by
    have h1 := mul_le_mul hnB (show n + 1 ≤ 5 * ℓ by linarith) (by positivity) (by positivity)
    have h2 : a * ℓ ≤ W * ℓ := mul_le_mul_of_nonneg_right haW (by linarith)
    linarith [show 10 ^ 9 * a * (5 * ℓ) = 5 * 10 ^ 9 * (a * ℓ) by ring,
      show W * ℓ = ℓ * W by ring]
  have hmT1 : mm * (T + 1) ≤ 24 * W := by linarith [show mm * (T + 1) = mm * T + mm by ring]
  have hmn : mm * (n + 1) ≤ 40 * W := by
    have := mul_le_mul hmm (show n + 1 ≤ 5 * ℓ by linarith) (by positivity) (by positivity)
    linarith [show 8 * ℓ * a * x * (5 * ℓ) = 40 * (ℓ ^ 2 * a * x) by ring]
  have hbo : d * (Bb + 2) + 2 ≤ 118 * (ℓ * W) := by
    have := mul_le_mul hd (show Bb + 2 ≤ 116 * W by linarith) (by positivity) (by positivity)
    have : 2 ≤ 2 * (ℓ * W) := by linarith [one_le_mul_of_one_le_of_one_le hℓ hW1]
    linarith [show ℓ * (116 * W) = 116 * (ℓ * W) by ring]
  have hs' : s ≤ (115 * K + 1) * (ℓ ^ 2 * W) := by
    have h1 : d ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hd0 hd 2
    have h2 : K * d ^ 2 * Bb ≤ K * ℓ ^ 2 * (114 * W) := by gcongr
    have h3 : 1 ≤ ℓ ^ 2 * W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) hW1
    have h4 : K ≤ K * (ℓ ^ 2 * W) := le_mul_of_one_le_right hK h3
    linarith [show K * ℓ ^ 2 * (114 * W) = 114 * (K * (ℓ ^ 2 * W)) by ring,
      show (115 * K + 1) * (ℓ ^ 2 * W) = 115 * (K * (ℓ ^ 2 * W)) + ℓ ^ 2 * W by ring]
  have hZ : ℓ ^ 2 * W ≤ Z := by
    have : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ ℓ ^ 6 * x * l by positivity)
    linarith [show ℓ ^ 2 * W = ℓ ^ 6 * x * l * a by rw [hWdef]; ring,
      show Z = ℓ ^ 6 * x * l * a ^ 2 by rw [hZdef]; ring]
  have hZ2 : a ^ 2 ≤ Z := by
    have : 1 ≤ ℓ ^ 6 * (x * l) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ)
      (one_le_mul_of_one_le_of_one_le hx hl)
    have := le_mul_of_one_le_right (show 0 ≤ a ^ 2 by positivity) this
    linarith [show a ^ 2 * (ℓ ^ 6 * (x * l)) = Z by rw [hZdef]; ring]
  have hR2 : C * R ^ 2 ≤ C * Z := by
    have : R ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hR0 hR 2
    exact mul_le_mul_of_nonneg_left (this.trans hZ2) hC
  have hℓ2W1 : 1 ≤ ℓ ^ 2 * W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) hW1
  have hℓWl : ℓ * W ≤ ℓ ^ 2 * W :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hℓ two_ne_zero) (by linarith)
  have hWl : W ≤ ℓ ^ 2 * W := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hℓ)
  have hsZ : s ≤ 115 * (K * Z) + Z := by
    have := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 115 * K + 1 by positivity)
    linarith [show (115 * K + 1) * Z = 115 * (K * Z) + Z by ring]
  have hUZ : (C + 1) ^ 2 * (E + 1) ≤ Cc * Z :=
    hU.trans (mul_le_mul_of_nonneg_left (hWl.trans hZ) hCc)
  have hWZ : W ≤ Z := hWl.trans hZ
  have hℓWZ : ℓ * W ≤ Z := hℓWl.trans hZ
  have hZ1 : 1 ≤ Z := hℓ2W1.trans hZ
  have hRZ : R ≤ Z := hR.trans (haW.trans hWZ)
  set bo := d * (Bb + 2) + 2
  have hboZ : bo ≤ 118 * Z := by linarith only [hbo, hℓWZ]
  have hRHS : (C + 10 ^ 11 + 300 * K + 240 * (C + 1) ^ 2 * (220 + 4 * C)) * Z =
      C * Z + 10 ^ 11 * Z + 300 * (K * Z) + 240 * (Cc * Z) := by simp only [Cc]; ring
  rw [hRHS]
  linarith only [hR2, hRZ, hZ1, hboZ, hsZ, hUZ, hnBn, hℓWZ, hmT1, hmn, hWZ, hs0,
    mul_nonneg hK (show 0 ≤ Z by linarith)]

/-- The parameter sizes the space bound uses: `2G ≤ N`, `B < N`, `B ≤ e^{20} L_N(1/3, 18)`. -/
theorem setup_sizes {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    2 * P.G ≤ P.N ∧ P.B < P.N ∧ (P.B : ℝ) ≤ exp 20 * L13 P.N 18 := by
  have hN4 := hP.four_le_N
  have hNpos : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by omega)
  have hlogN := hL.logN
  have hG : 2 * P.G ≤ P.N := by
    have h := Params.two_G_le hP hL
    have hpos : (0 : ℝ) < 2 * P.G + 1 := by positivity
    have h1 : log (2 * P.G + 1) ≤ log P.N := by
      linarith [log_nonneg (show (1 : ℝ) ≤ P.N by exact_mod_cast (show 1 ≤ P.N by omega))]
    have h2 : (2 * (P.G : ℝ) + 1) ≤ P.N := (log_le_log_iff hpos hNpos).1 h1
    have : 2 * (P.G : ℝ) ≤ P.N := by linarith
    exact_mod_cast this
  obtain ⟨-, hB1, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, e2, e1, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hlam := hL.lam
  have hΛ : 18 * Lambda13 (P.N : ℝ) + 20 < log P.N := by
    rw [e1, e2]
    have : (10 ^ 6 : ℝ) * 10 ^ 6 ≤ Ups (P.N : ℝ) * Ups (P.N : ℝ) := by nlinarith
    nlinarith
  have hBe : (P.B : ℝ) ≤ exp (18 * Lambda13 (P.N : ℝ) + 20) := by
    rw [← exp_log hB0]; exact exp_le_exp.2 hB1
  refine ⟨hG, ?_, ?_⟩
  · have : (P.B : ℝ) < P.N := by
      calc (P.B : ℝ) ≤ exp (18 * Lambda13 (P.N : ℝ) + 20) := hBe
        _ < exp (log P.N) := exp_lt_exp.2 hΛ
        _ = P.N := exp_log hNpos
    exact_mod_cast this
  · calc (P.B : ℝ) ≤ exp (18 * Lambda13 (P.N : ℝ) + 20) := hBe
      _ = exp 20 * L13 P.N 18 := by rw [L13, ← exp_add]; ring_nf

theorem lg_le_four_log {m : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ log (m : ℝ)) :
    (lg m : ℝ) ≤ 4 * log m := by
  have hs : 1 ≤ m.size := Nat.size_pos.2 hm
  have hlg : lg m = m.size := max_eq_right hs
  have h2 : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.1 (by omega)
  have h2' : ((m.size - 1 : ℕ) : ℝ) * log 2 ≤ log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have hlog2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  rw [hlg]
  have : ((m.size - 1 : ℕ) : ℝ) = (m.size : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
  rw [this] at h2'
  have h0 : (0 : ℝ) ≤ (m.size : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m.size := by exact_mod_cast hs
    linarith
  nlinarith

/-- What Steps 4–5 use about their input on **every** coin sequence (for the worst-case space),
each a fact of Steps 1–3's output on every coin sequence:
* `g_le`: `g₀, g₁ ≤ N` (`G ≤ g₀, g₁ ≤ 2G`, Step 1);
* `coeff_le`: the coefficients of `f_ι` satisfy `|c_i| ≤ 2M` (Lemma 4.2(1));
* `len`, `rtot`: at most `R_tot ≤ L_N(1/3, 18.1)` accepted records;
* `trees`: every record has `2 r₀` trees, each with `DescCtx.TreeOKAll` (at most
  `exp((ln ln N)²)` nodes, at most `L_N(1/3, 0.1)` bits) and every pair primitive in `[1, N]²`;
* `zs_lt`: the sealed array holds `z_m < 2^{⌈L_N(1/3, 0.1)⌉}` (on every coin sequence Step 3's
  §2.1 uniform draw of `z_m` is bounded only in bits, `z_m < 2^{C lg N + 1}`; `z_m < N` holds
  almost surely). -/
structure Step45HypAll {P : Params} (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    Prop where
  g_le : D.1.C.g₀ ≤ P.N ∧ D.1.C.g₁ ≤ P.N
  coeff_le : ∀ ι i, |D.1.C.coeff (D.1.X.vec ι) i| ≤ 2 * (P.M : ℤ)
  len : acc.length ≤ D.2.1.1
  rtot : (D.2.1.1 : ℝ) ≤ L13 P.N 18.1
  trees : ∀ x ∈ acc, x.2.2.1.2.length = 2 * P.r0 ∧ ∀ y ∈ x.2.2.1.2,
    D.1.X.TreeOKAll y.2 ∧ ∀ w ∈ DescCtx.treePairs y.2, PairOK P.N w
  zs_lt : ∀ z ∈ zs, z < 2 ^ ⌈L13 P.N 0.1⌉₊

/-- **The space sum of Steps 4–5 is `≤ L_N(1/3, 37.3)`** (PDF p. 47), from the sizes:
`R ≤ L_N(1/3, 18.1)`, `mm ≤ 8 ℓ L_N(1/3,18.1) X`, `B_bit ≤ 114 ℓ⁴ L_N(1/3,18.1) X`,
`T ≤ 2 L_N(1/3,0.1)`,
`lg N ≤ 4ℓ`, `d ≤ ℓ`, `π(B) ≤ 10⁹ L_N(1/3,18.1)` (`ℓ = ln N`, `X = exp((ln ln N)²)`). -/
theorem space_total (C : ℕ) {K : ℝ} (hK0 : 0 ≤ K) {N R mm n T Bb d nB E : ℕ}
    (hℓ : 1 ≤ log (N : ℝ)) (hΛ : 0 ≤ Lambda13 (N : ℝ))
    (hpoly : (C + 10 ^ 11 + 300 * K + 240 * (C + 1) ^ 2 * (220 + 4 * C)) *
      (log (N : ℝ) + 1) ^ 6 ≤ exp (0.99 * Lambda13 (N : ℝ)))
    (hx1 : 1 ≤ exp (log (log (N : ℝ)) ^ 2))
    (hX : exp (log (log (N : ℝ)) ^ 2) ≤ exp (1e-5 * Lambda13 N))
    (hR : (R : ℝ) ≤ L13 N 18.1)
    (hmm : (mm : ℝ) ≤ 8 * log (N : ℝ) * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2))
    (hBb : (Bb : ℝ) ≤ 114 * log (N : ℝ) ^ 4 * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2))
    (hT : (T : ℝ) ≤ 2 * L13 N 0.1) (hn : (n : ℝ) ≤ 4 * log (N : ℝ))
    (hd : (d : ℝ) ≤ log (N : ℝ)) (hnB : (nB : ℝ) ≤ 10 ^ 9 * L13 N 18.1)
    (hE : E = 3 * n + (Bb + 1) + 3 + (2 * d + 3) * (2 * n + 2) + C * n + n + 1 + T + mm +
      mm * T + 2) :
    C * R ^ 2 + ((1 + 3 * R) + (((2 * (d * (Bb + 2) + 2) + 4) +
      (⌈K * d ^ 2 * (Bb : ℝ) + K⌉₊ + ((d * (Bb + 2) + 2) + (⌈K * d ^ 2 * (Bb : ℝ) + K⌉₊ +
      ((d * (Bb + 2) + 2) + 0))))) + ((2 * (d * (Bb + 2) + 2) + 4) +
      (240 * UE C E + 2 * (nB * (n + 1) + 1) + 2 * (mm * (T + 1) + 1) +
        2 * (mm * (n + 1) + 1) + 2 * (mm * (n + 1) + 1))))) ≤ ⌈L13 (N : ℝ) 37.3⌉₊ := by
  have ha1 : 1 ≤ L13 N 18.1 := one_le_exp (by positivity)
  have hl1 : 1 ≤ L13 N 0.1 := one_le_exp (by positivity)
  have hs : (⌈K * d ^ 2 * (Bb : ℝ) + K⌉₊ : ℝ) ≤ K * d ^ 2 * Bb + K + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have key := space_real (C := C) (K := K) (ℓ := log (N : ℝ)) (a := L13 N 18.1)
    (x := exp (log (log (N : ℝ)) ^ 2)) (l := L13 N 0.1)
    (R := R) (mm := mm) (n := n) (T := T) (Bb := Bb) (d := d) (nB := nB)
    (s := ⌈K * d ^ 2 * (Bb : ℝ) + K⌉₊) (E := E)
    (Nat.cast_nonneg _) hK0 hℓ ha1 hx1 hl1 (Nat.cast_nonneg _) hR (Nat.cast_nonneg _) hmm
    (Nat.cast_nonneg _) hBb (Nat.cast_nonneg _) hT (Nat.cast_nonneg _) hn (Nat.cast_nonneg _)
    hd (Nat.cast_nonneg _) hnB (Nat.cast_nonneg _) hs (by rw [hE]; push_cast; ring)
  have hax : L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) * L13 N 0.1 ≤ L13 N 36.31 := by
    have hxL : exp (log (log (N : ℝ)) ^ 2) ≤ L13 N 0.01 := hX.trans (exp_le_exp.2 (by nlinarith))
    have : L13 N 18.1 ^ 2 = L13 N 36.2 := by rw [sq, L13_mul]; norm_num
    rw [this]
    calc L13 N 36.2 * exp (log (log (N : ℝ)) ^ 2) * L13 N 0.1
        ≤ L13 N 36.2 * L13 N 0.01 * L13 N 0.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxL (L13_pos _ _).le)
            (L13_pos _ _).le
      _ = L13 N 36.31 := by rw [L13_mul, L13_mul]; norm_num
  set cst : ℝ := C + 10 ^ 11 + 300 * K + 240 * (C + 1) ^ 2 * (220 + 4 * C)
  have hcst : cst * log (N : ℝ) ^ 6 ≤ exp (0.99 * Lambda13 (N : ℝ)) := by
    have h1 : log (N : ℝ) ^ 6 ≤ (log (N : ℝ) + 1) ^ 6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 6
    have : 0 ≤ cst := by positivity
    exact (mul_le_mul_of_nonneg_left h1 this).trans hpoly
  have hfin : cst * (log (N : ℝ) ^ 6 *
      (L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) * L13 N 0.1)) ≤ L13 N 37.3 := by
    calc _ = (cst * log (N : ℝ) ^ 6) *
          (L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) * L13 N 0.1) := by ring
      _ ≤ exp (0.99 * Lambda13 (N : ℝ)) * L13 N 36.31 :=
          mul_le_mul hcst hax (by positivity) (by positivity)
      _ = L13 N 37.3 := by
          show exp (0.99 * Lambda13 (N : ℝ)) * exp (36.31 * Lambda13 (N : ℝ)) =
            exp (37.3 * Lambda13 (N : ℝ))
          rw [← exp_add]; ring_nf
  have htot := key.trans hfin
  have hc := Nat.le_ceil (L13 (N : ℝ) 37.3)
  unfold UE
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith

/-- **Worst-case space of Steps 4–5** (PDF p. 47): "Step 4 performs Gaussian elimination in
`O(R_tot²) ≤ L_N(1/3, 37)` space and calls Lemma 5.2 … in space `≤ L_N(1/3, 19)`"; with the
`λ` loop's state and the §2.1 arithmetic of `Y, Z, gcd(Z − Y, N)`, `≤ L_N(1/3, 37.3)`. -/
theorem step45C_sb_P (prim : Primitives) {K : ℝ} (hK : SqrtCostBound prim K) {P : Params}
    (hP : P.Spec)
    (hL : LargeN P.N)
    (hpoly : (prim.C + 10 ^ 11 + 300 * K + 240 * (prim.C + 1) ^ 2 * (220 + 4 * prim.C)) *
      (log (P.N : ℝ) + 1) ^ 6 ≤ exp (0.99 * Lambda13 (P.N : ℝ)))
    (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) (hH : Step45HypAll D zs acc) :
    (PhaseC.step45C prim D zs acc).SB (⌈L13 P.N 37.3⌉₊ : ℕ∞) (fun _ => True) := by
  set cst : ℝ := prim.C + 10 ^ 11 + 300 * K + 240 * (prim.C + 1) ^ 2 * (220 + 4 * prim.C)
  set N := P.N with hNdef
  have hXN : D.1.X.C.N = N := by show D.1.C.P.N = N; rw [D.1.hP]
  obtain ⟨hd1, hdl, hM1, hMN, hr0, hX, hlog, hlam⟩ := param_sizes hP hL
  obtain ⟨hG, hBN, hBr⟩ := setup_sizes hP hL
  have hN4 : 4 ≤ N := hP.four_le_N
  -- the data facts
  have hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w := by
    intro y hy t ht w hw
    exact ((hH.trees y hy).2 t ht).2 w hw
  set T := ⌈L13 N 0.1⌉₊ with hTdef
  have hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T := by
    intro y hy t ht
    have := ((hH.trees y hy).2 t ht).1.2.1
    rw [hXN] at this
    exact_mod_cast this.trans (Nat.le_ceil _)
  set mm := (acc.map recCount).sum with hmmdef
  have hcnt := recCount_sum_le acc P.r0 (exp (log (log (N : ℝ)) ^ 2))
    (fun y hy => ⟨(hH.trees y hy).1, fun t ht => by
      have := ((hH.trees y hy).2 t ht).1.1
      rw [hXN] at this; exact this⟩)
  set n := lg N with hndef
  have hNn : P.N < 2 ^ n := LapCost.lt_two_pow_lg N
  set Bb := FormField.Bbit P.d P.M P.N mm with hBbdef
  set E := 3 * n + (Bb + 1) + 3 + (2 * P.d + 3) * (2 * n + 2) + prim.C * n + n + 1 + T + mm +
    mm * T + 2 with hEdef
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [hTdef, Nat.ceil_eq_zero] at h; linarith [L13_pos (N : ℝ) 0.1]
  have hdN : P.d ≤ P.N := by
    have : (P.d : ℝ) ≤ N := by
      have := add_one_le_exp (log (N : ℝ))
      rw [exp_log (by positivity)] at this; linarith
    exact_mod_cast this
  have hCN : D.1.C.P = P := D.1.hP
  have hS : ∀ ι, SideHyp D.1 ι := fun ι => ⟨hM1, hH.coeff_le ι⟩
  have hcoef : ∀ ι i, (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ 2 * P.N := fun ι i => by
    have h := hH.coeff_le ι i
    rw [Int.abs_eq_natAbs] at h
    have : (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ 2 * P.M := by exact_mod_cast h
    omega
  have hcd : ∀ ι, (cdS D.1 ι).natAbs ≤ 2 * P.N := fun ι => by
    unfold cdS DescCtx.cds PolyCtx.cd; exact hcoef ι _
  have hcf : ∀ ι i, (cfN D.1.C (D.1.X.vec ι) i).natAbs ≤ 2 * P.N := fun ι i => by
    unfold cfN; split
    · exact hcoef ι _
    · simp
  have hEle : mm * T ≤ E := by omega
  have hTm : mm * T < 2 ^ E := lt_of_le_of_lt hEle Nat.lt_two_pow_self
  have hg := hH.g_le
  have hgen := sb_step45C_gen (P := P) prim hK D zs acc (n := n) (T := T) (mm := mm) (E := E)
    (by omega) hNn (by omega) hd1 (by omega) (by omega) (by omega) hdN hBN (by omega)
    (by omega) hT1 (by omega) hTm (by omega) hS hcd hcf hpair hbits le_rfl (by omega) hH.zs_lt
  refine sb_mono hgen ?_ fun _ h => h
  -- the numerics
  set ℓ := log (N : ℝ)
  set a := L13 N 18.1
  set x := exp (log (log (N : ℝ)) ^ 2)
  set l := L13 N 0.1
  set Λ := Lambda13 (N : ℝ)
  have hΛ : 0 ≤ Λ := by linarith
  have ha1 : 1 ≤ a := one_le_exp (by positivity)
  have hx1 : 1 ≤ x := one_le_exp (sq_nonneg _)
  have hl1 : 1 ≤ l := one_le_exp (by positivity)
  have hℓ : 1 ≤ ℓ := by linarith
  have hR : (acc.length : ℝ) ≤ a := le_trans (by exact_mod_cast hH.len) hH.rtot
  have hmm' : (mm : ℝ) ≤ 8 * ℓ * a * x := by
    have h1 : (P.r0 : ℝ) * (x + 1) ≤ 2 * ℓ * (2 * x) :=
      mul_le_mul hr0 (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ acc.length by positivity)
    have h3 : (acc.length : ℝ) * (2 * ℓ * (2 * x)) ≤ a * (2 * ℓ * (2 * x)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    calc (mm : ℝ) ≤ acc.length * (2 * P.r0 * (x + 1)) := hcnt
      _ = 2 * (acc.length * (P.r0 * (x + 1))) := by ring
      _ ≤ 2 * (a * (2 * ℓ * (2 * x))) := by linarith
      _ = 8 * ℓ * a * x := by ring
  have hBb : (Bb : ℝ) ≤ 114 * ℓ ^ 4 * a * x := by
    have h := Bbit_le hP hL (Nat.cast_nonneg acc.length) (mm := mm) hcnt
    have : (acc.length : ℝ) + 1 ≤ 2 * a := by linarith
    calc (Bb : ℝ) ≤ 57 * ℓ ^ 4 * (acc.length + 1) * x := h
      _ ≤ 57 * ℓ ^ 4 * (2 * a) * x := by gcongr
      _ = _ := by ring
  have hT' : (T : ℝ) ≤ 2 * l := by
    have : (T : ℝ) < l + 1 := by rw [hTdef]; exact Nat.ceil_lt_add_one (L13_pos _ _).le
    linarith
  have hn' : (n : ℝ) ≤ 4 * ℓ := lg_le_four_log (by omega) hℓ
  have hd' : (P.d : ℝ) ≤ ℓ := by linarith
  have hnB : ((primesB (P := P)).length : ℝ) ≤ 10 ^ 9 * a := by
    classical
    have h1 : (primesB (P := P)).length ≤ P.B + 1 := by
      unfold primesB
      rw [Finset.length_sort]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (exp 20 : ℝ) ≤ 10 ^ 9 / 2 := by
      have := Real.exp_one_lt_d9
      calc exp (20 : ℝ) = exp 1 ^ 20 := by rw [← exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 20 := pow_le_pow_left₀ (exp_pos 1).le this.le 20
        _ ≤ 10 ^ 9 / 2 := by norm_num
    have h3 : L13 N 18 ≤ a := L13_mono_arg hΛ (by norm_num)
    have h4 : (h1.trans le_rfl : (primesB (P := P)).length ≤ P.B + 1) = h1 := rfl
    have : ((primesB (P := P)).length : ℝ) ≤ P.B + 1 := by exact_mod_cast h1
    nlinarith [exp_pos (20 : ℝ)]
  exact space_total prim.C (le_trans (by norm_num) hK.1) hℓ hΛ hpoly hx1 hX hR hmm' hBb hT' hn' hd'
    hnB rfl

theorem step45C_sb (prim : Primitives) : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (D : SetupData (Params.ofN N)) (zs : List ℕ) (acc : List (ℕ × Acc)),
    Step45HypAll D zs acc →
    (PhaseC.step45C prim D zs acc).SB (⌈L13 N 37.3⌉₊ : ℕ∞) (fun _ => True) := by
  obtain ⟨K, hK⟩ := exists_sqrtCostBound prim
  obtain ⟨N₂, hnum⟩ := Filter.eventually_atTop.1
    ((polylog_le_L13 (prim.C + 10 ^ 11 + 300 * K + 240 * (prim.C + 1) ^ 2 * (220 + 4 * prim.C))
      6 (show (0 : ℝ) < 0.99 by norm_num)).and eventually_LargeN)
  refine ⟨N₂, fun N hN hSS D zs acc hH => ?_⟩
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  obtain ⟨hpoly, hL⟩ := hnum N hN
  exact step45C_sb_P prim ⟨hK.1, hK.2⟩ hP hL hpoly D zs acc hH

end PhaseC

end IntegerFactorization
