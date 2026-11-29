import IntegerFactorization.Sec6.TreeMassC

/-!
# Failure localization over `Comp` (Lemma 4.6(2), PDF p. 40): the toolkit

The proof of Lemma 4.6(2) (PDF p. 40) localizes `DescentTree(q₀) = FAIL` along the tree: "If
`DescentTree(q₀)` outputs `FAIL`, some node `r ≤ r_max` of a chain of nice picks goes bad" — a
union bound over the children, each child's failure bounded by the failure mass below it. For the
exact tree this is `Sec6/Lemma46Tree.lean` (`DOut.pfail_bindD_le`, `pfail_seqList_le`,
`expect_ok_le`, `pfail_kids_le`). Here the same steps for the capped program over `Comp`:

* `Comp.AllOut c P`: every output of `c` (on every coin sequence) satisfies `P`; `allOut_bind`,
  `allOut_capLoop`, `allOut_trialLoopC`.
* `Comp.fail_bindDC_le` (and `_real`, `_const`): `Pr[c >>=_D f = FAIL] ≤ Pr[c = FAIL] +
  ∑_k Pr[c = ok a, key a = k] · b k` when `Pr[f a = FAIL] ≤ b (key a)` on the outputs of `c`;
  `Comp.fail_seqC_le` (the union bound over a list of children).
* `DescCtx.allOut_nodeTrialC`, `allOut_rootTrialC`: what an accepted trial carries (the pair
  `a ∈ Λ_{q,r_q} ∩ B_q` with `gcd(a, b) = 1`, the values `f_ι(a)`, `C_ι`, `C_{ι′}` and their
  factorizations).
* `DescCtx.fail_kidsC_le`: the children of an accepted pair (Definition 4.5(2), PDF p. 39: "each
  prime `p′ ∈ (B, y(j)]` dividing `C_s` with `p′ ∤ c_{s,d}` and `v_{p′}(C_s)` odd"): their gates
  pass (`p ≤ y < N`, `p ∤ b`), and the failure of the loop is at most the sum over
  `childPrimes(C_s)` of the children's bounds.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- Every output of `c` satisfies `P` (on every coin sequence). -/
def AllOut (c : Comp α) (P : α → Prop) : Prop := ∀ ω v, c.out ω = some v → P v

theorem allOut_pure {a : α} {P : α → Prop} (h : P a) : (Comp.pure a).AllOut P := by
  intro ω v hv
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at hv
  exact hv ▸ h

theorem allOut_bind [Sized α] {c : Comp α} {f : α → Comp β} {R : α → Prop} {P : β → Prop}
    (hc : c.AllOut R) (hf : ∀ x, R x → (f x).AllOut P) : (c >>=ᶜ f).AllOut P := by
  intro ω v hv
  rw [Comp.out_bind] at hv
  obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hv
  exact hf x (hc _ _ hx) _ _ hv

theorem allOut_of_out {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v) : c.AllOut (· = v) :=
  fun ω v' hv => by rw [h ω] at hv; exact (Option.some.inj hv).symm

theorem allOut_det_bind [Sized α] {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v)
    {f : α → Comp β} {P : β → Prop} (hf : (f v).AllOut P) : (c >>=ᶜ f).AllOut P :=
  allOut_bind (allOut_of_out h) fun x hx => hx ▸ hf

theorem allOut_bind_any [Sized α] {c : Comp α} {f : α → Comp β} {P : β → Prop}
    (hf : ∀ x, (f x).AllOut P) : (c >>=ᶜ f).AllOut P :=
  allOut_bind (R := fun _ => True) (fun _ _ _ => trivial) fun x _ => hf x

theorem allOut_ite {p : Prop} [Decidable p] {a b : Comp α} {P : α → Prop}
    (ha : p → a.AllOut P) (hb : ¬ p → b.AllOut P) : (if p then a else b).AllOut P := by
  by_cases h : p
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem allOut_gateC {N g : ℕ} {mk : ℕ → α} {onN : α} {k : Comp α} {P : α → Prop}
    (h1 : P (mk g)) (h2 : P onN) (hk : k.AllOut P) : (gateC N g mk onN k).AllOut P := by
  unfold gateC
  exact allOut_ite (fun _ => allOut_pure h1) fun _ =>
    allOut_ite (fun _ => allOut_pure h2) fun _ => hk

/-- The capped rejection loop returns only accepted proposals. -/
theorem allOut_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} {I : σ → Prop}
    (h : ∀ x s, I s → (step x s).AllOut I) : ∀ (l : List γ) (s : σ), I s →
    (iterate step l s).AllOut I
  | [], s, hs => allOut_pure hs
  | x :: xs, s, hs => fun ω v hv => by
    rw [out_iterate_cons] at hv
    obtain ⟨s', hs', hv⟩ := Option.bind_eq_some_iff.1 hv
    exact allOut_iterate h xs s' (h x s hs _ _ hs') _ _ hv

theorem allOut_capLoop [Sized α] {prop : Comp (Option (Option α))} {Q : α → Prop}
    (h : prop.AllOut fun o => ∀ a, o = some (some a) → Q a) :
    ∀ T, (capLoop T prop).AllOut fun o => ∀ a, o = some a → Q a := by
  intro T
  unfold capLoop
  refine allOut_bind (R := fun o => ∀ a, o = some (some a) → Q a)
    (allOut_iterate (fun u s hs => ?_) _ _ (by intro a ha; cases ha)) fun s hs => ?_
  · rcases s with _ | _ | a
    · exact allOut_pure hs
    · exact h
    · exact allOut_pure hs
  · refine allOut_pure fun a ha => hs a ?_
    rcases s with _ | _ | b
    · cases ha
    · cases ha
    · cases ha; rfl

/-- The trial loop returns only accepted payloads. -/
theorem allOut_trialLoopC [Sized α] {trial : Comp (TrialStep α)} {Q : α → Prop}
    (h : trial.AllOut fun o => ∀ a, o = .accept a → Q a) :
    ∀ T, (trialLoopC trial T).AllOut fun o => ∀ a, o = .ok a → Q a := by
  intro T
  unfold trialLoopC
  refine allOut_bind (R := fun s => ∀ a, s = .accept a → Q a)
    (allOut_iterate (fun u s hs => ?_) _ _ (by intro a ha; cases ha)) fun s hs => ?_
  · rcases s with _ | _ | g | a
    · exact h
    · exact allOut_pure hs
    · exact allOut_pure hs
    · exact allOut_pure hs
  · refine allOut_pure fun a ha => hs a ?_
    rcases s with _ | _ | g | b <;>
      simp only [TrialStep.toDOut, reduceCtorEq, DOut.ok.injEq] at ha
    exact ha ▸ rfl

/-- A deterministic first part: the law of the bind is the continuation's at its value. -/
theorem outProb_det [Sized α] {c : Comp α} (hc : c.Meas) {v : α} (hv : ∀ ω, c.out ω = some v)
    {f : α → Comp β} (hfv : (f v).Meas) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q = (f v).outProb Q := by
  rw [Comp.bind_det_eq hv f]
  exact outProb_det_bind hc hv (fun _ => hfv) Q

/-- Two events that agree on every output have the same probability. -/
theorem outProb_congr_allOut {c : Comp α} {R P Q : α → Prop} (hc : c.AllOut R)
    (h : ∀ v, R v → (P v ↔ Q v)) : c.outProb P = c.outProb Q := by
  unfold Comp.outProb
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv, hp⟩; exact ⟨v, hv, (h v (hc _ _ hv)).1 hp⟩
  · rintro ⟨v, hv, hq⟩; exact ⟨v, hv, (h v (hc _ _ hv)).2 hq⟩

theorem outProb_ne_top (c : Comp α) (P : α → Prop) : c.outProb P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one

theorem toReal_outProb_le_one (c : Comp α) (P : α → Prop) : (c.outProb P).toReal ≤ 1 := by
  have h : c.outProb P ≤ 1 := prob_le_one
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

/-- **Failure of `c >>=_D f`** (`DOut.pfail_bindD_le` with a key): `Pr[FAIL] ≤ Pr[c = FAIL] +
∑_{k ∈ s} Pr[c = ok a, key a = k] · b k`, if every `ok a` of `c` has `key a ∈ s` and `R a`, and
`Pr[f a = FAIL] ≤ b (key a)` for `R a`. -/
theorem fail_bindDC_le [Sized α] {κ : Type} {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Meas) (hf : ∀ a, (f a).Meas) (key : α → κ) (s : Finset κ) (R : α → Prop)
    (hs : c.AllOut fun o => ∀ a, o = .ok a → key a ∈ s ∧ R a) (b : κ → ℝ≥0∞)
    (hb : ∀ a, R a → (f a).outProb (· = .fail) ≤ b (key a)) :
    (bindDC c f).outProb (· = .fail) ≤
      c.outProb (· = .fail) + ∑ k ∈ s, c.outProb (DOut.IsOk key k) * b k := by
  classical
  unfold bindDC
  rw [outProb_bind' hc (fun o => by
    rcases o with _ | g | a
    · exact meas_pure _
    · exact meas_pure _
    · exact hf a)]
  set A : Set (ℕ → Bool) := {ω | ∃ v, c.out ω = some v ∧ v = .fail} with hA
  set Bk : κ → Set (ℕ → Bool) :=
    fun k => {ω | ∃ v, c.out ω = some v ∧ DOut.IsOk key k v} with hBk
  have hAm : MeasurableSet A := hc.measurableSet_out _
  have hBm : ∀ k, MeasurableSet (Bk k) := fun k => hc.measurableSet_out _
  calc _ ≤ ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω +
        ∑ k ∈ s, (Bk k).indicator (fun _ => b k) ω ∂coinMeasure := by
        refine lintegral_mono fun ω => ?_
        rcases hω : c.out ω with _ | o
        · simp
        · rcases o with _ | g | a
          · have hm : ω ∈ A := ⟨_, hω, rfl⟩
            simp only [Option.elim_some]
            rw [TrialLE.outProb_pure_true (DOut.fail : DOut β) (· = DOut.fail) rfl,
              Set.indicator_of_mem hm]
            exact le_self_add
          · simp only [Option.elim_some]
            rw [TrialLE.outProb_pure_false _ _ (by simp)]
            exact zero_le
          · simp only [Option.elim_some]
            obtain ⟨hks, hR⟩ := hs ω _ hω a rfl
            have hmem : ω ∈ Bk (key a) := ⟨_, hω, rfl⟩
            calc (f a).outProb (· = .fail) ≤ b (key a) := hb a hR
              _ = (Bk (key a)).indicator (fun _ => b (key a)) ω :=
                  (Set.indicator_of_mem hmem (fun _ => b (key a))).symm
              _ ≤ ∑ k ∈ s, (Bk k).indicator (fun _ => b k) ω :=
                  Finset.single_le_sum (f := fun k => (Bk k).indicator (fun _ => b k) ω)
                    (fun _ _ => zero_le) hks
              _ ≤ _ := le_add_self
    _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator hAm), lintegral_indicator_const hAm,
          one_mul, lintegral_finsetSum _ fun k _ => (measurable_const.indicator (hBm k))]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_indicator_const (hBm k), mul_comm]
        rfl

/-- `fail_bindDC_le` in real numbers. -/
theorem fail_bindDC_le_real [Sized α] {κ : Type} {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Meas) (hf : ∀ a, (f a).Meas) (key : α → κ) (s : Finset κ) (R : α → Prop)
    (hs : c.AllOut fun o => ∀ a, o = .ok a → key a ∈ s ∧ R a) (b : κ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : ∀ a, R a → ((f a).outProb (· = .fail)).toReal ≤ b (key a)) :
    ((bindDC c f).outProb (· = .fail)).toReal ≤
      (c.outProb (· = .fail)).toReal + ∑ k ∈ s, (c.outProb (DOut.IsOk key k)).toReal * b k := by
  have h := fail_bindDC_le hc hf key s R hs (fun k => ENNReal.ofReal (b k)) fun a hR =>
    (ENNReal.le_ofReal_iff_toReal_le (outProb_ne_top _ _) (hb0 _)).2 (hb a hR)
  have hsum : ∑ k ∈ s, c.outProb (DOut.IsOk key k) * ENNReal.ofReal (b k) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (outProb_ne_top _ _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outProb_ne_top _ _, hsum⟩) h).trans ?_
  rw [ENNReal.toReal_add (outProb_ne_top _ _) hsum, ENNReal.toReal_sum fun k _ =>
    ENNReal.mul_ne_top (outProb_ne_top _ _) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 _), le_refl]

/-- `fail_bindDC_le` with a constant bound. -/
theorem fail_bindDC_le_const [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Meas) (hf : ∀ a, (f a).Meas) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ a, ((f a).outProb (· = .fail)).toReal ≤ b) :
    ((bindDC c f).outProb (· = .fail)).toReal ≤ (c.outProb (· = .fail)).toReal + b := by
  have h := fail_bindDC_le_real hc hf (fun _ => ()) {()} (fun _ => True)
    (fun _ _ _ _ _ => ⟨Finset.mem_singleton_self _, trivial⟩) (fun _ => b) (fun _ => hb0)
    fun a _ => hb a
  rw [Finset.sum_singleton] at h
  have : (c.outProb (DOut.IsOk (fun _ => ()) ())).toReal * b ≤ b :=
    mul_le_of_le_one_left hb0 (toReal_outProb_le_one _ _)
  linarith

/-- From a state that ends the loop (`FAIL` or `SPLIT`), the remaining passes of `seqC` keep
it. -/
theorem out_iterate_seqPass_done [Sized β] {γ : Type} (body : γ → Comp (DOut (List β)))
    {s : DOut (List β)} (hs : ∀ acc, s ≠ .ok acc) :
    ∀ (l : List γ) (ω : ℕ → Bool), (iterate (seqPass body) l s).out ω = some s
  | [], ω => rfl
  | x :: xs, ω => by
    have hp : seqPass body x s = Comp.pure s := by
      rcases s with _ | g | acc
      · rfl
      · rfl
      · exact absurd rfl (hs acc)
    rw [out_iterate_cons, hp]
    exact out_iterate_seqPass_done body hs xs (odds ω)

/-- **Union bound over a list** (`DOut.pfail_seqList_le`), for the passes of `seqC` from a state
`ok acc`. -/
theorem fail_iterate_seqPass_le [Sized β] {γ : Type} {body : γ → Comp (DOut (List β))}
    (hb : ∀ x, (body x).Ok) : ∀ (l : List γ) (acc : List β),
    (iterate (seqPass body) l (.ok acc)).outProb (· = .fail) ≤
      (l.map fun x => (body x).outProb (· = .fail)).sum
  | [], acc => by
    rw [iterate_nil, TrialLE.outProb_pure_false _ _ (by simp)]
    exact zero_le
  | x :: xs, acc => by
    classical
    have hm : ∀ x s, (seqPass body x s).Meas := fun x s => (ok_seqPass hb x s).1
    set S := (xs.map fun x => (body x).outProb (· = .fail)).sum with hS
    rw [outProb_iterate_cons _ hm, List.map_cons, List.sum_cons]
    set c := seqPass body x (.ok acc) with hc
    have hrest : ∀ s', (iterate (seqPass body) xs s').outProb (· = .fail) ≤
        (Comp.pure s').outProb (· = .fail) + S := by
      intro s'
      rcases s' with _ | g | acc'
      · exact prob_le_one.trans (by
          rw [TrialLE.outProb_pure_true (DOut.fail : DOut (List β)) (· = .fail) rfl]
          exact le_self_add)
      · rw [outProb_of_out (out_iterate_seqPass_done body (by simp) xs)]
        simp
      · exact (fail_iterate_seqPass_le hb xs acc').trans le_add_self
    have hpass : c.outProb (· = .fail) ≤ (body x).outProb (· = .fail) := by
      have h : (bindDC (body x) fun r => Comp.pure (DOut.ok (acc ++ r))).outProb (· = .fail) ≤
          (body x).outProb (· = .fail) + ∑ k ∈ ({()} : Finset Unit),
            (body x).outProb (DOut.IsOk (fun _ => ()) k) * 0 :=
        fail_bindDC_le (hb x).1 (fun _ => meas_pure _) (fun _ => ()) {()}
          (fun _ => True) (fun _ _ _ _ _ => ⟨Finset.mem_singleton_self _, trivial⟩) (fun _ => 0)
          (fun a _ => by
            rw [TrialLE.outProb_pure_false (DOut.ok (acc ++ a) : DOut (List β)) (· = .fail)
              (by simp)])
      simp only [Finset.sum_singleton, mul_zero, add_zero] at h
      exact h
    have hlaw : ∫⁻ ω, (c.out ω).elim 0 (fun s' => (Comp.pure s').outProb (· = .fail))
        ∂coinMeasure = c.outProb (· = .fail) := by
      rw [← outProb_bind' (hm _ _) (fun _ => meas_pure _)]
      exact outProb_bind_pure (hm _ _) id _
    calc ∫⁻ ω, (c.out ω).elim 0
          (fun s' => (iterate (seqPass body) xs s').outProb (· = .fail)) ∂coinMeasure
        ≤ ∫⁻ ω, (c.out ω).elim 0 (fun s' => (Comp.pure s').outProb (· = .fail)) + S
          ∂coinMeasure := by
          refine lintegral_mono fun ω => ?_
          rcases c.out ω with _ | s'
          · simp
          · exact hrest s'
      _ = c.outProb (· = .fail) + S := by
          rw [lintegral_add_right _ measurable_const, hlaw, lintegral_const, measure_univ,
            mul_one]
      _ ≤ (body x).outProb (· = .fail) + S := add_le_add hpass le_rfl

/-- **Union bound over a list** (`DOut.pfail_seqList_le`). -/
theorem fail_seqC_le [Sized β] {γ : Type} {body : γ → Comp (DOut (List β))}
    (hb : ∀ x, (body x).Ok) (l : List γ) :
    ((seqC body l).outProb (· = .fail)).toReal ≤
      (l.map fun x => ((body x).outProb (· = .fail)).toReal).sum := by
  have hsum : ∀ l' : List γ, (l'.map fun x => (body x).outProb (· = .fail)).sum =
      ENNReal.ofReal ((l'.map fun x => ((body x).outProb (· = .fail)).toReal).sum) := by
    intro l'
    induction l' with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        ENNReal.ofReal_add ENNReal.toReal_nonneg (List.sum_nonneg fun z hz => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal (outProb_ne_top _ _)]
  have h := fail_iterate_seqPass_le hb l []
  rw [hsum] at h
  exact ENNReal.toReal_le_of_le_ofReal (List.sum_nonneg fun z hz => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact ENNReal.toReal_nonneg) h

end Comp

/-- A sum over `facList m` is the sum over the prime factors of `m`. -/
theorem sum_facList {M : Type} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ((facList m).map g).sum = ∑ p ∈ m.primeFactors, g (p, m.factorization p) := by
  classical
  unfold facList
  rw [List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

/-! ### Values of the deterministic steps -/

/-- The bucket search returns `j(q)` for `q ∈ I_j`, `j < J`. -/
theorem out_bucketC_bucket (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) {j q : ℕ} (hj : j < X.C.P.J)
    (hjb : X.C.P.InBucket j q) (ω : ℕ → Bool) :
    (X.bucketC q X.C.P.J 0).out ω = some (X.C.P.bucket q) := by
  rw [Params.bucket_eq hP hL hj hjb]
  refine X.out_bucketC_aux q j (by exact_mod_cast hjb.1) X.C.P.J 0 (Nat.zero_le _) (by omega)
    (fun i _ hi => ?_) ω
  have h1 := Params.Y_anti hP hL (show i + 1 ≤ j by omega) hj
  have h2 := hjb.2
  exact_mod_cast (show q ≤ X.C.P.Y (i + 1) by omega)

/-- The child filter: `B < p ≤ y`, `p ∤ c_{s,d}`, `e` odd. -/
theorem out_childOkC (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) (ω : ℕ → Bool) :
    (X.childOkC prim y cd pe).out ω = some (decide (((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧
      (pe.1 : ℤ) ≤ (y : ℤ)) ∧ ¬ (pe.1 : ℤ) ∣ cd ∧ pe.2 % 2 = 1)) := by
  unfold childOkC
  by_cases h : (X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ)
  · rw [if_pos h, Comp.out_bind, prim.out_dvdC, Option.bind_some]
    by_cases h3 : (pe.1 : ℤ) ∣ cd
    · simp [h3, Comp.out, Comp.pure]
    · simp [h3, h, Comp.out, Comp.pure]
  · rw [if_neg h, decide_eq_false (fun h' => h h'.1)]
    rfl

/-! ### What the capped draw and an accepted trial carry -/

open Classical in
/-- The capped draw returns only points of `Λ_{q,r_q} ∩ B_q`. -/
theorem allOut_boxDrawC {q rq : ℕ} {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    (X.boxDrawC prim (X.C.P.Efun q)
        ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))).AllOut
      fun o => ∀ w, o = some w → w ∈ X.C.P.latBox q rq := by
  unfold boxDrawC
  refine Comp.allOut_capLoop ?_ _
  unfold boxPropC
  refine Comp.allOut_bind_any fun o₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  try dsimp only
  refine Comp.allOut_bind_any fun o₂ => ?_
  rcases o₂ with _ | u₂
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  try dsimp only
  intro ω o ho a ha
  rw [X.out_boxPtC prim] at ho
  cases ho
  split_ifs at ha with ht
  · cases ha
    refine Finset.mem_filter.2 ⟨(mem_Bq_iff _ _ _).2 ht, (hb.span _).2 ⟨_, _, boxPt_eq _ _ _ _ _ _⟩⟩
  · cases ha

/-- What an accepted node trial carries (Definition 4.5(2), PDF pp. 38–39): the pair
`a ∈ Λ_{q,r_q} ∩ B_q` with `gcd(a, b) = 1`, `f_ι(a)`, `C_{ι′} = f_{ι′}(a)`, `C_ι = f_ι(a)/q`
(`q ∣ f_ι(a)`), `C_ι, C_{ι′} ∈ [1, ⌊½√N⌋]` and the factorizations of `C_ι`, `C_{ι′}`. -/
def NodeAccInv (s : ℤ) (ι : Side) (q rq : ℕ) (a : NodeAccC) : Prop :=
  a.1.1 ∈ X.C.P.latBox q rq ∧ Int.gcd a.1.1.1 a.1.1.2 = 1 ∧
    a.1.2.1 = X.fs ι a.1.1 ∧ a.1.2.2.1 = X.fs ι.other a.1.1 ∧
    a.1.2.2.2 = X.fs ι a.1.1 / q ∧ (q : ℤ) ∣ X.fs ι a.1.1 ∧
    (1 ≤ a.1.2.2.2 ∧ a.1.2.2.2 ≤ s) ∧ (1 ≤ a.1.2.2.1 ∧ a.1.2.2.1 ≤ s) ∧
    a.2.1 = facList a.1.2.2.2.toNat ∧ a.2.2 = facList a.1.2.2.1.toNat

/-- Every payload accepted by a capped node trial satisfies `NodeAccInv`. -/
theorem allOut_nodeTrialC (hfac : FacSpec fac X.C.N) {s : ℤ} (hsN : s < X.C.N) (ι : Side)
    (j : ℕ) {q : ℕ} (hq : 0 < q) (rq : ℕ) (H : List HEntry) :
    (X.nodeTrialC prim fac s ι j q (X.C.P.Efun q) (X.lgBD q rq) H).AllOut
      fun o => ∀ a, o = .accept a → X.NodeAccInv s ι q rq a := by
  unfold nodeTrialC
  refine Comp.allOut_bind (X.allOut_boxDrawC prim (redBasis_lg q rq hq)) fun o ho => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  have hw := ho w rfl
  try dsimp only
  refine Comp.allOut_det_bind (prim.out_gcdC _ _) ?_
  refine Comp.allOut_ite (fun h1 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun g => ?_
  refine Comp.allOut_gateC (by intro a ha; cases ha) (by intro a ha; cases ha) ?_
  refine Comp.allOut_bind_any fun anc => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (X.out_fC prim ι w) ?_
  refine Comp.allOut_det_bind (prim.out_divC _ _) ?_
  refine Comp.allOut_ite (fun h2 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (X.out_fC prim ι.other w) ?_
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h3 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h4 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  have h3' := of_decide_eq_true h3
  have h4' := of_decide_eq_true h4
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_factorPosC hfac h3'.1 (lt_of_le_of_lt h3'.2 hsN)) ?_
  refine Comp.allOut_det_bind (out_factorPosC hfac h4'.1 (lt_of_le_of_lt h4'.2 hsN)) ?_
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun c => ?_
  rcases c with _ | _ | _
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · refine Comp.allOut_pure ?_
    intro a ha
    cases ha
    exact ⟨hw, h1, rfl, rfl, rfl, Int.dvd_of_emod_eq_zero h2, h3', h4', rfl, rfl⟩

/-- What an accepted root trial carries (Definition 4.5(1), PDF p. 38): `a₀ ∈ Λ_{q₀,r^{rat}} ∩
B_{q₀}` with `gcd(a₀, b₀) = 1`, `n_rat = (a₀g₁ − b₀g₀)/q₀`, `n_alg = f₁(a₀)`, `n′_alg = f₂(a₀)`
in `[1, ⌊½√N⌋]`, and the factorization of `n_alg`. -/
def RootAccInv (s : ℤ) (q₀ : ℕ) (a : RootAccC) : Prop :=
  a.1.1 ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) ∧ Int.gcd a.1.1.1 a.1.1.2 = 1 ∧
    a.1.2 = Params.zab X.C.g₀ X.C.g₁ q₀ a.1.1 ∧
    a.2.1.1 = X.fs .one a.1.1 ∧ a.2.1.2 = X.fs .two a.1.1 ∧
    (1 ≤ a.2.1.1 ∧ a.2.1.1 ≤ s) ∧ (1 ≤ a.2.1.2 ∧ a.2.1.2 ≤ s) ∧
    a.2.2.2 = facList a.2.1.1.toNat

/-- Every payload accepted by a capped root trial satisfies `RootAccInv`. -/
theorem allOut_rootTrialC (hfac : FacSpec fac X.C.N) {s : ℤ} (hsN : s < X.C.N) {q₀ : ℕ}
    (hq : 0 < q₀) :
    (X.rootTrialC prim fac s q₀ (X.C.P.Efun q₀)
        (X.lgBD q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))).AllOut
      fun o => ∀ a, o = .accept a → X.RootAccInv s q₀ a := by
  unfold rootTrialC
  refine Comp.allOut_bind (X.allOut_boxDrawC prim (redBasis_lg _ _ hq)) fun o ho => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  have hw := ho w rfl
  try dsimp only
  refine Comp.allOut_det_bind (prim.out_gcdC _ _) ?_
  refine Comp.allOut_ite (fun h1 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (DetCost.out_run _) ?_
  refine Comp.allOut_det_bind (DetCost.out_run _) ?_
  refine Comp.allOut_det_bind (prim.out_subC _ _) ?_
  refine Comp.allOut_bind_any fun g => ?_
  refine Comp.allOut_gateC (by intro a ha; cases ha) (by intro a ha; cases ha) ?_
  refine Comp.allOut_det_bind (prim.out_divC _ _) ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (X.out_fC prim .one w) ?_
  refine Comp.allOut_det_bind (X.out_fC prim .two w) ?_
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h4 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h5 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  have h4' := of_decide_eq_true h4
  have h5' := of_decide_eq_true h5
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_det_bind (out_factorPosC hfac h4'.1 (lt_of_le_of_lt h4'.2 hsN)) ?_
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun c => ?_
  rcases c with _ | _ | _
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · refine Comp.allOut_pure ?_
    intro a ha
    cases ha
    exact ⟨hw, h1, rfl, rfl, rfl, h4', h5', rfl⟩

/-! ### The children of an accepted pair -/

open Classical in
/-- **The children of an accepted pair** (Definition 4.5(2), PDF p. 39): for `C_s = m ≥ 1`
whose prime divisors divide `f_s(a)`, `gcd(a, b) = 1` and `y < N`, the failure of the loop over
the factorization of `C_s` is at most the sum over `childPrimes(C_s)` (the primes
`p ∈ (B, y]`, `p ∣ C_s`, `p ∤ c_{s,d}`, `v_p(C_s)` odd) of the children's bounds: each child's
gate passes (`gcd(p, N) ≠ N` as `p ≤ y < N`; `p ∤ b` as `p ∣ f_s(a, b)`, `p ∤ c_{s,d}`,
`gcd(a, b) = 1`) and its residue is `a b⁻¹ mod p`. -/
theorem fail_kidsC_le {β : Type} [Sized β] {y : ℕ} (hyN : y < X.C.N) (s' : Side)
    {w : ℤ × ℤ} (hgcd : Int.gcd w.1 w.2 = 1) {m : ℤ} (hm : 1 ≤ m)
    (hdiv : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ X.fs s' w)
    {call : ℕ → ℕ → Comp (DOut (List β))} (hcall : ∀ p r, (call p r).Ok)
    (Ψ : ℕ → ℝ) (hΨ : ∀ p, 0 ≤ Ψ p)
    (hrec : ∀ p : ℕ, p ∈ childPrimes m X.C.P.B y (X.cds s') →
      ((call p (childRes p w)).outProb (· = .fail)).toReal ≤ Ψ p) :
    ((X.kidsC prim y (X.cds s') w (facList m.toNat) call).outProb (· = .fail)).toReal ≤
      ((childPrimes m X.C.P.B y (X.cds s')).map Ψ).sum := by
  set cp := childPrimes m X.C.P.B y (X.cds s') with hcp
  have hbody : ∀ pe : ℕ × ℕ, (X.childOkC prim y (X.cds s') pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure (DOut.ok [])).Ok := fun pe =>
    Comp.ok_bind (X.ok_childOkC prim _ _ _) fun t => by
      split
      · exact X.ok_childGateC prim _ _ (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => hcall _ _)
      · exact Comp.ok_pure _
  unfold kidsC
  refine (Comp.fail_seqC_le hbody _).trans ?_
  have hmn : m.natAbs = m.toNat := by omega
  have hterm : ∀ pe ∈ facList m.toNat, ((X.childOkC prim y (X.cds s') pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
      else Comp.pure (DOut.ok [])).outProb (· = .fail)).toReal ≤
      if pe.1 ∈ cp then Ψ pe.1 else 0 := by
    intro pe hpe
    obtain ⟨hpf, hpe2⟩ := mem_facList.1 hpe
    have hpp : pe.1.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpm : (pe.1 : ℤ) ∣ m := by
      have := Nat.dvd_of_mem_primeFactors hpf
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m)]
      exact Int.natCast_dvd_natCast.2 this
    rw [Comp.outProb_det (X.ok_childOkC prim _ _ _).1 (X.out_childOkC prim _ _ _)
      (by
        try dsimp only
        split
        · exact (X.ok_childGateC prim _ _
            (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => hcall _ _)).1
        · exact Comp.meas_pure _)]
    try dsimp only
    by_cases hok : ((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ)) ∧
        ¬ (pe.1 : ℤ) ∣ X.cds s' ∧ pe.2 % 2 = 1
    · rw [decide_eq_true hok, if_pos rfl]
      obtain ⟨⟨hB, hy⟩, hcd, hodd⟩ := hok
      have hmem : pe.1 ∈ cp := by
        rw [hcp, mem_childPrimes]
        refine ⟨Finset.mem_Ioc.2 ⟨by exact_mod_cast hB, by exact_mod_cast hy⟩, hpp, hpm, hcd, ?_⟩
        rw [hmn, ← hpe2]; exact Nat.odd_iff.2 hodd
      rw [if_pos hmem]
      have hb : ¬ (pe.1 : ℤ) ∣ w.2 :=
        X.C.not_dvd_snd hpp hgcd (c := X.vec s') (hdiv _ hpp hpm) (by cases s' <;> exact hcd)
      unfold childGateC
      rw [Comp.outProb_det (prim.ok_gcdC _ _).1 (prim.out_gcdC _ _)
        (Comp.ok_gateC _ _ _ _ (Comp.ok_bind (prim.ok_dvdC _ _) fun t => by
          split
          · exact Comp.ok_pure _
          · exact Comp.ok_bind (prim.ok_resC _ _ _) fun _ => hcall _ _)).1]
      try dsimp only
      have hg : Int.gcd (pe.1 : ℤ) (X.C.N : ℤ) = Nat.gcd pe.1 X.C.N := Int.gcd_natCast_natCast _ _
      rw [hg]
      unfold Comp.gateC
      have hy' : pe.1 ≤ y := by exact_mod_cast hy
      have hgN : Nat.gcd pe.1 X.C.N ≠ X.C.N := by
        intro h
        have := Nat.le_of_dvd hpp.pos (h ▸ Nat.gcd_dvd_left pe.1 X.C.N)
        omega
      by_cases h1 : 1 < Nat.gcd pe.1 X.C.N ∧ Nat.gcd pe.1 X.C.N < X.C.N
      · rw [if_pos h1, TrialLE.outProb_pure_false _ _ (by simp)]
        simpa using hΨ pe.1
      rw [if_neg h1, if_neg hgN]
      rw [Comp.outProb_det (prim.ok_dvdC _ _).1 (prim.out_dvdC _ _)
        (by
          try dsimp only
          split
          · exact Comp.meas_pure _
          · exact (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => hcall _ _).1)]
      try dsimp only
      rw [decide_eq_false hb, if_neg Bool.false_ne_true]
      rw [Comp.outProb_det (prim.ok_resC _ _ _).1 (prim.out_resC hpp _ _ hb) (hcall _ _).1]
      exact hrec pe.1 hmem
    · rw [decide_eq_false hok, if_neg Bool.false_ne_true, TrialLE.outProb_pure_false _ _ (by simp)]
      simp only [ENNReal.toReal_zero]
      split_ifs
      · exact hΨ _
      · exact le_rfl
  calc ((facList m.toNat).map fun pe => ((X.childOkC prim y (X.cds s') pe >>=ᶜ fun t => if t then
          X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
          else Comp.pure (DOut.ok [])).outProb (· = .fail)).toReal).sum
      ≤ ((facList m.toNat).map fun pe => if pe.1 ∈ cp then Ψ pe.1 else 0).sum :=
        List.sum_le_sum fun pe hpe => hterm pe hpe
    _ = ∑ p ∈ m.toNat.primeFactors, if p ∈ cp then Ψ p else 0 := sum_facList _ _
    _ = ∑ p ∈ m.toNat.primeFactors.filter (· ∈ cp), Ψ p := (Finset.sum_filter _ _).symm
    _ ≤ ∑ p ∈ cp.toFinset, Ψ p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => List.mem_toFinset.2 (Finset.mem_filter.1 hp).2) fun p _ _ => hΨ p
    _ = (cp.map Ψ).sum := List.sum_toFinset _ (childPrimes_nodup _ _ _ _)

end DescCtx

end IntegerFactorization
