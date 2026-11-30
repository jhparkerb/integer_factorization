import IntegerFactorization.Sec6.DescentTreeComp

/-!
# The capped trial against the exact trial (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40) bounds, at a node, the probability that the trial loop
accepts a given pair by the exact sampler's ("each trial accepts with probability at least
`μ_node(q)/(2|Λ_{q,r_q} ∩ B_q|)`"; "conditioned on no timeout, each `a ∈ A_alg` is chosen with
probability `X_a/Z̃_alg`"), and puts the caps into the timeout term: "Exhausting `T_try(q)` trials
or hitting any internal proposal/coin cap has probability at most `e^{−4(ln N)²}`".

`TrialLE c proj d κ δ` compares one capped trial `c` (a `Comp`) with the exact trial `d` (a
`Dist`, the uncapped draws), the accepted payload read through `proj`:
* every accept and the skip are at most as likely as in `d` (the caps only remove mass);
* every accept keeps at least the fraction `κ` of its exact probability;
* `FAIL` (a cap was hit) has probability `≤ δ`.

The building blocks: `TrialLE.pure_skip`, `TrialLE.pure_split` (deterministic outcomes),
`TrialLE.det_bind` (a deterministic step in front), `TrialLE.drawB` (the capped exact
`Bernoulli(P/Q)` coin, §2.1, PDF p. 8: "Capping at `T` attempts fails with probability `< 2⁻ᵀ`"),
`TrialLE.box` (the capped uniform draw in front: each point with the same probability, at most
`1/|S|`, timeout `≤ δ_box`). For the loop ("Repeat up to `T` independent trials", PDF p. 38):
`trialLoopC_ok_le` (accepting `b` is at most as likely as in the exact loop) and
`trialLoopC_fail_le` (`Pr[FAIL] ≤ T δ + Pr[skip]^T`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- The trial accepts a payload whose projection is `b`. -/
def TrialStep.IsAcc {α β : Type} (proj : α → β) (b : β) : TrialStep α → Prop
  | .accept a => proj a = b
  | _ => False

/-- The loop's result is `ok a` with `proj a = b`. -/
def DOut.IsOk {α β : Type} (proj : α → β) (b : β) : DOut α → Prop
  | .ok a => proj a = b
  | _ => False

/-- One capped trial `c` against the exact trial `d` (see the module docstring). -/
structure TrialLE {α β : Type} (c : Comp (TrialStep α)) (proj : α → β)
    (d : Dist (TrialStep β)) (κ δ : ℝ≥0∞) : Prop where
  meas : c.Meas
  acc_le : ∀ b, c.outProb (TrialStep.IsAcc proj b) ≤ ENNReal.ofReal (d.prob (· = .accept b))
  acc_ge : ∀ b, κ * ENNReal.ofReal (d.prob (· = .accept b)) ≤ c.outProb (TrialStep.IsAcc proj b)
  skip_le : c.outProb (· = .skip) ≤ ENNReal.ofReal (d.prob (· = .skip))
  fail_le : c.outProb (· = .fail) ≤ δ

namespace TrialLE

variable {α β : Type} [Sized α]

theorem outProb_pure_false {γ : Type} (a : γ) (Q : γ → Prop) (h : ¬ Q a) :
    (Comp.pure a).outProb Q = 0 := by
  classical
  rw [Comp.outProb_pure]; simp [h]

open Classical in
theorem outProb_pure_true {γ : Type} (a : γ) (Q : γ → Prop) (h : Q a) :
    (Comp.pure a).outProb Q = 1 := by
  classical
  rw [Comp.outProb_pure]; simp [h]

open Classical in
theorem dist_prob_pure {γ : Type} (a : γ) (Q : γ → Prop) :
    (Dist.pure a).prob Q = if Q a then 1 else 0 := by
  classical
  simp [Dist.prob, Dist.expect, Dist.pure]

/-- A deterministic skip. -/
theorem pure_skip (proj : α → β) (κ δ : ℝ≥0∞) :
    TrialLE (Comp.pure (TrialStep.skip : TrialStep α)) proj (Dist.pure .skip) κ δ where
  meas := Comp.meas_pure _
  acc_le b := by rw [outProb_pure_false _ _ (by simp [TrialStep.IsAcc])]; exact zero_le
  acc_ge b := by
    rw [outProb_pure_false _ _ (by simp [TrialStep.IsAcc]), dist_prob_pure]; simp
  skip_le := by
    classical
    rw [Comp.outProb_pure, dist_prob_pure]; simp
  fail_le := by rw [outProb_pure_false _ _ (by simp)]; exact zero_le

/-- A deterministic `SPLIT(g)`. -/
theorem pure_split (proj : α → β) (g : ℕ) (κ δ : ℝ≥0∞) :
    TrialLE (Comp.pure (TrialStep.split g : TrialStep α)) proj (Dist.pure (.split g)) κ δ where
  meas := Comp.meas_pure _
  acc_le b := by rw [outProb_pure_false _ _ (by simp [TrialStep.IsAcc])]; exact zero_le
  acc_ge b := by
    rw [outProb_pure_false _ _ (by simp [TrialStep.IsAcc]), dist_prob_pure]; simp
  skip_le := by rw [outProb_pure_false _ _ (by simp)]; exact zero_le
  fail_le := by rw [outProb_pure_false _ _ (by simp)]; exact zero_le

/-- A deterministic step in front of the trial. -/
theorem det_bind {γ : Type} [Sized γ] {c : Comp γ} (hc : c.Meas) {v : γ}
    (hv : ∀ ω, c.out ω = some v) {f : γ → Comp (TrialStep α)} (hf : ∀ x, (f x).Meas)
    {proj : α → β} {d : Dist (TrialStep β)} {κ δ : ℝ≥0∞} (h : TrialLE (f v) proj d κ δ) :
    TrialLE (c >>=ᶜ f) proj d κ δ where
  meas := Comp.meas_bind hc hf
  acc_le b := by rw [Comp.outProb_det_bind hc hv hf]; exact h.acc_le b
  acc_ge b := by rw [Comp.outProb_det_bind hc hv hf]; exact h.acc_ge b
  skip_le := by rw [Comp.outProb_det_bind hc hv hf]; exact h.skip_le
  fail_le := by rw [Comp.outProb_det_bind hc hv hf]; exact h.fail_le

/-- A deterministic first part: the bind only ever runs the continuation at its value. -/
theorem _root_.IntegerFactorization.Comp.bind_det_eq {γ δ : Type} [Sized γ] {c : Comp γ} {v : γ}
    (hv : ∀ ω, c.out ω = some v) (f : γ → Comp δ) : (c >>=ᶜ f) = (c >>=ᶜ fun _ => f v) := by
  funext ω
  rw [Comp.bind_eq, Comp.bind_eq]
  have := hv (evens ω)
  rcases h : c (evens ω) with _ | ⟨x, k⟩
  · simp [Comp.out, h] at this
  · simp only [Comp.out, h, Option.map_some, Option.some.injEq] at this
    subst this
    rfl

/-- A deterministic step in front of the trial, needing only the continuation at its value. -/
theorem det_bind_v {γ : Type} [Sized γ] {c : Comp γ} (hc : c.Meas) {v : γ}
    (hv : ∀ ω, c.out ω = some v) {f : γ → Comp (TrialStep α)}
    {proj : α → β} {d : Dist (TrialStep β)} {κ δ : ℝ≥0∞} (h : TrialLE (f v) proj d κ δ) :
    TrialLE (c >>=ᶜ f) proj d κ δ := by
  rw [Comp.bind_det_eq hv f]
  exact det_bind hc hv (fun _ => h.meas) h

theorem mono {c : Comp (TrialStep α)} {proj : α → β} {d : Dist (TrialStep β)}
    {κ δ κ' δ' : ℝ≥0∞} (h : TrialLE c proj d κ δ) (hκ : κ' ≤ κ) (hδ : δ ≤ δ') :
    TrialLE c proj d κ' δ' where
  meas := h.meas
  acc_le := h.acc_le
  acc_ge b := (mul_le_mul' hκ le_rfl).trans (h.acc_ge b)
  skip_le := h.skip_le
  fail_le := h.fail_le.trans hδ

end TrialLE

/-! ### Integrals over a run split by two disjoint events -/

namespace Comp

theorem lintegral_pred_two {α : Type} {c : Comp α} (hc : c.Meas) {Q₁ Q₂ : α → Prop}
    (hdis : ∀ v, Q₁ v → ¬ Q₂ v) (x : ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 (fun v => by classical exact if Q₁ v then x else if Q₂ v then 1 else 0)
      ∂coinMeasure = x * c.outProb Q₁ + c.outProb Q₂ := by
  classical
  have hfun : (fun ω => (c.out ω).elim 0
      (fun v => if Q₁ v then x else if Q₂ v then (1 : ℝ≥0∞) else 0)) =
      fun ω => {ω | ∃ v, c.out ω = some v ∧ Q₁ v}.indicator (fun _ => x) ω +
        {ω | ∃ v, c.out ω = some v ∧ Q₂ v}.indicator (fun _ => 1) ω := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rcases h : c.out ω with _ | v
    · simp
    · simp only [Option.elim_some, Option.some.injEq, exists_eq_left']
      by_cases h1 : Q₁ v
      · simp [h1, hdis v h1]
      · by_cases h2 : Q₂ v
        · simp [h1, h2]
        · simp [h1, h2]
  rw [hfun, lintegral_add_left (measurable_const.indicator (hc.measurableSet_out Q₁)),
    lintegral_indicator (hc.measurableSet_out Q₁), lintegral_indicator (hc.measurableSet_out Q₂),
    setLIntegral_const, setLIntegral_const, one_mul]
  rfl

/-- Probabilities of disjoint events of one run add up to at most `1`. -/
theorem outProb_add_sum_le {α κ : Type} {c : Comp α} (hc : c.Meas) (Q : α → Prop)
    (R : κ → α → Prop) (S : Finset κ) (hQR : ∀ b ∈ S, ∀ v, Q v → ¬ R b v)
    (hRR : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → ∀ v, R b v → ¬ R b' v) :
    c.outProb Q + ∑ b ∈ S, c.outProb (R b) ≤ 1 := by
  classical
  unfold outProb
  rw [← measure_biUnion_finset (fun b hb b' hb' hbb' => ?_)
    (fun b _ => hc.measurableSet_out (R b)), ← measure_union ?_
    (Finset.measurableSet_biUnion S fun b _ => hc.measurableSet_out (R b))]
  · exact prob_le_one
  · rw [Set.disjoint_left]
    rintro ω ⟨v, hv, hq⟩ h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
    obtain ⟨b, hb, v', hv', hr⟩ := h
    rw [hv] at hv'; cases hv'
    exact hQR b hb v hq hr
  · rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨v, hv, hr⟩ ⟨v', hv', hr'⟩
    rw [hv] at hv'; cases hv'
    exact hRR b hb b' hb' hbb' v hr hr'

end Comp

namespace TrialLE

variable {α β : Type} [Sized α]

open Classical in
/-- The exact coin, read as a trial: accept `b` with probability `r`, skip with `1 − r`. -/
theorem coin_map_probs (b : β) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∀ b', (Dist.map (fun x => if x then TrialStep.accept b else .skip) (coin r)).prob
      (· = .accept b') = if b = b' then r else 0) ∧
    (Dist.map (fun x => if x then TrialStep.accept b else .skip) (coin r)).prob (· = .skip) =
      1 - r := by
  classical
  have hm : min 1 r = r := min_eq_right h1
  rcases h0.lt_or_eq with hr | hr
  · refine ⟨fun b' => ?_, ?_⟩
    · by_cases hb : b = b' <;>
        simp [Dist.prob, Dist.expect, Dist.map, coin, hr, Dist.bernoulli, hm, hb]
    · simp [Dist.prob, Dist.expect, Dist.map, coin, hr, Dist.bernoulli, hm]
  · subst hr
    refine ⟨fun b' => ?_, ?_⟩ <;> simp [Dist.prob, Dist.expect, Dist.map, coin, Dist.pure]

/-- The law of a computation after the capped Bernoulli coin. -/
theorem outProb_bernoulli_bind (prim : Primitives) {P Q T : ℕ} (hPQ : P ≤ Q) (hQ : 1 ≤ Q)
    (hT : 1 ≤ T) {γ : Type} {k : Option Bool → Comp γ} (hk : ∀ x, (k x).Meas) (R : γ → Prop) :
    ((prim.bernoulli P Q T hPQ hQ hT).1 >>=ᶜ k).outProb R =
      (k none).outProb R * failProb (prim.bernoulli P Q T hPQ hQ hT).1 +
      ((k (some true)).outProb R * ((1 - failProb (prim.bernoulli P Q T hPQ hQ hT).1) * P / Q) +
       (k (some false)).outProb R *
        ((1 - failProb (prim.bernoulli P Q T hPQ hQ hT).1) * (Q - P : ℕ) / Q)) := by
  classical
  obtain ⟨⟨hm, -, hv⟩, -, ht, hf⟩ := (prim.bernoulli P Q T hPQ hQ hT).2
  set c := (prim.bernoulli P Q T hPQ hQ hT).1
  have hs : coinMeasure {ω | ∀ v ∈ ({none, some true, some false} : Finset (Option Bool)),
      c.out ω ≠ some v} = 0 := by
    have : {ω | ∀ v ∈ ({none, some true, some false} : Finset (Option Bool)),
        c.out ω ≠ some v} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨v, ho, -⟩ := hv ω
      rcases v with _ | _ | _
      · exact ⟨none, by simp, by simp [ho]⟩
      · exact ⟨some false, by simp, by simp [ho]⟩
      · exact ⟨some true, by simp, by simp [ho]⟩
    rw [this, measure_empty]
  rw [Comp.outProb_bind_out hm hk, Comp.lintegral_out_eq_sum hm _ hs]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    Comp.outProb_eq_failProb, Comp.outProb_eq_sampleProb, Comp.outProb_eq_sampleProb, ht, hf]

/-- **The capped exact `Bernoulli(P/Q)` coin** (§2.1, PDF p. 8: "Bernoulli(`P/Q`) … Capping at
`T` attempts fails with probability `< 2⁻ᵀ`"): against the exact coin of probability `P/Q`, each
outcome keeps the fraction `1 − 2⁻ᵀ`, and `FAIL` has probability `≤ 2⁻ᵀ`. -/
theorem drawB (prim : Primitives) {P Q T : ℕ} (hPQ : P ≤ Q) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    {proj : α → β} (a : α) {k : Option Bool → Comp (TrialStep α)}
    (k0 : k none = Comp.pure .fail) (k1 : k (some true) = Comp.pure (.accept a))
    (k2 : k (some false) = Comp.pure .skip) {r : ℝ} (hr : r = (P : ℝ) / Q) :
    TrialLE (prim.drawB P Q T >>=ᶜ k) proj
      (Dist.map (fun x => if x then TrialStep.accept (proj a) else .skip) (coin r))
      (1 - 2⁻¹ ^ T) (2⁻¹ ^ T) := by
  classical
  have hkm : ∀ x, (k x).Meas := fun x => by
    rcases x with _ | _ | _
    · rw [k0]; exact Comp.meas_pure _
    · rw [k2]; exact Comp.meas_pure _
    · rw [k1]; exact Comp.meas_pure _
  have hd : prim.drawB P Q T = (prim.bernoulli P Q T hPQ hQ hT).1 := by
    unfold Primitives.drawB; rw [dif_pos (⟨hPQ, hQ, hT⟩ : P ≤ Q ∧ 1 ≤ Q ∧ 1 ≤ T)]
  rw [hd]
  obtain ⟨⟨hm, -, -⟩, hf, -, -⟩ := (prim.bernoulli P Q T hPQ hQ hT).2
  set f := failProb (prim.bernoulli P Q T hPQ hQ hT).1 with hfdef
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hQr]; exact_mod_cast hPQ
  obtain ⟨hacc, hskip⟩ := coin_map_probs (proj a) hr0 hr1
  have hofr : ENNReal.ofReal r = (P : ℝ≥0∞) / Q := by
    rw [hr, ENNReal.ofReal_div_of_pos hQr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hofs : ENNReal.ofReal (1 - r) = ((Q - P : ℕ) : ℝ≥0∞) / Q := by
    have : 1 - r = ((Q - P : ℕ) : ℝ) / Q := by
      rw [hr, Nat.cast_sub hPQ]; field_simp
    rw [this, ENNReal.ofReal_div_of_pos hQr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hf1 : 1 - f ≤ 1 := tsub_le_self
  have hfT : 1 - 2⁻¹ ^ T ≤ 1 - f := tsub_le_tsub_left hf.le _
  have e0 : ∀ R : TrialStep α → Prop, ¬ R .fail →
      (Comp.pure (TrialStep.fail : TrialStep α)).outProb R = 0 :=
    fun R h => outProb_pure_false _ R h
  have e1 : ∀ R : TrialStep α → Prop, ¬ R .skip →
      (Comp.pure (TrialStep.skip : TrialStep α)).outProb R = 0 :=
    fun R h => outProb_pure_false _ R h
  refine ⟨Comp.meas_bind hm hkm, fun b => ?_, fun b => ?_, ?_, ?_⟩
  · rw [outProb_bernoulli_bind prim hPQ hQ hT hkm, k0, k1, k2, hacc, e0 _ id, e1 _ id, zero_mul,
      zero_add, zero_mul, add_zero]
    by_cases hb : proj a = b
    · rw [outProb_pure_true (TrialStep.accept a) (TrialStep.IsAcc proj b) hb, if_pos hb, one_mul,
        hofr]
      exact ENNReal.div_le_div_right (mul_le_of_le_one_left zero_le hf1) _
    · rw [outProb_pure_false (TrialStep.accept a) (TrialStep.IsAcc proj b) hb, zero_mul]
      exact zero_le
  · rw [outProb_bernoulli_bind prim hPQ hQ hT hkm, k0, k1, k2, hacc, e0 _ id, e1 _ id, zero_mul,
      zero_add, zero_mul, add_zero]
    by_cases hb : proj a = b
    · rw [outProb_pure_true (TrialStep.accept a) (TrialStep.IsAcc proj b) hb, if_pos hb, one_mul,
        hofr, ← mul_div_assoc]
      exact ENNReal.div_le_div_right (mul_le_mul' hfT le_rfl) _
    · rw [if_neg hb, ENNReal.ofReal_zero, mul_zero]; exact zero_le
  · rw [outProb_bernoulli_bind prim hPQ hQ hT hkm, k0, k1, k2, hskip, hofs,
      e0 _ (by simp), outProb_pure_false _ (· = TrialStep.skip) (by simp),
      outProb_pure_true _ (· = TrialStep.skip) rfl, zero_mul, zero_add, zero_mul, zero_add, one_mul]
    exact ENNReal.div_le_div_right (mul_le_of_le_one_left zero_le hf1) _
  · rw [outProb_bernoulli_bind prim hPQ hQ hT hkm, k0, k1, k2,
      outProb_pure_true _ (· = TrialStep.fail) rfl, e1 _ (by simp),
      outProb_pure_false _ (· = TrialStep.fail) (by simp), zero_mul, zero_mul, add_zero, add_zero,
      one_mul]
    exact hf.le

/-- **The capped uniform draw in front of the trial.** The draw `bx` returns each point of `S`
with the same probability `u` and nothing else but `none` (timeout, probability `≤ δ_b`); after
`none` the trial is `FAIL`, after `some w` it is `k (some w)`, compared with `F w`. Against the
exact trial "draw `w ∼ Unif(S)`, then `F w`", each accept keeps the fraction `(1 − δ_b) κ` and
`FAIL` has probability `≤ δ_b + δ`. -/
theorem box {γ : Type} [DecidableEq γ] [Sized γ] [Countable γ] {S : Finset γ} (hS : S.Nonempty)
    {bx : Comp (Option γ)} (hbx : bx.Meas) (hhalt : bx.Returns) {u : ℝ≥0∞}
    (hu : ∀ w, bx.outProb (· = some w) = if w ∈ S then u else 0)
    {δb : ℝ≥0∞} (hnone : bx.outProb (· = none) ≤ δb)
    {k : Option γ → Comp (TrialStep α)} (hk0 : k none = Comp.pure .fail)
    (hkm : ∀ x, (k x).Meas) {F : γ → Dist (TrialStep β)} (hF : ∀ w, (F w).Valid)
    {proj : α → β} {κ δ : ℝ≥0∞} (hR : ∀ w ∈ S, TrialLE (k (some w)) proj (F w) κ δ) :
    TrialLE (bx >>=ᶜ k) proj (Dist.bind (Dist.uniform S) F) ((1 - δb) * κ) (δb + δ) := by
  classical
  have hcard : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hcard' : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcR : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  -- the draw's output lies in `{none} ∪ some '' S` almost surely
  have hae : coinMeasure {ω | ∀ v ∈ insert none (S.image some), bx.out ω ≠ some v} = 0 := by
    refine measure_mono_null (t := ⋃ w : γ, ⋃ (_ : w ∉ S), {ω | bx.out ω = some (some w)})
      (fun ω hω => ?_) (measure_iUnion_null fun w => measure_iUnion_null fun hw => by
        have := hu w; rw [if_neg hw] at this; simpa [Comp.outProb] using this)
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_image] at hω
    obtain ⟨⟨v, k'⟩, hv⟩ := Option.isSome_iff_exists.1 (hhalt ω)
    have ho : bx.out ω = some v := by simp [Comp.out, hv]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases v with _ | w
    · exact absurd ho (hω none (Or.inl rfl))
    · refine ⟨w, fun hw => hω (some w) (Or.inr ⟨w, hw, rfl⟩) ho, ho⟩
  -- the law after the draw
  have hlaw : ∀ R : TrialStep α → Prop, (bx >>=ᶜ k).outProb R =
      (k none).outProb R * bx.outProb (· = none) + ∑ w ∈ S, (k (some w)).outProb R * u := by
    intro R
    rw [Comp.outProb_bind_out hbx hkm, Comp.lintegral_out_eq_sum hbx _ hae,
      Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    congr 1
    exact Finset.sum_congr rfl fun w hw => by rw [hu w, if_pos hw]
  -- total mass
  have hsum : (S.card : ℝ≥0∞) * u + bx.outProb (· = none) = 1 := by
    have h1 : ∫⁻ ω, (bx.out ω).elim 0 (fun _ => (1 : ℝ≥0∞)) ∂coinMeasure = 1 := by
      have : ∀ ω, (bx.out ω).elim 0 (fun _ => (1 : ℝ≥0∞)) = 1 := fun ω => by
        obtain ⟨⟨v, k'⟩, hv⟩ := Option.isSome_iff_exists.1 (hhalt ω)
        simp [Comp.out, hv]
      simp [this]
    rw [Comp.lintegral_out_eq_sum hbx _ hae, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h1
    rw [Finset.sum_congr rfl fun w hw => by rw [hu w, if_pos hw], Finset.sum_const,
      nsmul_eq_mul] at h1
    simpa [add_comm] using h1
  -- the exact law
  have hdist : ∀ R : TrialStep β → Prop,
      (Dist.bind (Dist.uniform S) F).prob R = (∑ w ∈ S, (F w).prob R) / S.card := by
    intro R; unfold Dist.prob; rw [Dist.expect_bind, Dist.expect_uniform]
  have hofr : ∀ R : TrialStep β → Prop, ENNReal.ofReal ((Dist.bind (Dist.uniform S) F).prob R) =
      (∑ w ∈ S, ENNReal.ofReal ((F w).prob R)) / S.card := by
    intro R
    rw [hdist, ENNReal.ofReal_div_of_pos hcR, ENNReal.ofReal_sum_of_nonneg
      (fun w _ => Dist.prob_nonneg (hF w).1 R), ENNReal.ofReal_natCast]
  -- `u ≤ 1/|S|` and `(1 − δ_b)/|S| ≤ u`
  have hnt : bx.outProb (· = none) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hSu : (S.card : ℝ≥0∞) * u ≤ 1 := le_trans le_self_add hsum.le
  have hule : ∀ x : ℝ≥0∞, x * u ≤ x / S.card := fun x => by
    rw [div_eq_mul_inv]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hSu
  have hSu' : 1 - δb ≤ (S.card : ℝ≥0∞) * u := by
    have : (S.card : ℝ≥0∞) * u = 1 - bx.outProb (· = none) :=
      ENNReal.eq_sub_of_add_eq hnt hsum
    rw [this]; exact tsub_le_tsub_left hnone _
  have huge : ∀ x : ℝ≥0∞, (1 - δb) * (x / S.card) ≤ x * u := fun x => by
    calc (1 - δb) * (x / S.card) ≤ ((S.card : ℝ≥0∞) * u) * (x / S.card) :=
          mul_le_mul' hSu' le_rfl
      _ = x * u * ((S.card : ℝ≥0∞) / S.card) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = x * u := by rw [ENNReal.div_self hcard hcard', mul_one]
  refine ⟨Comp.meas_bind hbx hkm, fun b => ?_, fun b => ?_, ?_, ?_⟩
  · rw [hlaw, hk0, outProb_pure_false _ _ (by simp [TrialStep.IsAcc]), zero_mul, zero_add, hofr]
    calc ∑ w ∈ S, (k (some w)).outProb (TrialStep.IsAcc proj b) * u
        ≤ ∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .accept b)) * u :=
          Finset.sum_le_sum fun w hw => mul_le_mul' ((hR w hw).acc_le b) le_rfl
      _ = (∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .accept b))) * u := by
          rw [Finset.sum_mul]
      _ ≤ _ := hule _
  · rw [hlaw, hk0, outProb_pure_false _ _ (by simp [TrialStep.IsAcc]), zero_mul, zero_add, hofr]
    calc (1 - δb) * κ * ((∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .accept b))) / S.card)
        = κ * ((1 - δb) * ((∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .accept b))) / S.card)) := by
          ring
      _ ≤ κ * ((∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .accept b))) * u) :=
          mul_le_mul' le_rfl (huge _)
      _ = ∑ w ∈ S, κ * ENNReal.ofReal ((F w).prob (· = .accept b)) * u := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun w hw => mul_le_mul' ((hR w hw).acc_ge b) le_rfl
  · rw [hlaw, hk0, outProb_pure_false _ _ (by simp), zero_mul, zero_add, hofr]
    calc ∑ w ∈ S, (k (some w)).outProb (· = .skip) * u
        ≤ ∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .skip)) * u :=
          Finset.sum_le_sum fun w hw => mul_le_mul' ((hR w hw).skip_le) le_rfl
      _ = (∑ w ∈ S, ENNReal.ofReal ((F w).prob (· = .skip))) * u := by rw [Finset.sum_mul]
      _ ≤ _ := hule _
  · rw [hlaw, hk0, Comp.outProb_pure, if_pos rfl, one_mul]
    refine add_le_add hnone ?_
    calc ∑ w ∈ S, (k (some w)).outProb (· = .fail) * u ≤ ∑ w ∈ S, δ * u :=
          Finset.sum_le_sum fun w hw => mul_le_mul' (hR w hw).fail_le le_rfl
      _ = δ * ((S.card : ℝ≥0∞) * u) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ * 1 := mul_le_mul' le_rfl hSu
      _ = δ := mul_one δ

end TrialLE

/-! ### The trial loop -/

namespace TrialLE

variable {α β : Type} [Sized α]

theorem meas_trialPass {trial : Comp (TrialStep α)} (h : trial.Meas) (u : Unit)
    (s : TrialStep α) : (Comp.trialPass trial u s).Meas := by
  rcases s with _ | _ | g | a
  · exact h
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _

theorem meas_trialLoopC {trial : Comp (TrialStep α)} (h : trial.Meas) :
    ∀ T, (Comp.trialLoopC trial T).Meas :=
  fun _ => Comp.meas_bind (Comp.meas_iterate _ (meas_trialPass h) _ _) fun _ => Comp.meas_pure _

/-- From a state that ends the loop (not `skip`), the remaining trials keep it. -/
theorem out_iterate_trialPass_done (trial : Comp (TrialStep α)) {s : TrialStep α}
    (hs : s ≠ .skip) : ∀ (T : ℕ) (ω : ℕ → Bool),
    (Comp.iterate (Comp.trialPass trial) (List.replicate T ()) s).out ω = some s
  | 0, ω => rfl
  | T + 1, ω => by
    have hp : Comp.trialPass trial () s = Comp.pure s := by
      rcases s with _ | _ | g | a
      · exact absurd rfl hs
      · rfl
      · rfl
      · rfl
    rw [List.replicate_succ, Comp.out_iterate_cons, hp]
    exact out_iterate_trialPass_done trial hs T (odds ω)

/-- No trial: "If no trial accepts, output `FAIL`". -/
theorem out_trialLoopC_zero (trial : Comp (TrialStep α)) (ω : ℕ → Bool) :
    (Comp.trialLoopC trial 0).out ω = some .fail := rfl

/-- The trial loop after one trial with outcome `o` (Definition 4.5, PDF p. 38): a skip runs the
remaining `T` trials; otherwise the outcome is the output. -/
noncomputable def trialNext (trial : Comp (TrialStep α)) (T : ℕ) : TrialStep α → Comp (DOut α)
  | .skip => Comp.trialLoopC trial T
  | o => Comp.pure o.toDOut

/-- **The law of the trial loop, one trial at a time**: the first trial, then `trialNext`. -/
theorem outProb_trialLoopC_succ {trial : Comp (TrialStep α)} (h : trial.Meas) (T : ℕ)
    (Q : DOut α → Prop) : (Comp.trialLoopC trial (T + 1)).outProb Q =
      ∫⁻ ω, (trial.out ω).elim 0 (fun o => (trialNext trial T o).outProb Q) ∂coinMeasure := by
  classical
  have hit := Comp.meas_iterate _ (meas_trialPass h)
  unfold Comp.trialLoopC
  rw [Comp.outProb_bind_pure (hit _ _), List.replicate_succ,
    Comp.outProb_iterate_cons _ (meas_trialPass h)]
  refine lintegral_congr fun ω => ?_
  change ((trial.out ω).elim 0 fun s' => _) = _
  rcases trial.out ω with _ | o
  · rfl
  · simp only [Option.elim_some]
    rcases o with _ | _ | g | a
    · simp only [trialNext]
      unfold Comp.trialLoopC
      rw [Comp.outProb_bind_pure (hit _ _)]
    all_goals
      simp only [trialNext]
      rw [Comp.outProb_of_out (out_iterate_trialPass_done trial (by simp) T), Comp.outProb_pure]

/-- One more trial: `Pr[accept b within T+1] = Pr[skip] Pr[accept b within T] + Pr[accept b]`. -/
theorem trialLoopC_ok_succ {trial : Comp (TrialStep α)} (h : trial.Meas) (proj : α → β) (b : β)
    (T : ℕ) : (Comp.trialLoopC trial (T + 1)).outProb (DOut.IsOk proj b) =
      (Comp.trialLoopC trial T).outProb (DOut.IsOk proj b) * trial.outProb (· = .skip) +
        trial.outProb (TrialStep.IsAcc proj b) := by
  classical
  rw [outProb_trialLoopC_succ h]
  rw [← Comp.lintegral_pred_two h (Q₁ := (· = .skip)) (Q₂ := TrialStep.IsAcc proj b)
    (fun v hv => by subst hv; simp [TrialStep.IsAcc])]
  refine lintegral_congr fun ω => ?_
  rcases trial.out ω with _ | o
  · rfl
  · rcases o with _ | _ | g | a <;> simp only [trialNext, TrialStep.toDOut]
    · simp
    · simp [outProb_pure_false _ _ (show ¬ DOut.IsOk proj b DOut.fail from id), TrialStep.IsAcc]
    · simp [outProb_pure_false _ _ (show ¬ DOut.IsOk proj b (DOut.split g) from id),
        TrialStep.IsAcc]
    · simp only [Option.elim_some, reduceCtorEq, if_false]
      rw [Comp.outProb_pure]
      simp only [DOut.IsOk, TrialStep.IsAcc]
      congr

/-- One more trial: `Pr[FAIL within T+1] = Pr[skip] Pr[FAIL within T] + Pr[FAIL]`. -/
theorem trialLoopC_fail_succ {trial : Comp (TrialStep α)} (h : trial.Meas) (T : ℕ) :
    (Comp.trialLoopC trial (T + 1)).outProb (· = .fail) =
      (Comp.trialLoopC trial T).outProb (· = .fail) * trial.outProb (· = .skip) +
        trial.outProb (· = .fail) := by
  classical
  rw [outProb_trialLoopC_succ h]
  rw [← Comp.lintegral_pred_two h (Q₁ := (· = .skip)) (Q₂ := (· = .fail))
    (fun v hv => by subst hv; simp)]
  refine lintegral_congr fun ω => ?_
  rcases trial.out ω with _ | o
  · rfl
  · rcases o with _ | _ | g | a <;> simp only [trialNext, TrialStep.toDOut]
    · simp
    · simp [Comp.outProb_pure]
    · simp [Comp.outProb_pure]
    · simp [Comp.outProb_pure]

/-- The exact loop: `Pr[ok b within T+1] = Pr[skip] Pr[ok b within T] + Pr[accept b]`. -/
theorem trialLoop_ok_succ (d : Dist (TrialStep β)) (b : β) (T : ℕ) :
    (trialLoop (T + 1) d).prob (· = .ok b) =
      d.prob (· = .skip) * (trialLoop T d).prob (· = .ok b) + d.prob (· = .accept b) := by
  classical
  unfold Dist.prob
  simp only [trialLoop]
  rw [Dist.expect_bind]
  refine (Dist.expect_congr (ψ := fun o =>
      (trialLoop T d).expect (fun o => if o = .ok b then (1 : ℝ) else 0) *
        (if o = TrialStep.skip then 1 else 0) + (if o = TrialStep.accept b then 1 else 0))
      fun o _ => ?_).trans ?_
  · cases o with
    | skip => simp
    | fail => simp
    | split g => simp
    | accept c =>
      by_cases hc : c = b
      · subst hc; simp
      · simp [hc]
  rw [Dist.expect_add, Dist.expect_const_mul, mul_comm]

/-- **Accepting `b` in the capped loop is at most as likely as in the exact loop.** -/
theorem trialLoopC_ok_le {trial : Comp (TrialStep α)} {proj : α → β} {d : Dist (TrialStep β)}
    {κ δ : ℝ≥0∞} (h : TrialLE trial proj d κ δ) (hd : d.Valid) (b : β) :
    ∀ T, (Comp.trialLoopC trial T).outProb (DOut.IsOk proj b) ≤
      ENNReal.ofReal ((trialLoop T d).prob (· = .ok b))
  | 0 => by
    classical
    rw [Comp.outProb_of_out (out_trialLoopC_zero trial)]
    simp [DOut.IsOk]
  | T + 1 => by
    have hs := Dist.prob_nonneg hd.1 (· = TrialStep.skip)
    have hl := Dist.prob_nonneg (valid_trialLoop T hd).1 (· = DOut.ok b)
    rw [trialLoopC_ok_succ h.meas, trialLoop_ok_succ, ENNReal.ofReal_add (mul_nonneg hs hl)
      (Dist.prob_nonneg hd.1 _), ENNReal.ofReal_mul hs, mul_comm (ENNReal.ofReal _)]
    exact add_le_add (mul_le_mul' (trialLoopC_ok_le h hd b T) h.skip_le) (h.acc_le b)

/-- **The capped loop's failure** ("If no trial accepts, output `FAIL`", and a capped draw's
`FAIL`): `Pr[FAIL] ≤ T δ + Pr[skip]^T`. -/
theorem trialLoopC_fail_le {trial : Comp (TrialStep α)} (htm : trial.Meas) {δ : ℝ≥0∞}
    (hδ : trial.outProb (· = .fail) ≤ δ) :
    ∀ T, (Comp.trialLoopC trial T).outProb (· = .fail) ≤
      T * δ + trial.outProb (· = .skip) ^ T
  | 0 => by
    classical
    rw [Comp.outProb_of_out (out_trialLoopC_zero trial)]
    simp
  | T + 1 => by
    rw [trialLoopC_fail_succ htm]
    have hs1 : trial.outProb (· = .skip) ≤ 1 := prob_le_one
    have ih := trialLoopC_fail_le htm hδ T
    calc (Comp.trialLoopC trial T).outProb (· = .fail) * trial.outProb (· = .skip) +
          trial.outProb (· = .fail)
        ≤ (T * δ + trial.outProb (· = .skip) ^ T) * trial.outProb (· = .skip) + δ :=
          add_le_add (mul_le_mul' ih le_rfl) hδ
      _ = T * δ * trial.outProb (· = .skip) + trial.outProb (· = .skip) ^ (T + 1) + δ := by
          rw [add_mul, pow_succ]
      _ ≤ T * δ * 1 + trial.outProb (· = .skip) ^ (T + 1) + δ := by gcongr
      _ = ((T + 1 : ℕ) : ℝ≥0∞) * δ + trial.outProb (· = .skip) ^ (T + 1) := by
          push_cast; ring

/-- A skip and the accepts of distinct payloads are disjoint: `Pr[skip] + ∑_b Pr[accept b] ≤ 1`. -/
theorem skip_add_acc_le (trial : Comp (TrialStep α)) (htm : trial.Meas) (proj : α → β)
    (S : Finset β) :
    trial.outProb (· = .skip) + ∑ b ∈ S, trial.outProb (TrialStep.IsAcc proj b) ≤ 1 :=
  Comp.outProb_add_sum_le htm _ _ S (fun b _ v hv => by subst hv; simp [TrialStep.IsAcc])
    (fun b _ b' _ hbb' v h1 h2 => by
      rcases v with _ | _ | g | a
      · exact h1
      · exact h1
      · exact h1
      · exact hbb' (h1.symm.trans h2))

end TrialLE

end IntegerFactorization
