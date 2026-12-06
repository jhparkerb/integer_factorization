module

public import IntegerFactorization.Sec6.TreeLocalCBase
public import IntegerFactorization.Sec6.EqTtryComp
public import IntegerFactorization.Sec6.CharLaw

@[expose] public section

/-!
# Failure localization for the capped `DescentTree` (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "If `DescentTree(q₀)` outputs `FAIL`, then along the
chain of picks some node `r ≤ r_max` goes bad: its local goodness fails, it times out, its pick
lies outside `A_clean`, or `E_sk` holds." Here this is the induction for the capped
program `algNodeC`, `descentTreeC` (Definition 4.5 with the caps of p. 45), with the capped
quantities `nodeBadC`, `badSumC`, `rootSumC` (`Sec6/TreeMassC.lean`):

* `algNodeC_succ_fail`: the deterministic prefix of `AlgNode` (the gate `gcd(q, N)`, the checks,
  `j(q)`, `E_q`, `T_try(q)`, the sampler set-up) costs at most the indicator of `nodeBad`;
* `algNodeC_fail`: `Pr[AlgNode(v) = FAIL] ≤ ∑_{r < depth(v)} badSumC r v` (the fuel `J` is never
  reached: the depth is at most `(J − j(q) + 1)/2`);
* `descentTreeC_fail`, `descentTreeC_fail_le_sum_rootSumC`: `1 − Pr[DescentTree(q₀) ≠ FAIL] ≤
  ∑_{r ≤ r_max} rootSumC r`.
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- `c.Ok` for the computations of `Sec6/DescentTreeComp.lean` (structural). -/
macro "okn_tac" : tactic => `(tactic| (try dsimp only) <;> repeat' first
  | exact Comp.ok_pure _
  | exact DetCost.ok_run _
  | exact Comp.ok_charge _ _ _
  | assumption
  | (apply Primitives.ok_gcdC)
  | (apply Primitives.ok_dvdC)
  | (apply Primitives.ok_resC)
  | (apply Primitives.ok_polyLogC)
  | (apply DescCtx.ok_nonSkewC)
  | (apply DescCtx.ok_bucketC)
  | (apply DescCtx.ok_boxSetupC)
  | (apply DescCtx.ok_crossC)
  | (apply Comp.ok_absC)
  | (apply DescCtx.ok_factorPosC)
  | (apply Comp.ok_anyC)
  | (apply Comp.ok_anyPairC)
  | (apply Comp.ok_trialLoopC)
  | (apply DescCtx.ok_nodeTrialC)
  | (apply DescCtx.ok_rootTrialC)
  | (apply DescCtx.ok_kidsC)
  | (apply DescCtx.ok_algNodeC)
  | (apply Comp.ok_bindDC)
  | (apply Comp.ok_gateC)
  | (apply Comp.ok_bind)
  | (intro _)
  | (dsimp only)
  | split)

namespace Comp

variable {α : Type}

/-- The odd coins are fair coins. -/
theorem map_odds : coinMeasure.map odds = coinMeasure := by
  have h : odds = Prod.snd ∘ coinSplit := rfl
  rw [h, ← Measure.map_map measurable_snd measurePreserving_coinSplit.measurable,
    measurePreserving_coinSplit.map_eq, Measure.map_snd_prod, measure_univ, one_smul]

theorem toReal_det_le {β : Type} [Sized α] {c : Comp α} {v : α} (hv : ∀ ω, c.out ω = some v)
    (f : α → Comp β) (Q : β → Prop) :
    ((c >>=ᶜ f).outProb Q).toReal ≤ ((f v).outProb Q).toReal :=
  ENNReal.toReal_mono (outProb_ne_top _ _) (Comp.outProb_bind_det_le hv f Q)

/-- A computation that returns a value on every coin sequence: `Pr[P] + Pr[¬P] = 1`. -/
theorem outProb_add_not {c : Comp α} (hc : c.Ok) (P : α → Prop) :
    c.outProb P + c.outProb (fun v => ¬ P v) = 1 := by
  unfold Comp.outProb
  rw [← measure_union _ (hc.1.measurableSet_out _)]
  · have : {ω | ∃ v, c.out ω = some v ∧ P v} ∪ {ω | ∃ v, c.out ω = some v ∧ ¬ P v} =
        Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      obtain ⟨⟨v, k⟩, hv⟩ := Option.isSome_iff_exists.1 (hc.2 ω)
      have ho : c.out ω = some v := by simp [Comp.out, hv]
      by_cases h : P v
      · exact Or.inl ⟨v, ho, h⟩
      · exact Or.inr ⟨v, ho, h⟩
    rw [this, measure_univ]
  · rw [Set.disjoint_left]
    rintro ω ⟨v, hv, hp⟩ ⟨v', hv', hn⟩
    rw [hv] at hv'
    cases hv'
    exact hn hp

/-- `Pr[≠ FAIL] = 1 − Pr[FAIL]` for a computation that returns a value on every coin sequence. -/
theorem toReal_notFail {β : Type} {c : Comp (DOut β)} (hc : c.Ok) :
    (c.outProb DOut.NotFail).toReal = 1 - (c.outProb (· = .fail)).toReal := by
  have h := outProb_add_not hc (· = DOut.fail)
  have e : c.outProb (fun v => ¬ v = DOut.fail) = c.outProb DOut.NotFail :=
    outProb_congr_allOut (R := fun _ => True) (fun _ _ _ => trivial) fun v _ => by
      cases v <;> simp [DOut.NotFail]
  rw [e] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (outProb_ne_top _ _) (outProb_ne_top _ _), ENNReal.toReal_one] at h2
  linarith

end Comp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- The continuation of the capped `AlgNode` after an accepted payload (Definition 4.5(2), PDF
p. 39): "if `j ≤ J − 3`, recurse on the children" on side `ι` (sign `−σ_par`) and side `ι′`. -/
noncomputable def nodeContC [StatedStepCosts prim.C] (s : ℤ) (fuel : ℕ) (ι : Side) (j : ℕ)
    (H : List HEntry) (σ : ℤ)
    (acc : NodeAccTuple) : Comp (DOut (List NodeOut)) :=
  let w := acc.1.1
  let me : NodeOut := ⟨ι, w, σ, acc.2.1, acc.2.2⟩
  if j + 3 ≤ X.C.P.J then
    let H' := H ++ [(w, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
      if ι = .one then acc.1.2.2.1 else acc.1.2.1)]
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι) w acc.2.1 fun p r =>
        X.algNodeC prim fac s fuel ι p r H' (-σ)) fun rs₁ =>
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι.other) w acc.2.2 fun p r =>
        X.algNodeC prim fac s fuel ι.other p r H' σ) fun rs₂ =>
    Comp.pure (.ok (me :: (rs₁ ++ rs₂)))
  else Comp.pure (.ok [me])

/-- The continuation of the capped `DescentTree(q₀)` after the root pick (Definition 4.5(1)). -/
noncomputable def rootContC [StatedStepCosts prim.C] (s : ℤ)
    (acc : RootAccTuple) : Comp (DOut TreeOut) :=
  let w := acc.1.1
  factorPosC fac acc.2.1.2 >>=ᶜ fun fa' =>
  Comp.bindDC (X.kidsC prim (X.C.P.Y 2) (X.cds .one) w acc.2.2.2 fun p r =>
      X.algNodeC prim fac s X.C.P.J .one p r [(w, acc.2.1.1, acc.2.1.2)] 1) fun rs =>
  Comp.pure (.ok ⟨w, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩)

variable {X prim fac}

theorem ok_nodeContC [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) (fuel : ℕ)
    (ι : Side) (j : ℕ)
    (H : List HEntry) (σ : ℤ) (acc : NodeAccTuple) :
    (X.nodeContC prim fac s fuel ι j H σ acc).Ok := by
  unfold nodeContC
  okn_tac

theorem ok_rootContC [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ)
    (acc : RootAccTuple) :
    (X.rootContC prim fac s acc).Ok := by
  unfold rootContC
  okn_tac

theorem pf_pure_fail {β : Type} :
    ((Comp.pure (DOut.fail : DOut β)).outProb (· = .fail)).toReal = 1 := by
  rw [TrialLE.outProb_pure_true (DOut.fail : DOut β) (· = DOut.fail) rfl]; simp

theorem pf_pure_ne {β : Type} {o : DOut β} (h : o ≠ .fail) :
    ((Comp.pure o).outProb (· = .fail)).toReal = 0 := by
  rw [TrialLE.outProb_pure_false o (· = DOut.fail) h]; simp

open Classical in
/-- **The deterministic prefix of the capped `AlgNode`** (Definition 4.5(2), PDF pp. 38–39):
"if `1 < g* < N` output `SPLIT(g*)`; if `g* = N` … output `FAIL`"; the checks ("if any check
fails, output `FAIL`"); `j(q)`, `E_q`, `T_try(q)`, the sampler's set-up. Its failure is at most
the indicator of `nodeBad` plus the failure of the trial loop and its continuation. -/
theorem algNodeC_succ_fail [StatedStepCosts prim.C] (hP : X.C.P.Spec)
    (hL : LargeN X.C.P.N)
    {j₀ : ℕ} (v : TNode) (hj : j₀ < X.C.P.J) (hjb : X.C.P.InBucket j₀ v.q) (F : ℕ) (σ : ℤ) :
    ((X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) (F + 1) v.ι v.q v.rq v.H σ).outProb
        (· = .fail)).toReal ≤
      (if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0) +
        ((Comp.bindDC (X.trialOutC prim fac v)
          (X.nodeContC prim fac (X.C.P.sqrtHalf : ℤ) F v.ι (X.C.P.bucket v.q) v.H σ)).outProb
            (· = .fail)).toReal := by
  have h0 : 0 ≤ ((Comp.bindDC (X.trialOutC prim fac v)
      (X.nodeContC prim fac (X.C.P.sqrtHalf : ℤ) F v.ι (X.C.P.bucket v.q) v.H σ)).outProb
        (· = .fail)).toReal := ENNReal.toReal_nonneg
  have hI0 : (0 : ℝ) ≤ if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H
      then 1 else 0 := by split_ifs <;> norm_num
  rw [algNodeC]
  refine (Comp.toReal_det_le (prim.out_gcdC _ _) _ _).trans ?_
  try dsimp only
  rw [Int.gcd_natCast_natCast]
  unfold Comp.gateC
  by_cases h1 : 1 < Nat.gcd v.q X.C.P.N ∧ Nat.gcd v.q X.C.P.N < X.C.P.N
  · rw [if_pos h1, pf_pure_ne (by simp)]; positivity
  rw [if_neg h1]
  by_cases h2 : Nat.gcd v.q X.C.P.N = X.C.P.N
  · rw [if_pos h2, pf_pure_fail, if_pos (Or.inl h2)]; linarith
  rw [if_neg h2]
  refine (Comp.toReal_det_le (X.out_nonSkewC prim v.q v.rq) _ _).trans ?_
  try dsimp only
  by_cases h3 : X.C.P.NonSkewed v.q v.rq
  swap
  · rw [decide_eq_false h3, if_neg Bool.false_ne_true, pf_pure_fail,
      if_pos (Or.inr fun h => h3 h.1)]
    linarith
  rw [decide_eq_true h3, if_pos rfl]
  refine (Comp.toReal_det_le
    (Comp.out_anyC (fun e => decide ((v.q : ℤ) ∣ hyS v.ι.other e)) v.H
      (fun x _ ω => prim.out_dvdC _ _ ω)) _ _).trans ?_
  try dsimp only
  by_cases h4 : ∃ e ∈ v.H, (v.q : ℤ) ∣ hy v.ι.other e
  · have : v.H.any (fun e => decide ((v.q : ℤ) ∣ hyS v.ι.other e)) = true := by
      rw [List.any_eq_true]
      obtain ⟨e, he, hd⟩ := h4
      exact ⟨e, he, decide_eq_true hd⟩
    rw [this, if_pos rfl, pf_pure_fail, if_pos (Or.inr fun h => by
      obtain ⟨e, he, hd⟩ := h4; exact h.2.1 e he hd)]
    linarith
  have : v.H.any (fun e => decide ((v.q : ℤ) ∣ hyS v.ι.other e)) = false := by
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨e, he, hd⟩
    exact h4 ⟨e, he, of_decide_eq_true hd⟩
  rw [this, if_neg Bool.false_ne_true]
  refine (Comp.toReal_det_le
    (Comp.out_anyPairC (fun e₁ e₂ => decide ((v.q : ℤ) ∣
        |e₁.1.2 * e₂.1.1 - e₁.1.1 * e₂.1.2|)) v.H
      (fun x _ y _ ω => by
        rw [Comp.out_bind, out_crossC, Option.bind_some, Comp.out_bind, Comp.out_absC,
          Option.bind_some, prim.out_dvdC])) _ _).trans ?_
  try dsimp only
  by_cases h5 : ∃ t₁ t₂ : Fin v.H.length, t₁ < t₂ ∧
      (v.q : ℤ) ∣ ((v.H[t₁]).1.2 * (v.H[t₂]).1.1 - (v.H[t₁]).1.1 * (v.H[t₂]).1.2)
  · have : pairAny (fun e₁ e₂ => decide ((v.q : ℤ) ∣
        |e₁.1.2 * e₂.1.1 - e₁.1.1 * e₂.1.2|)) v.H = true := by
      rw [pairAny_eq_true_iff]
      obtain ⟨t₁, t₂, hlt, hd⟩ := h5
      exact ⟨t₁, t₂, hlt, decide_eq_true ((dvd_abs _ _).2 hd)⟩
    rw [this, if_pos rfl, pf_pure_fail, if_pos (Or.inr fun h => by
      obtain ⟨t₁, t₂, hlt, hd⟩ := h5; exact h.2.2 t₁ t₂ hlt hd)]
    linarith
  have : pairAny (fun e₁ e₂ => decide ((v.q : ℤ) ∣
      |e₁.1.2 * e₂.1.1 - e₁.1.1 * e₂.1.2|)) v.H = false := by
    rw [← Bool.not_eq_true, pairAny_eq_true_iff]
    rintro ⟨t₁, t₂, hlt, hd⟩
    exact h5 ⟨t₁, t₂, hlt, (dvd_abs _ _).1 (of_decide_eq_true hd)⟩
  rw [this, if_neg Bool.false_ne_true]
  have hchk : X.nodeChecks v.ι v.q v.rq v.H := ⟨h3, fun e he hd => h4 ⟨e, he, hd⟩,
    fun t₁ t₂ hlt hd => h5 ⟨t₁, t₂, hlt, hd⟩⟩
  have hng : ¬ (Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H) := by
    rintro (h | h)
    · exact h2 h
    · exact h hchk
  rw [if_neg hng, zero_add]
  refine (Comp.toReal_det_le (X.out_bucketC_bucket hP hL hj hjb) _ _).trans ?_
  refine (Comp.toReal_det_le (c := X.eqTtryC prim v.q 2)
    (v := (X.C.P.Efun v.q, X.C.P.Ttry v.q 2))
    (fun ω => by
      rw [X.out_eqTtryC prim v.q 2 hP hL
        (le_trans (le_trans hjb.2 (Params.Y_le_Q0 hP hL j₀)) X.C.P.Q0_le_N)
        (by have := hjb.1; omega)
        (Params.Efun_pos (by have := hjb.1; omega)) (by norm_num), Params.Ttry_two]) _ _).trans ?_
  exact Comp.toReal_det_le (X.out_boxSetupC_lg prim v.q v.rq) _ _

open Classical in
/-- **The children of an accepted pair in the capped tree** (PDF p. 40):
the program's children are among the relaxed children `kids v a`, and their gates pass; union
bound over the two sides. -/
theorem nodeContC_fail [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) {s : ℤ} (v : TNode)
    (F : ℕ) (σ : ℤ)
    (a : NodeAccTuple) (ha : X.NodeAccInv s v.ι v.q v.rq a) (hq0 : 0 < v.q)
    (hyc : X.C.P.ycap (X.C.P.bucket v.q) < X.C.N) (Ψ : TNode → ℝ) (hΨ0 : ∀ k, 0 ≤ Ψ k)
    (Hrec : ∀ (s' : Side) (p : ℕ) (σ' : ℤ), p.Prime → X.C.P.B < p →
      p ≤ X.C.P.ycap (X.C.P.bucket v.q) →
      ((X.algNodeC prim fac s F s' p (childRes p a.1.1)
          (v.H ++ [(a.1.1, X.fs .one a.1.1, X.fs .two a.1.1)]) σ').outProb (· = .fail)).toReal ≤
        Ψ ⟨s', p, childRes p a.1.1, v.H ++ [(a.1.1, X.fs .one a.1.1, X.fs .two a.1.1)]⟩) :
    ((X.nodeContC prim fac s F v.ι (X.C.P.bucket v.q) v.H σ a).outProb (· = .fail)).toReal ≤
      ((X.kids v a.1.1).map Ψ).sum := by
  obtain ⟨⟨w, fι, Co, Cι⟩, fS, fO⟩ := a
  obtain ⟨-, hgcd, h1, h2, h3, hqd, hC1, hC2, h4, h5⟩ := ha
  simp only at hgcd h1 h2 h3 hqd hC1 hC2 h4 h5 Hrec ⊢
  subst h1 h2 h3 h4 h5
  set H' := v.H ++ [(w, X.fs .one w, X.fs .two w)] with hH'
  set yc := X.C.P.ycap (X.C.P.bucket v.q) with hyc'
  have hsum0 : 0 ≤ ((X.kids v w).map Ψ).sum := DescCtx.list_sum_map_nonneg hΨ0 _
  have hne : v.ι.other ≠ v.ι := by cases v.ι <;> decide
  unfold nodeContC
  try dsimp only
  by_cases hj : X.C.P.bucket v.q + 3 ≤ X.C.P.J
  swap
  · rw [if_neg hj, pf_pure_ne (by simp)]; exact hsum0
  rw [if_pos hj]
  have hH : (v.H ++ [(w, if v.ι = .one then X.fs v.ι w else X.fs v.ι.other w,
      if v.ι = .one then X.fs v.ι.other w else X.fs v.ι w)]) = H' := by
    rw [hH']; cases v.ι <;> rfl
  rw [hH]
  -- one side: the program's children are among the relaxed ones
  have side : ∀ (s' : Side) (σ' : ℤ) (m : ℤ), m = X.Cside v.ι v.q w s' → 1 ≤ m →
      ((X.kidsC prim yc (X.cds s') w (facList m.toNat) fun p r =>
          X.algNodeC prim fac s F s' p r H' σ').outProb (· = .fail)).toReal ≤
        ((((childPrimes (X.Cside v.ι v.q w s') X.C.P.B yc 1).filter
          fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).map fun p => (⟨s', p, childRes p w, H'⟩ : TNode)).map
            Ψ).sum := by
    intro s' σ' m hm hm1
    have hdiv : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ X.fs s' w := by
      intro p hp hpm
      rw [hm] at hpm
      unfold Cside at hpm
      split_ifs at hpm with hs
      · subst hs
        obtain ⟨t, ht⟩ := hqd
        rw [ht, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq0.ne')] at hpm
        rw [ht]; exact dvd_mul_of_dvd_right hpm _
      · exact hpm
    refine (X.fail_kidsC_le prim hyc s' hgcd hm1 hdiv
      (fun p r => X.ok_algNodeC prim hfacOk s F s' p r H' σ')
      (fun p => Ψ ⟨s', p, childRes p w, H'⟩) (fun p => hΨ0 _) fun p hp => ?_).trans ?_
    · obtain ⟨hI, hpp, -, -, -⟩ := mem_childPrimes.1 hp
      obtain ⟨hBp, hpy⟩ := Finset.mem_Ioc.1 hI
      exact Hrec s' p σ' hpp hBp hpy
    · subst hm
      set l1 := childPrimes (X.Cside v.ι v.q w s') X.C.P.B yc (X.cds s')
      set l2 := (childPrimes (X.Cside v.ι v.q w s') X.C.P.B yc 1).filter
        fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2
      have hn1 : l1.Nodup := childPrimes_nodup _ _ _ _
      have hn2 : l2.Nodup := (childPrimes_nodup _ _ _ _).filter _
      have hsub : l1.toFinset ⊆ l2.toFinset := by
        intro p hp
        rw [List.mem_toFinset] at hp ⊢
        obtain ⟨hI, hpp, hpd, hpc, hodd⟩ := mem_childPrimes.1 hp
        have hb : ¬ (p : ℤ) ∣ w.2 :=
          X.C.not_dvd_snd hpp hgcd (c := X.vec s') (hdiv p hpp hpd) (by cases s' <;> exact hpc)
        exact List.mem_filter.2 ⟨mem_childPrimes.2 ⟨hI, hpp, hpd, fun h => hpp.one_lt.ne'
          (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), hodd⟩, decide_eq_true hb⟩
      calc (l1.map fun p => Ψ ⟨s', p, childRes p w, H'⟩).sum
          = ∑ p ∈ l1.toFinset, Ψ ⟨s', p, childRes p w, H'⟩ := (List.sum_toFinset _ hn1).symm
        _ ≤ ∑ p ∈ l2.toFinset, Ψ ⟨s', p, childRes p w, H'⟩ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hΨ0 _
        _ = _ := by rw [List.sum_toFinset _ hn2, List.map_map]; rfl
  have hS1 := side v.ι (-σ) (X.fs v.ι w / v.q) (by unfold Cside; rw [if_pos rfl]) hC1.1
  have hS2 := side v.ι.other σ (X.fs v.ι.other w) (by unfold Cside; rw [if_neg hne]) hC2.1
  set S2 := ((((childPrimes (X.Cside v.ι v.q w v.ι.other) X.C.P.B yc 1).filter
      fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).map fun p => (⟨v.ι.other, p, childRes p w, H'⟩ : TNode)).map
        Ψ).sum with hS2d
  have hS20 : 0 ≤ S2 := DescCtx.list_sum_map_nonneg hΨ0 _
  refine (Comp.fail_bindDC_le_const
    (X.ok_kidsC prim _ _ _ _ fun p r => X.ok_algNodeC prim hfacOk _ _ _ _ _ _ _).1
    (fun _ => (Comp.ok_bindDC (X.ok_kidsC prim _ _ _ _ fun p r =>
      X.ok_algNodeC prim hfacOk _ _ _ _ _ _ _) fun _ => Comp.ok_pure _).1) hS20
    fun rs₁ => ?_).trans ?_
  · refine (Comp.fail_bindDC_le_const
      (X.ok_kidsC prim _ _ _ _ fun p r => X.ok_algNodeC prim hfacOk _ _ _ _ _ _ _).1
      (fun _ => Comp.meas_pure _) le_rfl fun _ => by rw [pf_pure_ne (by simp)]).trans ?_
    rw [add_zero]; exact hS2
  · unfold kids
    rw [if_pos hj]
    simp only [List.map_append, List.sum_append, List.map_map]
    rw [← hH', ← hyc']
    have := add_le_add hS1 (le_refl S2)
    simp only [hS2d, List.map_map] at this
    rw [hS2d]; simp only [List.map_map]
    exact this

/-- `Q₀ < N` (`4Q₀^{2r₀} ≤ N`). -/
theorem Q0_lt_N (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (hQ1 : 1 ≤ X.C.P.Q0) :
    X.C.P.Q0 < X.C.N := by
  have h4 := Params.Q0_spec (P := X.C.P) hP.four_le_N
  have hr : 1 ≤ 2 * X.C.P.r0 := by
    have := (Params.r0_bounds (P := X.C.P) (by
      have hΥ := abs_le.1 hP.Υh_near; have := hL.U
      have : (0 : ℝ) ≤ X.C.P.Υh := by linarith
      exact_mod_cast this)).1
    have hΥ := abs_le.1 hP.Υh_near; have := hL.U
    have : (1 : ℝ) ≤ X.C.P.r0 := by linarith
    have : 1 ≤ X.C.P.r0 := by exact_mod_cast this
    omega
  have : X.C.P.Q0 ≤ X.C.P.Q0 ^ (2 * X.C.P.r0) := Nat.le_self_pow (by omega) _
  show X.C.P.Q0 < X.C.P.N; omega

open Classical in
/-- **Failure localization at an algebraic node of the capped tree** (PDF
p. 40): `Pr[AlgNode(v) = FAIL] ≤ ∑_{r < depth(v)} badSumC r v`. Union bound over the
children (`nodeContC_fail`) along the relaxed tree; the bucket index rises by `≥ 2` per level,
so the depth is `≤ (J − j(q) + 1)/2` and the fuel is never reached. -/
theorem algNodeC_fail [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) :
    ∀ (F : ℕ) (v : TNode) (σ : ℤ), (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j v.q) →
      depth X.C.P v.q ≤ F →
      ((X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) F v.ι v.q v.rq v.H σ).outProb
          (· = .fail)).toReal ≤
        ∑ r ∈ Finset.range (depth X.C.P v.q), X.badSumC prim fac r v := by
  intro F
  induction F with
  | zero =>
    intro v σ ⟨j, hj, hjb⟩ hF
    have := Params.bucket_eq hP hL hj hjb
    unfold depth at hF; omega
  | succ F ih =>
    intro v σ ⟨j, hj, hjb⟩ hF
    have hbk := Params.bucket_eq hP hL hj hjb
    obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hjb
    set D := depth X.C.P v.q with hD
    have hD1 : 1 ≤ D := by rw [hD]; unfold depth; omega
    have hsumnn : 0 ≤ ∑ r ∈ Finset.range D, X.badSumC prim fac r v :=
      Finset.sum_nonneg fun r _ => X.badSumC_nonneg prim fac r v
    have hv1 := Comp.toReal_outProb_le_one
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) (F + 1) v.ι v.q v.rq v.H σ) (· = .fail)
    have e0 : X.badSumC prim fac 0 v = X.nodeBadC prim fac v := rfl
    have h6 : ∑ r ∈ Finset.range D, X.badSumC prim fac r v =
        X.badSumC prim fac 0 v + ∑ r ∈ Finset.range (D - 1), X.badSumC prim fac (r + 1) v := by
      rw [show D = (D - 1) + 1 by omega, Finset.sum_range_succ', Nat.add_sub_cancel]; ring
    have hsucc0 : 0 ≤ ∑ r ∈ Finset.range (D - 1), X.badSumC prim fac (r + 1) v :=
      Finset.sum_nonneg fun r _ => X.badSumC_nonneg prim fac _ v
    -- non-locally-good nodes
    by_cases hLG : ¬ X.LocGood v
    · have : X.nodeBadC prim fac v = 1 := by unfold nodeBadC; rw [if_neg hLG]
      linarith
    push Not at hLG
    refine (X.algNodeC_succ_fail hP hL v hj hjb F σ).trans ?_
    -- children budget
    set Ψ : TNode → ℝ := fun k => ∑ r ∈ Finset.range (D - 1), X.badSumC prim fac r k with hΨ
    have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => Finset.sum_nonneg fun r _ => X.badSumC_nonneg prim fac r k
    have hQN := X.Q0_lt_N hP hL (by omega)
    have hyc : X.C.P.ycap (X.C.P.bucket v.q) < X.C.N :=
      lt_of_le_of_lt (Params.Y_le_Q0 hP hL _) hQN
    have Hrec : ∀ (w : ℤ × ℤ) (s : Side) (p : ℕ) (σ' : ℤ), p.Prime → X.C.P.B < p →
        p ≤ X.C.P.ycap (X.C.P.bucket v.q) →
        ((X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) F s p (childRes p w)
            (v.H ++ [(w, X.fs .one w, X.fs .two w)]) σ').outProb (· = .fail)).toReal ≤
          Ψ ⟨s, p, childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ := by
      intro w s p σ' hpp hBp hpy
      obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL hBp hpy
      rw [hbk] at hj'
      have hbk' := Params.bucket_eq hP hL hj'J hj'b
      have hdk : depth X.C.P p ≤ D - 1 := by
        rw [hD]; unfold depth; rw [hbk, hbk']; omega
      have hDF : D ≤ F + 1 := hF
      have := ih ⟨s, p, childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ σ' ⟨j', hj'J, hj'b⟩
        (show depth X.C.P p ≤ F by omega)
      refine this.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk)
        fun r _ _ => X.badSumC_nonneg prim fac r _
    set bnd : ℤ × ℤ → ℝ := fun w => if X.Nice v w then ((X.kids v w).map Ψ).sum else 1
      with hbnd
    have hbnd0 : ∀ w, 0 ≤ bnd w := fun w => by
      simp only [hbnd]; split_ifs
      · exact DescCtx.list_sum_map_nonneg hΨ0 _
      · norm_num
    have hq0 : 0 < v.q := by omega
    have hs := Comp.allOut_trialLoopC
      (X.allOut_nodeTrialC prim hfac hsN v.ι (X.C.P.bucket v.q) hq0 v.rq v.H) (X.C.P.Ttry v.q 2)
    have Hexp : ∀ a, X.NodeAccInv (X.C.P.sqrtHalf : ℤ) v.ι v.q v.rq a →
        ((X.nodeContC prim fac (X.C.P.sqrtHalf : ℤ) F v.ι (X.C.P.bucket v.q) v.H σ a).outProb
          (· = .fail)).toReal ≤ bnd a.1.1 := by
      intro a ha
      by_cases hN : X.Nice v a.1.1
      · simp only [hbnd, if_pos hN]
        exact X.nodeContC_fail hfacOk v F σ a ha hq0 hyc Ψ hΨ0 (Hrec a.1.1)
      · simp only [hbnd, if_neg hN]
        exact Comp.toReal_outProb_le_one _ _
    have h1 := Comp.fail_bindDC_le_real (c := X.trialOutC prim fac v)
      (f := X.nodeContC prim fac (X.C.P.sqrtHalf : ℤ) F v.ι (X.C.P.bucket v.q) v.H σ)
      (Comp.ok_trialLoopC (X.ok_nodeTrialC prim hfacOk _ _ _ _ _ _ _) _).1
      (fun a => (ok_nodeContC hfacOk _ _ _ _ _ _ a).1) (fun a : NodeAccTuple => a.1.1)
      (X.C.P.latBox v.q v.rq) (X.NodeAccInv (X.C.P.sqrtHalf : ℤ) v.ι v.q v.rq)
      (fun ω o ho a ha => ⟨(hs ω o ho a ha).1, hs ω o ho a ha⟩) bnd hbnd0 Hexp
    have hacc : ∀ w, (X.trialOutC prim fac v).outProb (DOut.IsOk
        (fun a : NodeAccTuple => a.1.1) w) =
        X.accC prim fac v w := fun w => rfl
    simp only [hacc] at h1
    have h3 : ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal * bnd w =
        ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal *
          (if X.Nice v w then 0 else 1) +
        ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal *
          (if X.Nice v w then ((X.kids v w).map Ψ).sum else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hbnd]; split_ifs <;> ring
    have h4 : ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal *
        (if X.Nice v w then ((X.kids v w).map Ψ).sum else 0) =
        ∑ r ∈ Finset.range (D - 1), X.badSumC prim fac (r + 1) v := by
      have e : ∀ r, X.badSumC prim fac (r + 1) v = X.nodeStepC prim fac (X.badSumC prim fac r) v :=
        fun r => rfl
      simp only [e, nodeStepC, if_pos hLG]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      split_ifs
      · simp only [hΨ]; rw [list_sum_finset_sum]
      · simp
    have h5 : X.nodeBadC prim fac v =
        ((if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0) +
          ((X.trialOutC prim fac v).outProb (· = .fail)).toReal) +
        ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal *
          (if X.Nice v w then 0 else 1) := by
      unfold nodeBadC; rw [if_pos hLG]
    rw [h6, e0, h5]
    linarith

open Classical in
/-- **The deterministic prefix of the capped `DescentTree(q₀)`** (Definition 4.5(1), PDF p. 38):
`⌊½√N⌋`, `r^{rat} = g₀g₁⁻¹ mod q₀`, the non-skewness test ("if `(q₀, r^{rat})` is skewed, output
`FAIL`"), `E_{q₀}`, `T_try,0`, the sampler's set-up. -/
theorem descentTreeC_stage [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    {q₀ : ℕ} (hq : q₀.Prime) (hg : ¬ q₀ ∣ X.C.g₁) (hqQ : q₀ ≤ X.C.P.Q0) :
    ((X.descentTreeC prim fac q₀).outProb (· = .fail)).toReal ≤
      (if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1) +
        ((Comp.bindDC (X.rootOutC prim fac q₀)
          (X.rootContC prim fac (X.C.P.sqrtHalf : ℤ))).outProb (· = .fail)).toReal := by
  have h0 : 0 ≤ ((Comp.bindDC (X.rootOutC prim fac q₀)
      (X.rootContC prim fac (X.C.P.sqrtHalf : ℤ))).outProb (· = .fail)).toReal :=
    ENNReal.toReal_nonneg
  unfold descentTreeC
  refine (Comp.toReal_det_le (X.out_sqrtHalfC prim) _ _).trans ?_
  try dsimp only
  have hg' : ¬ (q₀ : ℤ) ∣ (X.C.g₁ : ℤ) := fun h => hg (Int.natCast_dvd_natCast.1 h)
  refine (Comp.toReal_det_le (prim.out_resC hq _ _ hg') _ _).trans ?_
  try dsimp only
  rw [resC_rrat]
  refine (Comp.toReal_det_le (X.out_nonSkewC prim q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) _
    _).trans ?_
  try dsimp only
  by_cases hns : X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  · rw [decide_eq_true hns, if_pos rfl, if_pos hns, zero_add]
    refine (Comp.toReal_det_le (c := X.eqTtryC prim q₀ 2.75)
      (v := (X.C.P.Efun q₀, X.C.P.Ttry q₀ 2.75))
      (fun ω => by
        rw [X.out_eqTtryC prim q₀ 2.75 hP hL (le_trans hqQ X.C.P.Q0_le_N) hq.pos.ne'
          (Params.Efun_pos hq.one_le) (by norm_num), Params.Ttry_root]) _ _).trans ?_
    exact Comp.toReal_det_le (X.out_boxSetupC_lg prim q₀ _) _ _
  · rw [decide_eq_false hns, if_neg Bool.false_ne_true, pf_pure_fail, if_neg hns]
    linarith

open Classical in
/-- **The children of the root pick in the capped tree** (Definition 4.5(1), PDF p. 38; proof,
p. 40): among the relaxed children `rootKids a₀`, gates passing; union bound. -/
theorem rootContC_fail [StatedStepCosts prim.C] (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) {s : ℤ}
    (hsN : s < X.C.N) (q₀ : ℕ) (a : RootAccTuple) (ha : X.RootAccInv s q₀ a)
    (hY : X.C.P.Y 2 < X.C.N) (Ψ : TNode → ℝ) (hΨ0 : ∀ k, 0 ≤ Ψ k)
    (Hrec : ∀ p : ℕ, p.Prime → X.C.P.B < p → p ≤ X.C.P.Y 2 →
      ((X.algNodeC prim fac s X.C.P.J .one p (childRes p a.1.1)
          [(a.1.1, X.fs .one a.1.1, X.fs .two a.1.1)] 1).outProb (· = .fail)).toReal ≤
        Ψ ⟨.one, p, childRes p a.1.1, [(a.1.1, X.fs .one a.1.1, X.fs .two a.1.1)]⟩) :
    ((X.rootContC prim fac s a).outProb (· = .fail)).toReal ≤
      ((X.rootKids a.1.1).map Ψ).sum := by
  obtain ⟨⟨w, nr⟩, ⟨na, na'⟩, fr, fa⟩ := a
  obtain ⟨-, hgcd, -, h1, h2, hC1, hC2, h3⟩ := ha
  simp only at hgcd h1 h2 hC1 hC2 h3 Hrec ⊢
  subst h1 h2 h3
  unfold rootContC
  try dsimp only
  refine (Comp.toReal_det_le (out_factorPosC hfac hC2.1 (lt_of_le_of_lt hC2.2 hsN)) _ _).trans ?_
  try dsimp only
  refine (Comp.fail_bindDC_le_const
    (X.ok_kidsC prim _ _ _ _ fun p r => X.ok_algNodeC prim hfacOk _ _ _ _ _ _ _).1
    (fun _ => Comp.meas_pure _) le_rfl fun _ => by rw [pf_pure_ne (by simp)]).trans ?_
  rw [add_zero]
  refine (X.fail_kidsC_le prim hY .one hgcd hC1.1 (fun p _ h => h)
    (fun p r => X.ok_algNodeC prim hfacOk s _ _ p r _ _)
    (fun p => Ψ ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩) (fun p => hΨ0 _)
    fun p hp => ?_).trans ?_
  · obtain ⟨hI, hpp, -, -, -⟩ := mem_childPrimes.1 hp
    obtain ⟨hBp, hpy⟩ := Finset.mem_Ioc.1 hI
    exact Hrec p hpp hBp hpy
  · set l1 := childPrimes (X.fs .one w) X.C.P.B (X.C.P.Y 2) (X.cds .one)
    set l2 := (childPrimes (X.fs .one w) X.C.P.B (X.C.P.Y 2) 1).filter fun (p : ℕ) =>
        ¬ (p : ℤ) ∣ w.2
    have hn1 : l1.Nodup := childPrimes_nodup _ _ _ _
    have hn2 : l2.Nodup := (childPrimes_nodup _ _ _ _).filter _
    have hsub : l1.toFinset ⊆ l2.toFinset := by
      intro p hp
      rw [List.mem_toFinset] at hp ⊢
      obtain ⟨hI, hpp, hpd, hpc, hodd⟩ := mem_childPrimes.1 hp
      have hb : ¬ (p : ℤ) ∣ w.2 := X.C.not_dvd_snd hpp hgcd (c := X.c₁) hpd hpc
      exact List.mem_filter.2 ⟨mem_childPrimes.2 ⟨hI, hpp, hpd, fun h => hpp.one_lt.ne'
        (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), hodd⟩, decide_eq_true hb⟩
    calc (l1.map fun p => Ψ ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩).sum
        = ∑ p ∈ l1.toFinset, Ψ ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ :=
          (List.sum_toFinset _ hn1).symm
      _ ≤ ∑ p ∈ l2.toFinset, Ψ ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hΨ0 _
      _ = ((X.rootKids w).map Ψ).sum := by
          rw [List.sum_toFinset _ hn2]; unfold rootKids; rw [List.map_map]; rfl

open Classical in
/-- **Failure localization for the capped `DescentTree(q₀)`** (PDF
p. 40): `Pr[DescentTree(q₀) = FAIL] ≤ ∑_{r ≤ r_max} rootSumC r`, `r_max = ⌊(J−1)/2⌋ + 1`. -/
theorem descentTreeC_fail [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {q₀ : ℕ} (hq : q₀.Prime)
    (hg : ¬ q₀ ∣ X.C.g₁) (hqQ : q₀ ≤ X.C.P.Q0) :
    ((X.descentTreeC prim fac q₀).outProb (· = .fail)).toReal ≤
      ∑ r ∈ Finset.range ((X.C.P.J - 1) / 2 + 2), X.rootSumC prim fac q₀ r := by
  have hJ := Params.four_le_J hP hL
  set R := (X.C.P.J - 1) / 2 + 1 with hR
  have hsumnn : ∀ r, 0 ≤ X.rootSumC prim fac q₀ r := X.rootSumC_nonneg prim fac q₀
  have hsum0 : X.rootSumC prim fac q₀ 0 ≤ ∑ r ∈ Finset.range (R + 1), X.rootSumC prim fac q₀ r :=
    Finset.single_le_sum (f := fun r => X.rootSumC prim fac q₀ r) (fun r _ => hsumnn r)
      (Finset.mem_range.2 (by omega))
  have hR1 : (X.C.P.J - 1) / 2 + 2 = R + 1 := by omega
  rw [hR1]
  have hv1 := Comp.toReal_outProb_le_one (X.descentTreeC prim fac q₀) (· = .fail)
  have e0 : X.rootSumC prim fac q₀ 0 = X.rootBadC prim fac q₀ := rfl
  by_cases hLG : ¬ X.LocGoodRoot q₀
  · have : X.rootBadC prim fac q₀ = 1 := by unfold rootBadC; rw [if_neg hLG]
    linarith
  push Not at hLG
  by_cases hns : ¬ X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  · have : 1 ≤ X.rootBadC prim fac q₀ := by
      unfold rootBadC
      rw [if_pos hLG, if_neg hns]
      have a2 : 0 ≤ ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
          (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1) :=
        Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have a1 : 0 ≤ ((X.rootOutC prim fac q₀).outProb (· = .fail)).toReal := ENNReal.toReal_nonneg
      linarith
    linarith
  push Not at hns
  refine (X.descentTreeC_stage hP hL hq hg hqQ).trans ?_
  rw [if_pos hns, zero_add]
  -- budget for the children
  set Ψ : TNode → ℝ := fun k => ∑ r ∈ Finset.range R, X.badSumC prim fac r k with hΨ
  have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => Finset.sum_nonneg fun r _ => X.badSumC_nonneg prim fac r k
  have hQN := X.Q0_lt_N hP hL (le_trans hq.one_lt.le hqQ)
  have hY : X.C.P.Y 2 < X.C.N := lt_of_le_of_lt (Params.Y_le_Q0 hP hL 2) hQN
  have hY2 : X.C.P.Y 2 ≤ X.C.P.ycap 0 := by
    unfold Params.ycap; rw [show min (0 + 2) X.C.P.J = 2 by omega]
  have Hrec : ∀ (w : ℤ × ℤ) (p : ℕ), p.Prime → X.C.P.B < p → p ≤ X.C.P.Y 2 →
      ((X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) X.C.P.J .one p (childRes p w)
          [(w, X.fs .one w, X.fs .two w)] 1).outProb (· = .fail)).toReal ≤
        Ψ ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ := by
    intro w p hpp hBp hpy
    obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL hBp (hpy.trans hY2)
    have hbk' := Params.bucket_eq hP hL hj'J hj'b
    have hdk : depth X.C.P p ≤ R := by unfold depth; rw [hbk']; omega
    have := X.algNodeC_fail (prim := prim) hP hL hfac hfacOk hsN X.C.P.J
      ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ 1
      ⟨j', hj'J, hj'b⟩ (show depth X.C.P p ≤ X.C.P.J by unfold depth; omega)
    refine this.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk)
      fun r _ _ => X.badSumC_nonneg prim fac r _
  set bnd : ℤ × ℤ → ℝ := fun w => if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 1
    with hbnd
  have hbnd0 : ∀ w, 0 ≤ bnd w := fun w => by
    simp only [hbnd]; split_ifs
    · exact DescCtx.list_sum_map_nonneg hΨ0 _
    · norm_num
  have hs := Comp.allOut_trialLoopC (X.allOut_rootTrialC prim hfac hsN hq.pos)
    (X.C.P.Ttry q₀ 2.75)
  have Hexp : ∀ a, X.RootAccInv (X.C.P.sqrtHalf : ℤ) q₀ a →
      ((X.rootContC prim fac (X.C.P.sqrtHalf : ℤ) a).outProb (· = .fail)).toReal ≤
        bnd a.1.1 := by
    intro a ha
    by_cases hN : X.NiceRoot q₀ a.1.1
    · simp only [hbnd, if_pos hN]
      exact X.rootContC_fail hfac hfacOk hsN q₀ a ha hY Ψ hΨ0 (Hrec a.1.1)
    · simp only [hbnd, if_neg hN]
      exact Comp.toReal_outProb_le_one _ _
  have h1 := Comp.fail_bindDC_le_real (c := X.rootOutC prim fac q₀)
    (f := X.rootContC prim fac (X.C.P.sqrtHalf : ℤ))
    (Comp.ok_trialLoopC (X.ok_rootTrialC prim hfacOk _ _ _ _) _).1
    (fun a => (ok_rootContC hfacOk _ a).1) (fun a : RootAccTuple => a.1.1)
    (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) (X.RootAccInv (X.C.P.sqrtHalf : ℤ) q₀)
    (fun ω o ho a ha => ⟨(hs ω o ho a ha).1, hs ω o ho a ha⟩) bnd hbnd0 Hexp
  have hacc : ∀ w, (X.rootOutC prim fac q₀).outProb (DOut.IsOk (fun a : RootAccTuple => a.1.1) w) =
      X.accRootC prim fac q₀ w := fun w =>
    Comp.outProb_congr_allOut hs fun o ho => by
      rcases o with _ | g | a
      · simp [DOut.IsOk]
      · simp [DOut.IsOk]
      · simp only [DOut.IsOk]
        have := (ho a rfl).2.2.1
        constructor
        · rintro rfl; rw [this]
        · intro h; exact congrArg Prod.fst h
  simp only [hacc] at h1
  have h3 : ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
      (X.accRootC prim fac q₀ w).toReal * bnd w =
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1) +
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        (X.accRootC prim fac q₀ w).toReal *
          (if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hbnd]; split_ifs <;> ring
  have h4 : ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
      (X.accRootC prim fac q₀ w).toReal *
        (if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 0) =
      ∑ r ∈ Finset.range R, X.rootSumC prim fac q₀ (r + 1) := by
    have e : ∀ r, X.rootSumC prim fac q₀ (r + 1) =
        X.rootStepC prim fac q₀ (X.badSumC prim fac r) := fun r => rfl
    simp only [e, rootStepC, if_pos hLG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    split_ifs
    · simp only [hΨ]; rw [list_sum_finset_sum]
    · simp
  have h5 : X.rootBadC prim fac q₀ =
      ((X.rootOutC prim fac q₀).outProb (· = .fail)).toReal +
        ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
          (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1) := by
    unfold rootBadC; rw [if_pos hLG, if_pos hns, zero_add]
  have h6 : ∑ r ∈ Finset.range (R + 1), X.rootSumC prim fac q₀ r =
      X.rootSumC prim fac q₀ 0 + ∑ r ∈ Finset.range R, X.rootSumC prim fac q₀ (r + 1) := by
    rw [Finset.sum_range_succ']; ring
  rw [h6, e0, h5]
  linarith

end DescCtx

open Classical in
/-- **Tree step (failure localization) for the capped `DescentTree`** (PDF p. 40):
`DescentTree(q₀) = FAIL` implies that some node `r ≤ r_max =
⌊(J−1)/2⌋ + 1` of a chain of nice picks goes bad: `1 − Pr[DescentTree(q₀) ≠ FAIL] ≤
∑_{r ≤ r_max} rootSumC r`. -/
theorem descentTreeC_fail_le_sum_rootSumC : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt,
      ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ → Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
        1 - (((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail).toReal ≤
          ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2), (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ r := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP _ _ q₀ hq₀ c₁ _ c₂ _ _ _ prim _ fac hfac hfacOk
  subst hCP
  set X := DescCtx.mk C c₁ c₂ with hX
  have hy4 : (10 : ℝ) ^ 4 ≤ log (C.P.N : ℝ) := hL.logN
  have hN : 1 < C.P.N := by
    by_contra h
    have h1 : (C.P.N : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
    have : log (C.P.N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  have hsN : (C.P.sqrtHalf : ℤ) < C.N := by
    have : C.P.sqrtHalf < C.P.N :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sqrt_lt_self hN)
    exact_mod_cast this
  have hr : q₀ ∈ C.P.rootPrimes C.g₀ C.g₁ := (Finset.mem_filter.1 hq₀).1
  unfold Params.rootPrimes at hr
  obtain ⟨hqI, hqp, hqd⟩ := Finset.mem_filter.1 hr
  have hg : ¬ q₀ ∣ C.g₁ := fun h => hqd (Dvd.dvd.mul_left h _)
  rw [Comp.toReal_notFail (X.ok_descentTreeC prim hfacOk q₀)]
  have := X.descentTreeC_fail (prim := prim) hP hL hfac hfacOk hsN hqp hg (Finset.mem_Ioc.1 hqI).2
  linarith

end IntegerFactorization
