import IntegerFactorization.Sec6.DescentLawLoop

/-!
# The capped descent is close to the exact descent (program-semantics work, Sec. 6)

The recursion `err (f + 1) = Tm · 2δ + Km · err f` for `algNodeCap`/`algNode`: one node loses
`≤ Tm` trials, each trial two capped draws (the box draw and the coin) of timeout `≤ δ`, and
`≤ Km` children are visited, each losing `err f`.
-/

namespace IntegerFactorization

open Real Polynomial Prob

/-- The distance recursion of the capped node law: `err 0 = 0`,
`err (f + 1) = Tm · (2δ) + Km · err f`. -/
def capErr (Tm Km δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | f + 1 => Tm * (2 * δ) + Km * capErr Tm Km δ f

theorem capErr_nonneg {Tm Km δ : ℝ} (hT : 0 ≤ Tm) (hK : 0 ≤ Km) (hδ : 0 ≤ δ) :
    ∀ f, 0 ≤ capErr Tm Km δ f
  | 0 => le_rfl
  | f + 1 => add_nonneg (mul_nonneg hT (mul_nonneg zero_le_two hδ))
      (mul_nonneg hK (capErr_nonneg hT hK hδ f))

theorem valid_bindCap_box {β : Type} {cp : Caps} (h1 : ∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1)
    {q rq : ℕ} {s : Finset (ℤ × ℤ)} (hs : s.Nonempty) (x : β) {F : ℤ × ℤ → Dist β}
    (hF : ∀ w, (F w).Valid) :
    (Dist.bindCap (cp.box q rq) (Dist.uniform s) (Dist.pure x) F).Valid :=
  valid_bindCap (Dist.valid_uniform hs) (h1 _ _).1 (h1 _ _).2 (Dist.valid_pure _) hF

theorem valid_bindCap_bern {β : Type} {cp : Caps} (h2 : ∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1)
    {den : ℕ} (p : ℝ) (x : β) {F : Bool → Dist β} (hF : ∀ b, (F b).Valid) :
    (Dist.bindCap (cp.bern den) (coin p) (Dist.pure x) F).Valid :=
  valid_bindCap (valid_coin _) (h2 _).1 (h2 _).2 (Dist.valid_pure _) hF

set_option hygiene false in
/-- One validity step for the capped laws (`h1`, `h2` are the `[0,1]` hypotheses of `Caps`). -/
macro "valid_cap_step" : tactic => `(tactic| first
  | (with_reducible apply valid_bindCap_box h1 (not_not.1 ‹_›); intro _)
  | (with_reducible apply valid_bindCap_bern h2; intro _)
  | valid_step)

namespace DescCtx

variable (X : DescCtx)

theorem valid_nodeTrialCap (cp : Caps) (h1 : ∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1)
    (h2 : ∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1) (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrialCap cp ι j q rq H).Valid := by
  classical
  unfold nodeTrialCap
  repeat valid_cap_step

theorem valid_rootTrialCap (cp : Caps) (h1 : ∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1)
    (h2 : ∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1) (q₀ : ℕ) :
    (X.rootTrialCap cp q₀).Valid := by
  classical
  unfold rootTrialCap
  repeat valid_cap_step

theorem valid_algAcceptG {rec : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))}
    (hv : ∀ ι q rq H σ, (rec ι q rq H σ).Valid) (ι : Side) (q j : ℕ) (H : List HEntry) (σ : ℤ)
    (w : ℤ × ℤ) : (X.algAcceptG rec ι q j H σ w).Valid := by
  classical
  unfold algAcceptG
  split_ifs
  · exact DOut.valid_bindD (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
      fun _ => Dist.valid_pure _
  · exact Dist.valid_pure _

theorem valid_rootAcceptG {rec : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))}
    (hv : ∀ ι q rq H σ, (rec ι q rq H σ).Valid) (x : (ℤ × ℤ) × ℤ) :
    (X.rootAcceptG rec x).Valid :=
  DOut.valid_bindD (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
    fun _ => Dist.valid_pure _

theorem valid_algNodeCap (cp : Caps) (h1 : ∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1)
    (h2 : ∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1) (fuel : ℕ) :
    ∀ ι q rq H σ, (X.algNodeCap cp fuel ι q rq H σ).Valid := by
  induction fuel with
  | zero => intro _ _ _ _ _; exact Dist.valid_pure _
  | succ fuel ih =>
    intro ι q rq H σ
    classical
    unfold algNodeCap
    repeat valid_step
    all_goals first
      | exact valid_trialLoop _ (X.valid_nodeTrialCap cp h1 h2 _ _ _ _ _)
      | exact X.valid_algAcceptG ih _ _ _ _ _ _

theorem valid_descentTreeCap (cp : Caps) (h1 : ∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1)
    (h2 : ∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1) (q₀ : ℕ) :
    (X.descentTreeCap cp q₀).Valid := by
  classical
  unfold descentTreeCap
  repeat valid_step
  all_goals first
    | exact valid_trialLoop _ (X.valid_rootTrialCap cp h1 h2 _)
    | exact X.valid_rootAcceptG (X.valid_algNodeCap cp h1 h2 _) _

/-! ### One trial -/

theorem den_ok (a : ℚ) : 1 ≤ a.den := Rat.den_pos a

theorem den_mul_ok (a b : ℚ) : 1 ≤ a.den * b.den := Nat.mul_pos (Rat.den_pos a) (Rat.den_pos b)

theorem close_nodeTrialCap (cp : Caps) {δ : ℝ} (hcp : cp.Good X.C.P δ) {ι : Side}
    {j q rq : ℕ} {H : List HEntry} (hq : QOK X.C.P q rq) (hns : X.C.P.NonSkewed q rq) :
    Close (X.nodeTrialCap cp ι j q rq H) (X.nodeTrial ι j q rq H) (2 * δ) := by
  classical
  have h1 := hcp.1
  have h2 := hcp.2.1
  have hδ : 0 ≤ δ := (h2 1).1.trans (hcp.2.2.2 1 le_rfl)
  have hbox := hcp.2.2.1 q rq hq hns
  unfold nodeTrialCap nodeTrial
  dsimp only
  by_cases hb : (X.C.P.latBox q rq).Nonempty
  · simp only [hb, not_true_eq_false, ite_false]
    refine close_mono (close_bindCap (δ' := δ) (Dist.valid_uniform hb) (h1 _ _).1 (h1 _ _).2 hδ
      (Dist.valid_pure _) ?_ ?_ ?_) (by linarith [hbox])
    · intro w; repeat valid_cap_step
    · intro w; repeat valid_step
    · intro w
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      exact close_mono (close_bindCap_map (valid_coin _) (h2 _).1 (h2 _).2
        (Dist.valid_pure _) _) (hcp.2.2.2 _ (by first | exact den_mul_ok _ _ | exact den_ok _))
  · simp only [hb, not_false_eq_true, ite_true]
    exact close_mono (close_refl _) (by linarith [(h2 1).1.trans (hcp.2.2.2 1 le_rfl)])

theorem close_rootTrialCap (cp : Caps) {δ : ℝ} (hcp : cp.Good X.C.P δ) {q₀ : ℕ}
    (hq : QOK X.C.P q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))
    (hns : X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) :
    Close (X.rootTrialCap cp q₀) (X.rootTrial q₀) (2 * δ) := by
  classical
  have h1 := hcp.1
  have h2 := hcp.2.1
  have hδ : 0 ≤ δ := (h2 1).1.trans (hcp.2.2.2 1 le_rfl)
  have hbox := hcp.2.2.1 _ _ hq hns
  unfold rootTrialCap rootTrial
  dsimp only
  by_cases hb : (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty
  · simp only [hb, not_true_eq_false, ite_false]
    refine close_mono (close_bindCap (δ' := δ) (Dist.valid_uniform hb) (h1 _ _).1 (h1 _ _).2 hδ
      (Dist.valid_pure _) ?_ ?_ ?_) (by linarith [hbox])
    · intro w; repeat valid_cap_step
    · intro w; repeat valid_step
    · intro w
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      refine close_ite_gen (fun _ => close_mono (close_refl _) hδ) (fun _ => ?_)
      exact close_mono (close_bindCap_map (valid_coin _) (h2 _).1 (h2 _).2
        (Dist.valid_pure _) _) (hcp.2.2.2 _ (by first | exact den_mul_ok _ _ | exact den_ok _))
  · simp only [hb, not_false_eq_true, ite_true]
    exact close_mono (close_refl _) (by linarith [(h2 1).1.trans (hcp.2.2.2 1 le_rfl)])

/-! ### The recursion -/

/-- The numeric data of the closeness recursion: the caps are good, the ladder stays below `Q₀`,
a node runs `≤ Tm` trials, and an accepted node has `≤ Km` children.

Generalised (2026-11-27, `tn` only asserted for `κ ∈ {2, 2.75}` and `B < q ≤ Q₀`) — the original
`∀ q κ` is false for `Caps.prog` (its `Tn` is the leaf `ttry`, specified only on that range); can
be undone. -/
structure CapData (cp : Caps) (δ Tm Km : ℝ) : Prop where
  good : cp.Good X.C.P δ
  ycap : ∀ j, X.C.P.ycap j ≤ X.C.P.Q0
  Y2 : X.C.P.Y 2 ≤ X.C.P.Q0
  tn : ∀ q κ, (κ = 2 ∨ κ = 2.75) → X.C.P.B < q → q ≤ X.C.P.Q0 → cp.Tn q κ = X.C.P.Ttry q κ
  ttry : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 →
    ((X.C.P.Ttry q 2 : ℕ) : ℝ) ≤ Tm ∧ ((X.C.P.Ttry q 2.75 : ℕ) : ℝ) ≤ Tm
  kids : ∀ (ι : Side) (q rq : ℕ) (H : List HEntry), QOK X.C.P q rq →
    (trialLoop (X.C.P.Ttry q 2) (X.nodeTrial ι (X.C.P.bucket q) q rq H)).All fun o =>
      ∀ w, o = DOut.ok w → ((X.kidsOf ι q (X.C.P.bucket q) w).length : ℝ) ≤ Km
  rootKids : ∀ q₀ : ℕ, QOK X.C.P q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) →
    (trialLoop (X.C.P.Ttry q₀ 2.75) (X.rootTrial q₀)).All fun o =>
      ∀ x, o = DOut.ok x →
        ((childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one)).length : ℝ) ≤ Km

theorem childPrimes_mem {n : ℤ} {lo hi : ℕ} {c : ℤ} {p : ℕ} (h : p ∈ childPrimes n lo hi c) :
    p.Prime ∧ lo < p ∧ p ≤ hi := by
  classical
  unfold childPrimes at h
  rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Ioc] at h
  exact ⟨h.2.1, h.1.1, h.1.2⟩

theorem childRes_lt {p : ℕ} (hp : p.Prime) (w : ℤ × ℤ) : childRes p w < p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ZMod.val_lt _

theorem qok_child {P : Params} {n : ℤ} {c : ℤ} {hi p : ℕ} (hy : hi ≤ P.Q0)
    (h : p ∈ childPrimes n P.B hi c) (w : ℤ × ℤ) : QOK P p (childRes p w) := by
  obtain ⟨hp, hlo, hhi⟩ := childPrimes_mem h
  exact ⟨hp, hlo, hhi.trans hy, childRes_lt hp w⟩

theorem qok_kid {P : Params} (hy : ∀ j, P.ycap j ≤ P.Q0) {X : DescCtx} (hX : X.C.P = P)
    {ι : Side} {q j : ℕ} {w : ℤ × ℤ} {k : Side × ℕ} (hk : k ∈ X.kidsOf ι q j w) (w' : ℤ × ℤ) :
    QOK P k.2 (childRes k.2 w') := by
  subst hX
  unfold DescCtx.kidsOf at hk
  rw [List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    exact qok_child (hy j) hp w'
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    exact qok_child (hy j) hp w'

open Classical in
theorem algNode_succ_cap (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ) :
    X.algNode (fuel + 1) ι q rq H σ =
      if 1 < Nat.gcd q X.C.P.N ∧ Nat.gcd q X.C.P.N < X.C.P.N then
        Dist.pure (.split (Nat.gcd q X.C.P.N)) else
      if Nat.gcd q X.C.P.N = X.C.P.N then Dist.pure .fail else
      if ¬ X.nodeChecks ι q rq H then Dist.pure .fail else
      DOut.bindD (trialLoop (X.C.P.Ttry q 2) (X.nodeTrial ι (X.C.P.bucket q) q rq H))
        (X.algAcceptG (X.algNode fuel) ι q (X.C.P.bucket q) H σ) := rfl

open Classical in
theorem algNodeCap_succ_cap (cp : Caps) (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ) :
    X.algNodeCap cp (fuel + 1) ι q rq H σ =
      if 1 < Nat.gcd q X.C.P.N ∧ Nat.gcd q X.C.P.N < X.C.P.N then
        Dist.pure (.split (Nat.gcd q X.C.P.N)) else
      if Nat.gcd q X.C.P.N = X.C.P.N then Dist.pure .fail else
      if ¬ X.nodeChecks ι q rq H then Dist.pure .fail else
      DOut.bindD (trialLoop (cp.Tn q 2) (X.nodeTrialCap cp ι (X.C.P.bucket q) q rq H))
        (X.algAcceptG (X.algNodeCap cp fuel) ι q (X.C.P.bucket q) H σ) := rfl

theorem close_algAcceptG {rec rec' : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))}
    (hy : ∀ j, X.C.P.ycap j ≤ X.C.P.Q0) {Km e : ℝ} (hK : 0 ≤ Km) (he : 0 ≤ e)
    (hv : ∀ ι q rq H σ, (rec ι q rq H σ).Valid) (hv' : ∀ ι q rq H σ, (rec' ι q rq H σ).Valid)
    (hrec : ∀ ι q rq H σ, QOK X.C.P q rq → Close (rec ι q rq H σ) (rec' ι q rq H σ) e)
    (ι : Side) (q j : ℕ) (H : List HEntry) (σ : ℤ) (w : ℤ × ℤ)
    (hk : ((X.kidsOf ι q j w).length : ℝ) ≤ Km) :
    Close (X.algAcceptG rec ι q j H σ w) (X.algAcceptG rec' ι q j H σ w) (Km * e) := by
  classical
  unfold algAcceptG
  split_ifs
  · refine close_mono (close_bindD
      (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
      (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv' _ _ _ _ _))
      (fun _ => Dist.valid_pure _) (fun _ => Dist.valid_pure _) le_rfl
      (close_seqList (X.kidsOf ι q j w) he (fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
        (fun _ => X.valid_childGate _ _ (hv' _ _ _ _ _))
        (fun k hk' => X.close_childGate k.2 w he
          (hrec k.1 k.2 _ _ _ (qok_kid (P := X.C.P) hy rfl hk' w))))
      (fun _ _ => close_refl _)) ?_
    have := mul_le_mul_of_nonneg_right hk he
    linarith
  · exact close_mono (close_refl _) (mul_nonneg hK he)

theorem close_rootAcceptG {rec rec' : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))}
    (hy : X.C.P.Y 2 ≤ X.C.P.Q0) {Km e : ℝ} (he : 0 ≤ e)
    (hv : ∀ ι q rq H σ, (rec ι q rq H σ).Valid) (hv' : ∀ ι q rq H σ, (rec' ι q rq H σ).Valid)
    (hrec : ∀ ι q rq H σ, QOK X.C.P q rq → Close (rec ι q rq H σ) (rec' ι q rq H σ) e)
    (x : (ℤ × ℤ) × ℤ)
    (hk : ((childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one)).length : ℝ) ≤ Km) :
    Close (X.rootAcceptG rec x) (X.rootAcceptG rec' x) (Km * e) := by
  unfold rootAcceptG
  refine close_mono (close_bindD
    (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
    (DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (hv' _ _ _ _ _))
    (fun _ => Dist.valid_pure _) (fun _ => Dist.valid_pure _) le_rfl
    (close_seqList _ he (fun _ => X.valid_childGate _ _ (hv _ _ _ _ _))
      (fun _ => X.valid_childGate _ _ (hv' _ _ _ _ _))
      (fun p hp => X.close_childGate p x.1 he (hrec _ p _ _ _ (qok_child hy hp x.1))))
    (fun _ _ => close_refl _)) ?_
  have := mul_le_mul_of_nonneg_right hk he
  linarith

theorem close_algNodeCap (cp : Caps) {δ Tm Km : ℝ} (hD : CapData X cp δ Tm Km) (hT : 0 ≤ Tm)
    (hK : 0 ≤ Km) :
    ∀ (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), QOK X.C.P q rq →
      Close (X.algNodeCap cp fuel ι q rq H σ) (X.algNode fuel ι q rq H σ)
        (capErr Tm Km δ fuel) := by
  classical
  have h1 := hD.good.1
  have h2 := hD.good.2.1
  have hδ : 0 ≤ δ := (h2 1).1.trans (hD.good.2.2.2 1 le_rfl)
  intro fuel
  induction fuel with
  | zero =>
    intro ι q rq H σ _
    simp only [algNodeCap, algNode, capErr]
    exact close_refl _
  | succ fuel ih =>
    intro ι q rq H σ hq
    have hE := capErr_nonneg hT hK hδ fuel
    have hEs := capErr_nonneg hT hK hδ (fuel + 1)
    rw [algNode_succ_cap, algNodeCap_succ_cap, hD.tn q 2 (Or.inl rfl) hq.2.1 hq.2.2.1]
    by_cases hg1 : 1 < q.gcd X.C.P.N ∧ q.gcd X.C.P.N < X.C.P.N
    · rw [ite_eq_left hg1, ite_eq_left hg1]
      exact close_mono (close_refl _) hEs
    rw [ite_eq_right hg1, ite_eq_right hg1]
    by_cases hg2 : q.gcd X.C.P.N = X.C.P.N
    · rw [ite_eq_left hg2, ite_eq_left hg2]
      exact close_mono (close_refl _) hEs
    rw [ite_eq_right hg2, ite_eq_right hg2]
    by_cases hnc : X.nodeChecks ι q rq H
    swap
    · rw [ite_eq_left hnc, ite_eq_left hnc]
      exact close_mono (close_refl _) hEs
    rw [ite_eq_right (not_not.2 hnc), ite_eq_right (not_not.2 hnc)]
    have htr := close_trialLoop (X.valid_nodeTrialCap cp h1 h2 ι (X.C.P.bucket q) q rq H)
      (X.valid_nodeTrial ι (X.C.P.bucket q) q rq H)
      (X.close_nodeTrialCap cp hD.good hq hnc.1) (X.C.P.Ttry q 2)
    have hTt : ((X.C.P.Ttry q 2 : ℕ) : ℝ) * (2 * δ) ≤ Tm * (2 * δ) :=
      mul_le_mul_of_nonneg_right (hD.ttry q hq.2.1 hq.2.2.1).1 (by linarith)
    refine close_mono (close_bindD
      (valid_trialLoop _ (X.valid_nodeTrialCap cp h1 h2 _ _ _ _ _))
      (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _))
      (fun w => X.valid_algAcceptG (X.valid_algNodeCap cp h1 h2 fuel) _ _ _ _ _ w)
      (fun w => X.valid_algAcceptG (X.valid_algNode fuel) _ _ _ _ _ w)
      (mul_nonneg hK hE) htr (fun w hw => ?_)) ?_
    · exact X.close_algAcceptG hD.ycap hK hE (X.valid_algNodeCap cp h1 h2 fuel)
        (X.valid_algNode fuel) (fun ι' q' rq' H' σ' hq' => ih ι' q' rq' H' σ' hq') ι q _ H σ w
        (((Dist.all_iff_supp.1 (hD.kids ι q rq H hq)) _ hw) w rfl)
    · simp only [capErr]
      linarith

theorem close_descentTreeCap (cp : Caps) {δ Tm Km : ℝ} (hD : CapData X cp δ Tm Km)
    (hT : 0 ≤ Tm) (hK : 0 ≤ Km) {q₀ : ℕ} (hq : QOK X.C.P q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) :
    Close (X.descentTreeCap cp q₀) (X.descentTree q₀)
      (Tm * (2 * δ) + Km * capErr Tm Km δ X.C.P.J) := by
  classical
  have h1 := hD.good.1
  have h2 := hD.good.2.1
  have hδ : 0 ≤ δ := (h2 1).1.trans (hD.good.2.2.2 1 le_rfl)
  have hE := capErr_nonneg hT hK hδ X.C.P.J
  have hF : 0 ≤ Tm * (2 * δ) + Km * capErr Tm Km δ X.C.P.J :=
    add_nonneg (mul_nonneg hT (by linarith)) (mul_nonneg hK hE)
  unfold descentTreeCap descentTree
  dsimp only
  rw [hD.tn q₀ 2.75 (Or.inr rfl) hq.2.1 hq.2.2.1]
  by_cases hns : X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  swap
  · rw [ite_eq_left hns, ite_eq_left hns]
    exact close_mono (close_refl _) hF
  · rw [ite_eq_right (not_not.2 hns), ite_eq_right (not_not.2 hns)]
    have htr := close_trialLoop (X.valid_rootTrialCap cp h1 h2 q₀) (X.valid_rootTrial q₀)
      (X.close_rootTrialCap cp hD.good hq hns) (X.C.P.Ttry q₀ 2.75)
    have hTt : ((X.C.P.Ttry q₀ 2.75 : ℕ) : ℝ) * (2 * δ) ≤ Tm * (2 * δ) :=
      mul_le_mul_of_nonneg_right (hD.ttry q₀ hq.2.1 hq.2.2.1).2 (by linarith)
    refine close_mono (close_bindD
      (valid_trialLoop _ (X.valid_rootTrialCap cp h1 h2 _))
      (valid_trialLoop _ (X.valid_rootTrial _))
      (fun x => X.valid_rootAcceptG (X.valid_algNodeCap cp h1 h2 _) x)
      (fun x => X.valid_rootAcceptG (X.valid_algNode _) x)
      (mul_nonneg hK hE) htr (fun x hx => ?_)) ?_
    · exact X.close_rootAcceptG hD.Y2 hE (X.valid_algNodeCap cp h1 h2 _) (X.valid_algNode _)
        (fun ι' q' rq' H' σ' hq' =>
          X.close_algNodeCap cp hD hT hK _ ι' q' rq' H' σ' hq') x
        (((Dist.all_iff_supp.1 (hD.rootKids q₀ hq)) _ hx) x rfl)
    · linarith

end DescCtx

end IntegerFactorization
