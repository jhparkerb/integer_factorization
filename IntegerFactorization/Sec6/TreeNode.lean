import IntegerFactorization.Sec6.TreeCancel

/-!
# Lemma 4.6(2), the bad node (PDF p. 40) — `tree_node_bad`

`lemma_4_6_2_tree_node_bad` (moved here from `Sec6/Lemma46Tree.lean`, statement unchanged) is proved
from Lemma 4.4(1) (`μ_node ≥ L_N(1/3, 2.04)`, local goodness, `E_sk` mass), `cancel_clean`
(Lemma 3.6(4): `|A_alg \ A_clean| ≤ 5L_N(1/3,1.50)`), `cancel_acc`, `pass_of_aclean`, the proved
helpers
* `NodeHyp.entry_ok`: a node satisfying the hypotheses of Lemma 4.4(1) passes the entry checks of
  `AlgNode` (`gcd(q, N) ≠ N`, `(q, r_q)` non-skewed, `q ∤ y*_{t,ι′}`, `q ∤ R_anc`);
* `acc_eq_zero_of_not_Aalg`: accepted pairs lie in `A_alg`;
* `acc_le_inv`: on a locally good node, `Pr[accept a] ≤ 1/Z̃_clean ≤ 2/μ_node` for every `a`;
* `nodeBad_pt` (pointwise bound), `E2_orient` (the history slices in the order `(S, O)`);
* `node_bad_numeric`;
and one sorried step `node_bad_timeout` (`Pr[timeout] ≤ e^{−4(ln N)²}`; needs Lemma 3.6(2)).
-/

namespace IntegerFactorization

open Real

namespace DescCtx
variable (X : DescCtx)

/-- Every pair accepted by a trial of `AlgNode` lies in `A_alg`. -/
theorem nodeTrial_accA (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All fun o => ∀ w, o = .accept w →
      w ∈ X.C.P.Aalg X.C.g₀ X.C.g₁ (ancData q rq H) := by
  classical
  unfold nodeTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure (by intro a ha; cases ha)) fun _ => ?_
  refine Dist.all_bind_supp fun w _ => ?_
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | exact Dist.all_pure (by intro a ha; cases ha)
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · intro a ha; cases ha
  · intro a ha; cases ha
    exact h4.2

/-- `Pr[AlgNode(v) accepts a] = 0` for `a ∉ A_alg`. -/
theorem acc_eq_zero_of_not_Aalg (v : TNode) {w : ℤ × ℤ}
    (hw : w ∉ X.C.P.Aalg X.C.g₀ X.C.g₁ (ancData v.q v.rq v.H)) : X.acc v w = 0 := by
  unfold acc trialOut
  exact prob_zero_of_all (all_trialLoop_ok _ (X.nodeTrial_accA _ _ _ _ _))
    fun o ho hw' => hw (ho w hw')

/-- On a locally good node, `Pr[AlgNode accepts a] ≤ 1/Z̃_clean ≤ 2/μ_node` for every `a ∈ Λ ∩ B_q`
(the acceptance probability of `a` in one trial is `≤ 1/|Λ ∩ B_q|`). -/
theorem acc_le_inv (v : TNode) (w : ℤ × ℤ) (hwb : w ∈ X.C.P.latBox v.q v.rq)
    (hsub : X.aclean v ⊆ X.C.P.latBox v.q v.rq) (hμ : 0 < X.C.μnode (X.nd v)) (hLG : X.LocGood v)
    (hpass : ∀ a ∈ X.aclean v, X.C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) ≤
      (X.nodeF v.ι (X.C.P.bucket v.q) v.q v.rq v.H a).prob (fun o => o = .accept a)) :
    X.acc v w ≤ 2 / X.C.μnode (X.nd v) := by
  classical
  have hTv := X.valid_nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H
  have hB : (0 : ℝ) < (X.C.P.latBox v.q v.rq).card := by
    exact_mod_cast Finset.card_pos.2 ⟨w, hwb⟩
  have hsum : (∑ a ∈ X.aclean v, X.C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)) /
      (X.C.P.latBox v.q v.rq).card ≤
      ∑ a ∈ X.aclean v, (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H).prob
        (fun o => o = .accept a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [X.nodeTrial_prob_accept _ _ _ _ _ (hsub ha)]
    exact div_le_div_of_nonneg_right (hpass a ha) hB.le
  have hpw : (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H).prob (fun o => o = .accept w) ≤
      1 / (X.C.P.latBox v.q v.rq).card := by
    rw [X.nodeTrial_prob_accept _ _ _ _ _ hwb]
    exact div_le_div_of_nonneg_right (Dist.prob_le_one (X.valid_nodeF _ _ _ _ _ _) _) hB.le
  have h :=
      acc_arith (acc :=
      X.acc v w) hB hμ hLG zero_le_one hpw hsum (prob_skip_add_accept_le _ hTv _) fun hs1 => by
    unfold acc trialOut
    exact trialLoop_prob_ok_le (X.C.P.Ttry v.q 2) _ hTv w hs1
  simpa using h

/-- A node satisfying the hypotheses of Lemma 4.4(1) passes the entry checks of `AlgNode`:
`gcd(q, N) ≠ N` (`q ≤ Q₀ < N`), `(q, r_q)` non-skewed, `q ∤ y*_{t,ι′}`, `q ∤ R_anc`. -/
theorem NodeHyp.entry_ok (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (v : TNode)
    {pp jj : Fin v.H.length → ℕ} (hNH : X.C.NodeHyp (v.toND X.C.P pp jj)) :
    ¬ (Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H) := by
  classical
  obtain ⟨-, hqp, hqb, -, -, hns, -, hall, -, -, hR⟩ := hNH
  obtain ⟨-, hqQ⟩ := Params.bucket_range hP hL hqb
  change v.q ≤ X.C.P.Q0 at hqQ
  have hqp' : v.q.Prime := hqp
  have hQ4 := Params.Q0_four_le hP hL
  rintro (hg | hc)
  · have hdvd : X.C.N ∣ v.q := hg ▸ Nat.gcd_dvd_left v.q X.C.N
    have hq2 := hqp'.two_le
    have hle : X.C.P.N ≤ v.q := Nat.le_of_dvd (by omega) hdvd
    have : X.C.P.Q0 ≤ X.C.P.Q0 ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  · apply hc
    refine ⟨hns, ?_, ?_⟩
    · intro e he hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      obtain ⟨-, -, -, -, -, -, -, h3, -, h5⟩ := hall ⟨i, hi⟩
      change 1 ≤ (DescCtx.hy v.ι.other v.H[i]).toNat at h3
      change ¬ v.q ∣ (DescCtx.hy v.ι.other v.H[i]).toNat at h5
      apply h5
      have h0 : 0 ≤ DescCtx.hy v.ι.other v.H[i] := by omega
      rw [← Int.toNat_of_nonneg h0] at hd
      exact Int.natCast_dvd_natCast.1 hd
    · intro t₁ t₂ hlt hd
      have hR' : ¬ v.q ∣ ∏ s₁ : Fin v.H.length, ∏ s₂ : Fin v.H.length,
          if s₁ < s₂ then (((v.H[s₁]).1.2 * (v.H[s₂]).1.1 -
            (v.H[s₁]).1.1 * (v.H[s₂]).1.2).natAbs) else 1 := hR
      apply hR'
      have h1 : v.q ∣ ((v.H[t₁]).1.2 * (v.H[t₂]).1.1 - (v.H[t₁]).1.1 * (v.H[t₂]).1.2).natAbs :=
        Int.ofNat_dvd_left.1 hd
      have h2 : (if t₁ < t₂ then (((v.H[t₁]).1.2 * (v.H[t₂]).1.1 -
            (v.H[t₁]).1.1 * (v.H[t₂]).1.2).natAbs) else 1) ∣
          ∏ s₂ : Fin v.H.length, (if t₁ < s₂ then (((v.H[t₁]).1.2 * (v.H[s₂]).1.1 -
            (v.H[t₁]).1.1 * (v.H[s₂]).1.2).natAbs) else 1) :=
        Finset.dvd_prod_of_mem (fun s₂ : Fin v.H.length => if t₁ < s₂ then (((v.H[t₁]).1.2 *
          (v.H[s₂]).1.1 - (v.H[t₁]).1.1 * (v.H[s₂]).1.2).natAbs) else 1) (Finset.mem_univ t₂)
      have h3 := Finset.dvd_prod_of_mem (fun s₁ : Fin v.H.length => ∏ s₂ : Fin v.H.length,
          if s₁ < s₂ then (((v.H[s₁]).1.2 * (v.H[s₂]).1.1 -
            (v.H[s₁]).1.1 * (v.H[s₂]).1.2).natAbs) else 1) (Finset.mem_univ t₁)
      rw [if_pos hlt] at h2
      exact h1.trans (h2.trans h3)

open Classical in
/-- Pointwise bound for the bad node: `1_{B̃²_core} nodeBad ≤ 1_{Z̃_clean < μ/2} + T +
(2/μ)|A_alg \ A_clean| + (2/μ) ∑_{a ∈ A_clean} 1_{E_sk(a)} X_a`. -/
theorem nodeBad_pt (v : TNode) {T : ℝ} (hT0 : 0 ≤ T) (hμ : 0 < X.C.μnode (X.nd v))
    (hentry : ¬ (Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H))
    (hT : X.LocGood v → (X.trialOut v).prob (fun o => o = .fail) ≤ T)
    (hzero : ∀ w ∉ X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc, X.acc v w = 0)
    (hgen : X.LocGood v → ∀ w ∈ X.C.P.latBox v.q v.rq, X.acc v w ≤ 2 / X.C.μnode (X.nd v))
    (hacc : X.LocGood v → ∀ w ∈ X.aclean v,
      X.acc v w ≤ 2 * X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) / X.C.μnode (X.nd v)) :
    X.C.core X.c₁ X.c₂ * X.nodeBad v ≤
      ((if X.C.Zclean (X.nd v) (X.aclean v) (X.vec v.ι) (X.vec v.ι.other) <
          X.C.μnode (X.nd v) / 2 then 1 else 0) + T) +
        (2 / X.C.μnode (X.nd v) *
            ((X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc \ X.aclean v).card : ℝ) +
          2 / X.C.μnode (X.nd v) * ∑ w ∈ X.aclean v,
            if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
            then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := by
  set μ := X.C.μnode (X.nd v) with hμd
  set A := X.aclean v with hA
  set Al := X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc with hAl
  have hX0 : ∀ w, 0 ≤ X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) := fun w =>
    X.C.Xa_nonneg _ _ _ _
  have hg0 : ∀ w, 0 ≤ (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
      then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := fun w => by
    split_ifs; exacts [hX0 w, le_rfl]
  have hE0 := Finset.sum_nonneg fun w (_ : w ∈ A) => hg0 w
  have h2μ : 0 ≤ 2 / μ := by positivity
  have hR0 : 0 ≤ 2 / μ * ((Al \ A).card : ℝ) + 2 / μ * ∑ w ∈ A,
      (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
        then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) :=
    add_nonneg (mul_nonneg h2μ (by positivity)) (mul_nonneg h2μ hE0)
  have hcore1 : X.C.core X.c₁ X.c₂ ≤ 1 := by unfold PolyCtx.core; split_ifs <;> norm_num
  refine (mul_le_of_le_one_left (X.nodeBad_nonneg v) hcore1).trans ?_
  unfold DescCtx.nodeBad
  by_cases hLG : X.LocGood v
  swap
  · rw [if_neg hLG, if_pos (not_le.1 hLG)]; linarith
  rw [if_pos hLG, if_neg hentry, if_neg (not_lt.2 hLG)]
  have hbox : ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) ≤
      2 / μ * ((Al \ A).card : ℝ) + 2 / μ * ∑ w ∈ A,
        (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
          then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := by
    calc _ ≤ ∑ w ∈ X.C.P.latBox v.q v.rq, ((if w ∈ Al \ A then 2 / μ else 0) +
          (if w ∈ A then 2 / μ * (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
            then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) else 0)) :=
          Finset.sum_le_sum fun w hw => by
            have hacc0 := X.acc_nonneg v w
            by_cases hwA : w ∈ A
            · have hnA : w ∉ Al \ A := fun h => (Finset.mem_sdiff.1 h).2 hwA
              rw [if_neg hnA, if_pos hwA, zero_add]
              by_cases hN : X.Nice v w
              · rw [if_pos hN, mul_zero]; exact mul_nonneg h2μ (hg0 w)
              · have hE : X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) := by
                  by_contra hE; exact hN ⟨hwA, hE⟩
                rw [if_neg hN, mul_one, if_pos hE]
                calc X.acc v w ≤ 2 * X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) / μ :=
                      hacc hLG w hwA
                  _ = _ := by ring
            · rw [if_neg hwA, add_zero]
              by_cases hwAl : w ∈ Al
              · rw [if_pos (Finset.mem_sdiff.2 ⟨hwAl, hwA⟩)]
                have h1 := hgen hLG w hw
                have h2 : X.acc v w * (if X.Nice v w then 0 else 1) ≤ X.acc v w := by
                  split_ifs <;> simp [hacc0]
                linarith
              · rw [hzero w hwAl, zero_mul]; split_ifs <;> positivity
      _ = ∑ w ∈ X.C.P.latBox v.q v.rq ∩ (Al \ A), 2 / μ +
          ∑ w ∈ X.C.P.latBox v.q v.rq ∩ A, 2 / μ *
            (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
              then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
      _ ≤ ∑ w ∈ Al \ A, 2 / μ + ∑ w ∈ A, 2 / μ *
            (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
              then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) :=
          add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => h2μ)
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun w _ _ => mul_nonneg h2μ (hg0 w))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have := hT hLG
  linarith

end DescCtx

namespace PolyCtx
variable (C : PolyCtx)

/-- The history slices, in the order `(S, O)` of Lemma 4.4(1). -/
theorem E2_orient (v : TNode) (p jj : Fin v.H.length → ℕ) (hD : C.NodeHyp (v.toND C.P p jj))
    (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 (C.slice v .one) (C.slice v .two)
        (fun c c' => Φ ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other)) =
      C.E2 (C.sliceS (v.toND C.P p jj) ∩ C.LNBt) (C.sliceO (v.toND C.P p jj) ∩ C.LNBt) Φ := by
  obtain ⟨h1, h2⟩ := C.slice_eq v p jj hD
  cases hι : v.ι with
  | one => rw [hι] at h1 h2; rw [← h1, ← h2]; rfl
  | two => rw [hι] at h1 h2; rw [← h1, ← h2, ← C.E2_swap]; rfl

/-- `GoodNode` gives the slice hypotheses of Lemma 4.4(1). -/
theorem sliceSO_core_nonempty (v : TNode) (p jj : Fin v.H.length → ℕ)
    (hD : C.NodeHyp (v.toND C.P p jj)) (hS1 : (C.slice v .one ∩ C.Bcore).Nonempty)
    (hS2 : (C.slice v .two ∩ C.Bcore).Nonempty) :
    (C.sliceS (v.toND C.P p jj) ∩ C.Bcore).Nonempty ∧
      (C.sliceO (v.toND C.P p jj) ∩ C.Bcore).Nonempty := by
  have hsl := C.slice_eq v p jj hD
  set D := v.toND C.P p jj
  have hsl1 := hsl.1; have hsl2 := hsl.2
  have hm := Finset.inter_subset_inter_right (u := C.Bcore)
    (Finset.inter_subset_left : C.sliceS D ∩ C.LNBt ⊆ C.sliceS D)
  have hm' := Finset.inter_subset_inter_right (u := C.Bcore)
    (Finset.inter_subset_left : C.sliceO D ∩ C.LNBt ⊆ C.sliceO D)
  cases hι : v.ι with
  | one =>
    rw [hι] at hsl1 hsl2
    have h1 : (C.sliceS D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl1]; exact hS1
    have h2 : (C.sliceO D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl2]; exact hS2
    exact ⟨h1.mono hm, h2.mono hm'⟩
  | two =>
    rw [hι] at hsl1 hsl2
    have h1 : (C.sliceS D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl1]; exact hS2
    have h2 : (C.sliceO D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl2]; exact hS1
    exact ⟨h1.mono hm, h2.mono hm'⟩

end PolyCtx

/-! ### Timeout helpers (shared by the node and the root) -/

/-- `Pr[trialLoop = FAIL] ≤ s^T` if a trial never returns `FAIL` and skips with probability
`≤ s`. -/
theorem trialLoop_prob_fail_le {α : Type} (T : ℕ) (tr : Dist (TrialStep α)) (htr : tr.Valid)
    (hf : tr.prob (fun o => o = .fail) = 0) (s : ℝ)
    (hs : tr.prob (fun o => o = .skip) ≤ s) :
    (trialLoop T tr).prob (fun o => o = .fail) ≤ s ^ T := by
  classical
  have hk0 : 0 ≤ tr.prob (fun o => o = .skip) := Dist.prob_nonneg htr.1 _
  have hs0 : 0 ≤ s := hk0.trans hs
  induction T with
  | zero => simp [trialLoop, Dist.prob]  -- UNCHECKED: closes 1 ≤ s^0 (pure .fail)
  | succ T ih =>
    have e : (trialLoop (T + 1) tr).prob (fun o => o = .fail) =
        tr.prob (fun o => o = .skip) * (trialLoop T tr).prob (fun o => o = .fail) +
          tr.prob (fun o => o = .fail) := by
      unfold Dist.prob
      simp only [trialLoop]
      rw [Dist.expect_bind]
      refine (Dist.expect_congr (ψ := fun o =>
          (trialLoop T tr).expect (fun o => if o = DOut.fail then (1 : ℝ) else 0) *
            (if o = TrialStep.skip then 1 else 0) + (if o = TrialStep.fail then 1 else 0))
          fun o _ => ?_).trans ?_
      · cases o with
        | skip => simp
        | fail => simp
        | split g => simp
        | accept b => simp
      rw [Dist.expect_add, Dist.expect_const_mul, mul_comm]
    rw [e, hf, add_zero]
    calc tr.prob (fun o => o = .skip) * (trialLoop T tr).prob (fun o => o = .fail)
        ≤ tr.prob (fun o => o = .skip) * s ^ T := mul_le_mul_of_nonneg_left ih hk0
      _ ≤ s * s ^ T := mul_le_mul_of_nonneg_right hs (pow_nonneg hs0 T)
      _ = s ^ (T + 1) := (pow_succ' s T).symm

/-- Arithmetic of the timeout: `(1 − p)^T ≤ e^{−pT}` with `p = L/(2K)` and
`T ≥ 8 (L̂₁+1)³ K / E`, `E ≤ L`, `(ln N)² ≤ (L̂₁+1)³`. -/
theorem timeout_core {T : ℕ} {K L sk E x Lh : ℝ} (hK : 0 < K) (hE : 0 < E)
    (hEL : E ≤ L) (hxL : x ≤ Lh) (hx0 : 0 ≤ x)
    (hT : 8 * Lh * K / E ≤ (T : ℝ)) (hsk0 : 0 ≤ sk) (hsk : sk ≤ 1 - L / 2 / K) :
    sk ^ T ≤ exp (-4 * x) := by
  have hL : 0 < L := lt_of_lt_of_le hE hEL
  have hE' : E ≠ 0 := hE.ne'
  have hK' : K ≠ 0 := hK.ne'
  have hp0 : 0 < L / 2 / K := by positivity
  set p := L / 2 / K with hp
  have h1 : sk ^ T ≤ (1 - p) ^ T := pow_le_pow_left₀ hsk0 hsk T
  have h2 : 1 - p ≤ exp (-p) := by have := Real.add_one_le_exp (-p); linarith
  have h3 : (1 - p) ^ T ≤ exp (-p) ^ T := pow_le_pow_left₀ (by linarith) h2 T
  have h4 : exp (-p) ^ T = exp (-(p * T)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 : 4 * x ≤ p * T := by
    have hLh0 : 0 ≤ Lh := hx0.trans hxL
    have h6 : p * (8 * Lh * K / E) = 4 * Lh * (L / E) := by rw [hp]; field_simp; ring
    have h7 : 1 ≤ L / E := (one_le_div hE).2 hEL
    calc 4 * x ≤ 4 * Lh := by linarith
      _ ≤ 4 * Lh * (L / E) := le_mul_of_one_le_right (mul_nonneg (by norm_num) hLh0) h7
      _ = p * (8 * Lh * K / E) := h6.symm
      _ ≤ p * T := mul_le_mul_of_nonneg_left hT hp0.le
  calc sk ^ T ≤ exp (-(p * T)) := h1.trans (h3.trans h4.le)
    _ ≤ exp (-4 * x) := exp_le_exp.2 (by linarith)

/-- `(ln N)² ≤ (L̂₁ + 1)³`. -/
theorem timeout_L1h {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    log (P.N : ℝ) ^ 2 ≤ ((P.L1h : ℝ) + 1) ^ 3 := by
  have h1 := (abs_le.1 hP.L1h_near).1
  have h2 : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  norm_num at h2
  have h3 : log (P.N : ℝ) ≤ (P.L1h : ℝ) + 1 := by linarith
  have h4 : 1 ≤ log (P.N : ℝ) := by linarith
  calc log (P.N : ℝ) ^ 2 ≤ log (P.N : ℝ) ^ 3 := pow_le_pow_right₀ h4 (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ (by linarith) h3 3

/-- The trial loop's failure probability from the per-trial skip bound `s₀ ≤ 1 − L_N(1/3,κ)/2/K`,
`K = ⌈E_q²/(31q)⌉`, `T = T_try(q, κ')`, `κ' < κ`. -/
theorem timeout_final {P : Params} (hP : P.Spec) (hL : LargeN P.N) (q : ℕ)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) {κ κ' s₀ : ℝ} (hκT : κ' = 2 ∨ κ' = 2.75)
    (hκ0 : 0 ≤ κ') (hκκ : κ' ≤ κ) (hκ : κ' ≤ (κ - κ') * 10 ^ 4)
    (hK : 0 < (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ)) (hs0 : 0 ≤ s₀)
    (hsk : s₀ ≤ 1 - L13 (P.N : ℝ) κ / 2 / (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ)) :
    s₀ ^ P.Ttry q κ' ≤ exp (-4 * log (P.N : ℝ) ^ 2) := by
  have hΛ : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hle : κ' * (P.Λ13h : ℝ) ≤ κ * Lambda13 (P.N : ℝ) := by
    have h1 : (P.Λ13h : ℝ) ≤ Lambda13 (P.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.Λ13h_near).2]
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0
    have h3 : (κ - κ') * 10 ^ 4 ≤ (κ - κ') * Lambda13 (P.N : ℝ) :=
      mul_le_mul_of_nonneg_left hΛ (by linarith)
    linarith
  have hE : exp (κ' * (P.Λ13h : ℝ)) ≤ L13 (P.N : ℝ) κ := exp_le_exp.2 hle
  refine timeout_core (T := P.Ttry q κ') hK (exp_pos _) hE (timeout_L1h hP hL)
    (sq_nonneg _) ?_ hs0 hsk  -- UNCHECKED: unification of x, Lh, T with the goal
  have hW := ((hP.Ttry_win q hBq hqQ κ' hκT).1 : P.TtryLo q κ' ≤ P.Ttry q κ')
  have hLo : (8 * ((P.L1h : ℝ) + 1) ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) /
      exp (κ' * P.Λ13h)) ≤ (P.TtryLo q κ' : ℝ) := Nat.le_ceil _
  exact hLo.trans (by exact_mod_cast hW)

/-- A trial of `AlgNode` after the uniform draw never returns `FAIL`. -/
theorem DescCtx.nodeF_nofail (X : DescCtx) (ι : Side) (j q rq : ℕ) (H : List HEntry)
    (a : ℤ × ℤ) : (X.nodeF ι j q rq H a).All fun o => o ≠ .fail := by
  classical
  unfold DescCtx.nodeF
  split_ifs
  all_goals first
    | exact Dist.all_pure (by intro h; cases h)
    | exact Dist.all_map fun t => by cases t <;> simp

/-- **Node bad step (one trial)** (PDF p. 40): at a node satisfying the hypotheses of
Lemma 4.4(1), on its history slices and locally good, "each trial accepts with probability at
least `μ_node(q)/(2|Λ_{q,r_q} ∩ B_q|)`": `Λ_{q,r_q} ∩ B_q` is nonempty, a trial never returns
`FAIL`, and a trial skips with probability `≤ 1 − (L_N(1/3, 2.04)/2)/⌈E_q²/(31q)⌉`. -/
theorem lemma_4_6_2_node_skip : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, (DescCtx.mk C c c').LocGood v →
      L13 P.N 2.04 ≤ C.μnode ((DescCtx.mk C c c').nd v) →
      (P.latBox v.q v.rq).Nonempty ∧ 0 < (⌈(P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) ∧
      ((DescCtx.mk C c c').nodeTrial v.ι (P.bucket v.q) v.q v.rq v.H).prob
        (fun o => o = .fail) = 0 ∧
      ((DescCtx.mk C c c').nodeTrial v.ι (P.bucket v.q) v.q v.rq v.H).prob
        (fun o => o = .skip) ≤
        1 - L13 (P.N : ℝ) 2.04 / 2 / (⌈(P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) := by
  classical
  obtain ⟨C0, h362⟩ := lemma_3_6_2
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine (h362.and hLN).mono fun P hP ⟨h36, hL⟩ => ?_
  intro C hCP hHyp hg v hv c hc c' hc' hLG hμ
  subst hCP
  obtain ⟨⟨pp, jj, hD⟩, hS1, hS2⟩ := hv
  set X := DescCtx.mk C c c' with hX
  have hD2 := hD
  obtain ⟨-, hqp, hqb, -, hrq, hns, -⟩ := hD2
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hqp' : v.q.Prime := hqp
  have hBq' : C.P.B < v.q := hBq
  have hqQ' : v.q ≤ C.P.Q0 := hqQ
  have hrq' : v.rq < v.q := hrq
  have hns' : C.P.NonSkewed v.q v.rq := hns
  have hbox : ((C.P.latBox v.q v.rq).card : ℝ) ≤ (C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q) :=
    (h36 v.q v.rq hqp' hBq' hqQ' hrq' hns').2.1
  have hμpos : 0 < C.μnode (X.nd v) := lt_of_lt_of_le (exp_pos _) hμ
  have hZ : C.μnode (X.nd v) / 2 ≤
      ∑ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) := hLG
  have hAne : (X.aclean v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hZ
    linarith
  have hsubP : X.aclean v ⊆ C.P.latBoxPrim v.q v.rq := fun a ha =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (Params.AcleanSet_subset _ _ _ ha)).1).1
  have hsub : X.aclean v ⊆ C.P.latBox v.q v.rq := fun a ha =>
    (Finset.mem_filter.1 (hsubP ha)).1
  have hne : (C.P.latBox v.q v.rq).Nonempty := hAne.mono hsub
  have hB : (0 : ℝ) < (C.P.latBox v.q v.rq).card := by
    exact_mod_cast Finset.card_pos.2 hne
  have hKpos : 0 < (⌈(C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) := by
    have h1 : 0 < (C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q) := lt_of_lt_of_le hB hbox
    exact_mod_cast Nat.ceil_pos.2 h1
  have hBK : ((C.P.latBox v.q v.rq).card : ℝ) ≤
      (⌈(C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) := hbox.trans (Nat.le_ceil _)
  have hpass : ∀ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) ≤
      (X.nodeF v.ι (C.P.bucket v.q) v.q v.rq v.H a).prob (fun o => o = .accept a) := by
    intro a ha
    rcases (C.Xa_nonneg (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)).lt_or_eq with hp | h0
    · exact DescCtx.pass_of_aclean hP hL v hD hc hc' ha hp
    · rw [← h0]; exact Dist.prob_nonneg (X.valid_nodeF _ _ _ _ _ _).1 _
  have hTv := X.valid_nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H
  -- a trial never returns FAIL on a nonempty box
  have hfail : (X.nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H).prob (fun o => o = .fail) = 0 := by
    rw [DescCtx.nodeTrial_eq, if_neg (not_not.2 hne)]
    unfold Dist.prob
    rw [Dist.expect_bind, Dist.expect_uniform]
    have hz : ∀ a ∈ C.P.latBox v.q v.rq,
        (X.nodeF v.ι (C.P.bucket v.q) v.q v.rq v.H a).expect
          (fun o => if o = .fail then (1 : ℝ) else 0) = 0 := by
      intro a _
      have := DescCtx.prob_zero_of_all (X.nodeF_nofail v.ι (C.P.bucket v.q) v.q v.rq v.H a)
        (Q := fun o => o = .fail) (fun o h ho => h ho)
      unfold Dist.prob at this; exact this
    rw [Finset.sum_eq_zero hz, zero_div]
  have hsum : (∑ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)) /
      (C.P.latBox v.q v.rq).card ≤
      ∑ a ∈ X.aclean v, (X.nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H).prob
        (fun o => o = .accept a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [X.nodeTrial_prob_accept _ _ _ _ _ (hsub ha)]
    exact div_le_div_of_nonneg_right (hpass a ha) hB.le
  have hsk := DescCtx.prob_skip_add_accept_le _ hTv (X.aclean v)
  have hL2 : L13 (C.P.N : ℝ) 2.04 / 2 ≤
      ∑ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) := by linarith
  have hchain : L13 (C.P.N : ℝ) 2.04 / 2 / (⌈(C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) ≤
      (∑ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)) /
        (C.P.latBox v.q v.rq).card :=
    (div_le_div_of_nonneg_left (div_nonneg (exp_pos _).le (by norm_num)) hB hBK).trans
      (div_le_div_of_nonneg_right hL2 hB.le)
  have hs : (X.nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H).prob (fun o => o = .skip) ≤
      1 - L13 (C.P.N : ℝ) 2.04 / 2 / (⌈(C.P.Efun v.q : ℝ) ^ 2 / (31 * v.q)⌉₊ : ℝ) := by
    linarith
  exact ⟨hne, hKpos, hfail, hs⟩


/-- **Node bad step (timeout)** (PDF p. 40): at a node satisfying the hypotheses of
Lemma 4.4(1), on its history slices and locally good, each trial accepts with probability
`≥ ∑_{a ∈ A_clean} X_a/|Λ_{q,r_q} ∩ B_q| ≥ (μ_node/2)/⌈E_q²/(31q)⌉` (every `a ∈ A_clean` with
`X_a > 0` passes the filters, `pass_of_aclean`; `|Λ_{q,r_q} ∩ B_q| ≤ E_q²/(31q)` by Lemma 3.6(2),
`(q, r_q)` non-skewed), and `μ_node ≥ L_N(1/3, 2.04)` (Lemma 4.4(1));
`T_try(q) = ⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(2.00Λ̂_{1/3})⌉` independent trials all skip with probability
`≤ e^{−4(ln N)²}` (a trial never returns `fail`: `Λ_{q,r_q} ∩ B_q ⊇ A_clean ≠ ∅`). -/
theorem lemma_4_6_2_node_bad_timeout : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, (DescCtx.mk C c c').LocGood v →
      L13 P.N 2.04 ≤ C.μnode ((DescCtx.mk C c c').nd v) →
      ((DescCtx.mk C c c').trialOut v).prob (fun o => o = .fail) ≤ exp (-4 * log P.N ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine (lemma_4_6_2_node_skip.and hLN).mono fun P hP ⟨hsk, hL⟩ => ?_
  intro C hCP hHyp hg v hv c hc c' hc' hLG hμ
  obtain ⟨-, hKpos, hfail, hs⟩ := hsk C hCP hHyp hg v hv c hc c' hc' hLG hμ
  subst hCP
  obtain ⟨⟨pp, jj, hD⟩, -, -⟩ := hv
  obtain ⟨-, -, hqb, -⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hTv := (DescCtx.mk C c c').valid_nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H
  unfold DescCtx.trialOut
  refine (trialLoop_prob_fail_le _ _ hTv hfail _ le_rfl).trans ?_
  exact timeout_final hP hL v.q hBq hqQ (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) hKpos
    (Dist.prob_nonneg hTv.1 _) hs

/-- **Node bad step (numerics)** (PDF p. 40): `e^{−25(ln ln N)²} + e^{−4(ln N)²} +
10L_N(1/3,1.50)/L_N(1/3,2.04) + 2L_N(1/3,−0.4) ≤ 2e^{−25(ln ln N)²}`. -/
theorem lemma_4_6_2_node_bad_numeric : EvParams fun P =>
    exp (-25 * P.llN ^ 2) + exp (-4 * log P.N ^ 2) + 10 * L13 P.N 1.50 / L13 P.N 2.04 +
      2 * L13 P.N (-0.4) ≤ 2 * exp (-25 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le_exp_loglog 12 0 26 (ε := 0.4) (by norm_num),
    eventually_const_mul_exp_loglog_le 2 (a := 26) (b := 25) (by norm_num),
    eventually_loglog_ge 20, eventually_log_ge 1, eventually_LargeN] with N h1 h3 h4 h5 hL P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ)) with hx
  simp only [pow_zero, mul_one] at h1
  have hlx : exp x = log (P.N : ℝ) := exp_log (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  have he : 10 * x ≤ exp x := by nlinarith
  have he2 : (10 * x) ^ 2 ≤ exp x ^ 2 := pow_le_pow_left₀ (by linarith) he 2
  have hT : exp (-4 * log (P.N : ℝ) ^ 2) ≤ exp (-26 * x ^ 2) := by
    apply exp_le_exp.2
    rw [← hlx]
    nlinarith
  have hΛ : 0 ≤ Lambda13 (P.N : ℝ) := by have := hL.lam; linarith
  have hdiv : 10 * L13 (P.N : ℝ) 1.50 / L13 P.N 2.04 ≤ 10 * L13 P.N (-0.4) := by
    have e : 10 * L13 (P.N : ℝ) 1.50 / L13 P.N 2.04 = 10 * L13 P.N (-0.54) := by
      unfold L13
      rw [mul_div_assoc, ← exp_sub]
      congr 2; ring
    rw [e]
    unfold L13
    have : exp (-0.54 * Lambda13 (P.N : ℝ)) ≤ exp (-0.4 * Lambda13 (P.N : ℝ)) :=
      exp_le_exp.2 (by nlinarith)
    linarith
  linarith

/-- **Tree step (bad node)** (PDF p. 40): at a node satisfying the
hypotheses of Lemma 4.4(1), conditioned on its history slices,
`E[1_{B̃²_core} nodeBad] ≤ e^{−25(ln ln N)²} + e^{−4(ln N)²} + L_N(1/3,−0.50) + 2L_N(1/3,−0.4)
≤ 2e^{−25(ln ln N)²}`: entry checks pass (`NodeHyp`), local goodness and `E_sk` by Lemma 4.4(1),
timeout by the size of `T_try`, the accepted pair lies in `A_alg` and
`Pr[a ∈ A_alg \ A_clean] ≤ 5L_N(1/3,1.50)/μ_node ·2` by Lemma 3.6(4). -/
theorem lemma_4_6_2_tree_node_bad (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      C.E2 (C.slice v .one) (C.slice v .two)
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).nodeBad v) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  have H := (((lemma_4_6_2_cancel_acc hC).and lemma_4_6_2_node_bad_timeout).and
    ((lemma_4_6_2_cancel_clean hC).and (lemma_4_4_1 hC))).and
    (lemma_4_6_2_node_bad_numeric.and hLN)
  refine H.mono fun P hP ⟨⟨⟨hacc, htime⟩, hcl, h441⟩, hnum, hL⟩ => ?_
  intro C hCP hHyp hg v hv
  subst hCP
  obtain ⟨⟨pp, jj, hD⟩, hS1, hS2⟩ := hv
  have hv : C.GoodNode v := ⟨⟨pp, jj, hD⟩, hS1, hS2⟩
  set D := v.toND C.P pp jj with hDdef
  set A := C.P.AcleanSet C.g₀ C.g₁ (v.toND C.P (fun _ => 0) (fun _ => 0)).anc with hA
  set Al := C.P.Aalg C.g₀ C.g₁ (v.toND C.P (fun _ => 0) (fun _ => 0)).anc with hAl
  set U1 := C.slice v .one
  set U2 := C.slice v .two
  have hSne := C.sliceSO_core_nonempty v pp jj hD hS1 hS2
  have hclean : C.P.CleanSet C.g₀ C.g₁ D.anc A := hcl C rfl hHyp hg v hv
  have hcard : ((Al \ A).card : ℝ) ≤ 5 * L13 C.P.N 1.50 := hclean.2.2.1
  obtain ⟨hμ, hmom⟩ := h441 C rfl hHyp hg D hD hSne.1 hSne.2 A hclean
  obtain ⟨-, hloc, hesk⟩ := hmom true
  simp only [ite_true] at hloc hesk
  set μ := C.μnode D with hμdef
  have hμpos : 0 < μ := lt_of_lt_of_le (exp_pos _) hμ
  have he25 : 0 ≤ exp (-25 * C.P.llN ^ 2) := (exp_pos _).le
  by_cases hZ : C.Z0 U1 = 0 ∨ C.Z0 U2 = 0
  · rw [C.E2_of_Z0_eq_zero hZ]; linarith
  push Not at hZ
  obtain ⟨hZ1, hZ2⟩ := hZ
  set T := exp (-4 * log (C.P.N : ℝ) ^ 2) with hT
  -- facts on the node
  have hD2 := hD
  obtain ⟨-, -, -, -, -, -, -, hall, -, -, -⟩ := hD2
  have hpos : ∀ t : Fin v.H.length, 0 ≤ (v.H[t]).2.1 ∧ 0 ≤ (v.H[t]).2.2 := by
    intro t
    obtain ⟨-, -, -, -, -, h1, -, h3, -, -⟩ := hall t
    change 1 ≤ (DescCtx.hy v.ι v.H[t]).toNat at h1
    change 1 ≤ (DescCtx.hy v.ι.other v.H[t]).toNat at h3
    have key : ∀ x : ℤ, 1 ≤ x.toNat → 0 ≤ x := fun x h => by omega
    have k1 := key _ h1
    have k3 := key _ h3
    cases hι : v.ι
    · rw [hι] at k1 k3; exact ⟨k1, k3⟩
    · rw [hι] at k1 k3; exact ⟨k3, k1⟩
  -- the two functions of Lemma 4.4(1), in the order `(S, O)`
  let Φ1 : C.Vec → C.Vec → ℝ := fun cS cO =>
    if C.Zclean D A cS cO < μ / 2 then 1 else 0
  let Φ2 : C.Vec → C.Vec → ℝ := fun cS cO =>
    ∑ w ∈ A, if C.Esk D w cS cO then C.Xa D w cS cO else 0
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U1, ∀ c' ∈ U2, C.core c c' * (DescCtx.mk C c c').nodeBad v ≤
      (Φ1 ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other) + T) +
        (2 / μ * ((Al \ A).card : ℝ) +
          2 / μ * Φ2 ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other)) := by
    intro c hc c' hc'
    set X := DescCtx.mk C c c' with hX
    have hanc := X.ancData_eq_anc v hpos
    have hsubP : X.aclean v ⊆ C.P.latBoxPrim v.q v.rq := fun a ha =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Params.AcleanSet_subset _ _ _ ha)).1).1
    have hsub : X.aclean v ⊆ C.P.latBox v.q v.rq := fun a ha =>
      (Finset.mem_filter.1 (hsubP ha)).1
    have hpass : ∀ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) ≤
        (X.nodeF v.ι (C.P.bucket v.q) v.q v.rq v.H a).prob (fun o => o = .accept a) := by
      intro a ha
      rcases (C.Xa_nonneg (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)).lt_or_eq with hp | h0
      · exact DescCtx.pass_of_aclean hP hL v hD hc hc' ha hp
      · rw [← h0]; exact Dist.prob_nonneg (X.valid_nodeF _ _ _ _ _ _).1 _
    exact X.nodeBad_pt v (exp_pos _).le hμpos
      (DescCtx.NodeHyp.entry_ok X hP hL v hD)
      (fun hLG => htime C rfl hHyp hg v hv c hc c' hc' hLG hμ)
      (fun w hw => X.acc_eq_zero_of_not_Aalg v (by rw [hanc]; exact hw))
      (fun hLG w hw => X.acc_le_inv v w hw hsub hμpos hLG hpass)
      (fun hLG w hw => hacc C rfl hHyp hg v hv c hc c' hc' hLG w hw)
  refine (C.E2_mono hpt).trans ?_
  rw [C.E2_add, C.E2_add, C.E2_add, C.E2_const_mul, C.E2_const_mul,
    C.E2_orient v pp jj hD Φ1, C.E2_orient v pp jj hD Φ2]
  have hconst : ∀ a : ℝ, C.E2 U1 U2 (fun _ _ => a) = a := fun a => by
    have := C.E2_const_mul U1 U2 a (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, C.E2_one hZ1 hZ2, mul_one]
  rw [hconst, hconst]
  have h1 : C.E2 (C.sliceS D ∩ C.LNBt) (C.sliceO D ∩ C.LNBt) Φ1 ≤ exp (-25 * C.P.llN ^ 2) := hloc
  have h2 : 2 / μ * C.E2 (C.sliceS D ∩ C.LNBt) (C.sliceO D ∩ C.LNBt) Φ2 ≤
      2 * L13 C.P.N (-0.4) := by
    calc _ ≤ 2 / μ * (L13 C.P.N (-0.4) * μ) := mul_le_mul_of_nonneg_left hesk (by positivity)
      _ = _ := by field_simp
  have hL0 : 0 < L13 (C.P.N : ℝ) 2.04 := exp_pos _
  have h3 : 2 / μ * ((Al \ A).card : ℝ) ≤ 10 * L13 C.P.N 1.50 / L13 C.P.N 2.04 := by
    calc 2 / μ * ((Al \ A).card : ℝ) ≤ 2 / L13 C.P.N 2.04 * (5 * L13 C.P.N 1.50) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hL0 hμ) hcard
            (by positivity) (by positivity)
      _ = _ := by ring
  linarith

end IntegerFactorization
