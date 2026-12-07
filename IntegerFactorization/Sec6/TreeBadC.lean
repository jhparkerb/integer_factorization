module

public import IntegerFactorization.Sec6.TreeLocalC

@[expose] public section

/-!
# Lemma 4.6(2) for the capped tree: the bad node, the bad root, the telescoping (PDF p. 40–41)

The proof of Lemma 4.6(2) (PDF pp. 40–41), for the capped `DescentTree` (Definition 4.5 with the
caps of p. 45), step by step through the relaxed tree with exact trial laws
(`Sec6/Lemma46Tree.lean`; the pieces in `Sec6/TreeNode.lean`, `Sec6/TreeRoot.lean`):

* `E2_nodeBadC_le`, `E2_rootBadC_le`: the bad node and the bad root, with the pointwise bounds
  `nodeBadC_pt`, `rootBadC_pt`, the capped timeouts `trialOutC_fail_le`, `rootOutC_fail_le`
  ("Exhausting `T_try(q)` trials or hitting any internal proposal/coin cap has probability at most
  `e^{−4(ln N)²}`", p. 40) and the capped acceptance probabilities at most the exact ones
  (`accC_le`, `accRootC_le`);
* `E2_treeFailC_le`: the telescoping, with one capped level
  weighing at most one level of the relaxed tree (`nodeStepC_le`, `rootStepC_le`) and the
  cancellation steps `E2_nodeStep_le`, `E2_rootStep_le` of the relaxed tree.
-/

namespace IntegerFactorization

open Real

/-- The parameter facts the capped trials need: `T_el ≥ 1`, `N > 1`, `⌊½√N⌋ < N`. -/
theorem Params.capFacts {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    1 ≤ P.Tel ∧ 1 < P.N ∧ (P.sqrtHalf : ℤ) < P.N := by
  have hy4 : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  have hT : 1 ≤ P.Tel := Params.one_le_Tel hP (by linarith)
  have hN : 1 < P.N := by
    by_contra h
    have h1 : (P.N : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
    have : log (P.N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  have hsN : (P.sqrtHalf : ℤ) < P.N := by
    have : P.sqrtHalf < P.N := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sqrt_lt_self hN)
    exact_mod_cast this
  exact ⟨hT, hN, hsN⟩

/-- **Tree step (bad node), capped** (PDF p. 40): at a node
satisfying the hypotheses of Lemma 4.4(1), conditioned on its history slices,
`E[1_{B̃²_core} nodeBadC] ≤ e^{−25(ln ln N)²} + e^{−4(ln N)²} + L_N(1/3,−0.50) + 2L_N(1/3,−0.4)
≤ 2e^{−25(ln ln N)²}`. -/
theorem E2_nodeBadC_le
    (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
      C.E2 (C.slice v .one) (C.slice v .two)
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).nodeBadC prim fac v) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  have H := (((acc_le_two_mul_Xa_div_μnode hC).and trialOutC_fail_le).and
    ((cleanSet_acleanOf_of_goodNode hC).and (lemma_4_4_1 hC))).and
    (nodeBad_numeric.and hLN)
  refine H.mono fun P hP ⟨⟨⟨hacc, htime⟩, hcl, h441⟩, hnum, hL⟩ => ?_
  intro C hCP hHyp hg v hv prim _ fac hfac hfacOk
  subst hCP
  obtain ⟨hT, hN, hsN⟩ := Params.capFacts hP hL
  obtain ⟨⟨pp, jj, hD⟩, hS1, hS2⟩ := hv
  have hv : C.GoodNode v := ⟨⟨pp, jj, hD⟩, hS1, hS2⟩
  have hH := TNode.hpos_of_nodeHyp hD
  have hqp : v.q.Prime := hD.2.1
  have hqN : v.q ≤ C.N := by
    obtain ⟨-, -, hqb, -⟩ := hD
    exact (Params.bucket_range hP hL hqb).2.trans Params.Q0_le_N
  set D := v.toND C.P pp jj with hDdef
  set A := C.P.acleanOf C.g₀ C.g₁ (v.toND C.P (fun _ => 0) (fun _ => 0)).anc with hA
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
  set T := exp (-4 * log (C.P.N : ℝ) ^ 2) with hTd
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
  let Φ1 : C.Vec → C.Vec → ℝ := fun cS cO =>
    if C.Zclean D A cS cO < μ / 2 then 1 else 0
  let Φ2 : C.Vec → C.Vec → ℝ := fun cS cO =>
    ∑ w ∈ A, if C.Esk D w cS cO then C.Xa D w cS cO else 0
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U1, ∀ c' ∈ U2, C.core c c' * (DescCtx.mk C c c').nodeBadC prim fac v ≤
      (Φ1 ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other) + T) +
        (2 / μ * ((Al \ A).card : ℝ) +
          2 / μ * Φ2 ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other)) := by
    intro c hc c' hc'
    set X := DescCtx.mk C c c' with hX
    have hanc := X.ancData_eq_anc v hpos
    have hsubP : X.aclean v ⊆ C.P.latBoxPrim v.q v.rq := fun a ha =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Params.acleanOf_subset _ _ _ ha)).1).1
    have hsub : X.aclean v ⊆ C.P.latBox v.q v.rq := fun a ha =>
      (Finset.mem_filter.1 (hsubP ha)).1
    have hpass : ∀ a ∈ X.aclean v, C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) ≤
        (X.nodeF v.ι (C.P.bucket v.q) v.q v.rq v.H a).prob (fun o => o = .accept a) := by
      intro a ha
      rcases (C.Xa_nonneg (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)).lt_or_eq with hp | h0
      · exact DescCtx.pass_of_aclean hP hL v hD hc hc' ha hp
      · rw [← h0]; exact Dist.prob_nonneg (X.valid_nodeF _ _ _ _ _ _).1 _
    have hTc : X.LocGood v → ((X.trialOutC prim fac v).outProb (· = .fail)).toReal ≤ T :=
      fun hLG => DescCtx.toReal_le_of_le_ofReal (exp_pos _).le
        (htime C rfl hHyp hg v hv c hc c' hc' hLG hμ prim fac hfac hfacOk)
    have hle : X.LocGood v → ∀ w ∈ C.P.latBox v.q v.rq,
        (X.accC prim fac v w).toReal ≤ X.acc v w :=
      fun _ w hw => DescCtx.toReal_le_of_le_ofReal (X.acc_nonneg v w)
        (DescCtx.accC_le (X := X) (prim := prim) hP hL hfac hfacOk hT hN hsN v hqp hqN hH
          ⟨w, hw⟩ w)
    exact X.nodeBadC_pt v (exp_pos _).le hμpos
      (DescCtx.NodeHyp.entry_ok X hP hL v hD) hTc hle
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

/-- **Tree step (bad root), capped** (PDF p. 40):
`E[1_{B̃²_core} rootBadC] ≤ 2e^{−25(ln ln N)²}`. -/
theorem E2_rootBadC_le
    (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
      C.E2 C.LNBt C.LNBt (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootBadC prim fac q₀) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  have H := ((accRoot_le_two_mul_X0a_div_μroot.and rootOutC_fail_le).and
    (P0_prime_dvd_f_le.and (lemma_4_4_2 hC))).and
    ((rootBad_numeric.and two_mul_one_add_exp_loglog_le_three).and
      (hLN.and (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩)))
  refine H.mono fun P hP ⟨⟨⟨hacc, htime⟩, hcross, h442⟩, ⟨hnum, hnum2⟩, hL, hN3⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀ prim _ fac hfac hfacOk
  subst hCP
  obtain ⟨hTel, -, hsN⟩ := Params.capFacts hP hL
  have hr0 : q₀ ∈ C.P.rootPrimes C.g₀ C.g₁ := (Finset.mem_filter.1 hq₀).1
  unfold Params.rootPrimes at hr0
  obtain ⟨-, hq0p, hqd0⟩ := Finset.mem_filter.1 hr0
  have hg1 : ¬ q₀ ∣ C.g₁ := fun h => hqd0 (Dvd.dvd.mul_left h _)
  set U := C.LNBt with hU
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  obtain ⟨hμ, hmom⟩ := h442 C rfl hHyp hg q₀ hq₀
  obtain ⟨hfirst, hloc, hesk⟩ := hmom true
  simp only [ite_true] at hfirst hloc hesk
  have hμpos : 0 < C.μroot q₀ := lt_of_lt_of_le (exp_pos _) hμ
  have hN0 : C.P.N ≠ 0 := by omega
  have hns : C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀) := (Finset.mem_filter.1 hq₀).2.1
  have he25 : 0 ≤ exp (-25 * C.P.llN ^ 2) := (exp_pos _).le
  by_cases hZ : C.Z0 U = 0
  · rw [C.E2_of_Z0_eq_zero (Or.inl hZ)]; linarith
  set T := exp (-4 * log (C.P.N : ℝ) ^ 2) with hT
  set Lg := logb 2 (C.P.N : ℝ) with hLg
  set μ := C.μroot q₀ with hμd
  have hLg0 : 0 ≤ Lg := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N))
  have hL5 : 0 ≤ L13 (C.P.N : ℝ) (-5) := (exp_pos _).le
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U, ∀ c' ∈ U, C.core c c' * (DescCtx.mk C c c').rootBadC prim fac q₀ ≤
      ((if C.Zroot q₀ c < μ / 2 then 1 else 0) + T) +
        ∑ w ∈ R, (2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
          2 / μ * (C.X0a w c * C.crossInd w c c')) := fun c hc c' hc' =>
    DescCtx.rootBadC_pt (C.LNBt_subset hc') hμpos (exp_pos _).le hns
      (fun hLG => DescCtx.toReal_le_of_le_ofReal (exp_pos _).le (htime C rfl hHyp q₀ hq₀ c
        (C.LNBt_subset hc) c' (C.LNBt_subset hc') hLG hμ prim fac hfac hfacOk))
      (fun _ w hw => DescCtx.toReal_le_of_le_ofReal (Dist.prob_nonneg (valid_trialLoop _
        ((DescCtx.mk C c c').valid_rootTrial q₀)).1 _) (DescCtx.accRootC_le
          (X := DescCtx.mk C c c') (prim := prim) hP hL hfac hfacOk hTel hsN hq0p hg1 ⟨w, hw⟩ w))
      (fun hLG => hacc C rfl hHyp q₀ hq₀ c (C.LNBt_subset hc) c' (C.LNBt_subset hc') hLG hμpos)
      (fun w hw => (DescCtx.mk C c c').accRoot_eq_zero hN0 q₀ hw)
  refine (C.E2_mono hpt).trans ?_
  rw [C.E2_add, C.E2_add, C.E2_sum]
  -- local goodness
  have hA : C.E2 U U (fun c _ => if C.Zroot q₀ c < μ / 2 then (1 : ℝ) else 0) ≤
      exp (-25 * C.P.llN ^ 2) := by
    rw [C.E2_left hZ (fun c => if C.Zroot q₀ c < μ / 2 then (1 : ℝ) else 0)]
    exact hloc
  -- timeout
  have hTe : C.E2 U U (fun _ _ => T) = T := by
    have := C.E2_const_mul U U T (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, C.E2_one hZ hZ, mul_one]
  -- the sum over `R_{q₀}`
  have hterm : ∀ w ∈ R, C.E2 U U (fun c c' => 2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
        2 / μ * (C.X0a w c * C.crossInd w c c')) =
      2 / μ * C.E0 U (fun c => if C.Esk0 w c then C.X0a w c else 0) +
        2 / μ * C.E2 U U (fun c c' => C.X0a w c * C.crossInd w c c') := by
    intro w _
    rw [C.E2_add, C.E2_const_mul, C.E2_const_mul,
      C.E2_left hZ (fun c => if C.Esk0 w c then C.X0a w c else 0)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hS1 : ∑ w ∈ R, 2 / μ * C.E0 U (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
      2 * L13 C.P.N (-0.4) := by
    have e := C.E0_sum R U (fun w c => if C.Esk0 w c then C.X0a w c else 0)
    calc _ = 2 / μ * C.E0 U (fun c => ∑ w ∈ R, if C.Esk0 w c then C.X0a w c else 0) := by
          rw [← Finset.mul_sum, e]
      _ ≤ 2 / μ * (L13 C.P.N (-0.4) * μ) := mul_le_mul_of_nonneg_left hesk (by positivity)
      _ = _ := by field_simp
  set e := exp (-26 * C.P.llN ^ 2) with he
  have hS2 : ∑ w ∈ R, 2 / μ * C.E2 U U (fun c c' => C.X0a w c * C.crossInd w c c') ≤
      2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) := by
    calc _ ≤ ∑ w ∈ R, 2 / μ * (3 * L13 C.P.N (-5) * Lg * ((1 + e) * C.ν0 w)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
            ((C.E2_X0a_crossInd_le U w (by positivity)
              (fun p hp hB hY hb => hcross C rfl hHyp hg q₀ hq₀ w hw p hp hB hY hb)
              (fun c hc => C.crossP_card_le hP hL hHyp hq₀ hw (C.LNBt_subset hc))).trans
              (mul_le_mul_of_nonneg_left (hfirst w hw) (by positivity))) (by positivity)
      _ = 2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) / μ * ∑ w ∈ R, C.ν0 w := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by
          have hνsum : ∑ w ∈ R, C.ν0 w = μ := rfl
          rw [hνsum]; field_simp
  have hS3 : 2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) ≤ 9 * Lg * L13 C.P.N (-5) := by
    have : 0 ≤ 3 * L13 C.P.N (-5) * Lg := by positivity
    nlinarith
  rw [hTe]
  linarith


namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- The failure term of the path telescoping for the capped `DescentTree` (PDF pp. 40–41):
`1_{B̃²_core} 1_{q₀ ∤ c_{1,d}c_{2,d}} 1_{gcd(c_{1,d}c_{2,d},N)=1}
(1 − Pr[DescentTree(q₀) ≠ FAIL])`. -/
noncomputable def treeFailC (prim : Primitives) [StatedStepCosts prim.C]
    (fac : ℕ → Comp (List (ℕ × ℕ))) (q₀ : ℕ)
    (c₁ c₂ : C.Vec) : ℝ :=
  if c₁ ∈ C.Bcore ∧ c₂ ∈ C.Bcore ∧ ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 then
    1 - (((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail).toReal
  else 0

theorem treeFailC_nonneg (prim : Primitives) [StatedStepCosts prim.C]
    (fac : ℕ → Comp (List (ℕ × ℕ))) (q₀ : ℕ)
    (c₁ c₂ : C.Vec) : 0 ≤ C.treeFailC prim fac q₀ c₁ c₂ := by
  unfold treeFailC
  split_ifs
  · linarith [Comp.toReal_outProb_le_one
      ((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀) DOut.NotFail]
  · exact le_rfl

end PolyCtx

/-- **L4.6(2) step (path telescoping), capped** (PDF pp. 40–41):
`E[treeFailC] ≤ ∑_{r=0}^{r_max} (3 log₂N)^r · 2e^{−25(ln ln N)²}`, `r_max = ⌊(J−1)/2⌋ + 1`.
One capped level weighs at most one level of the relaxed tree (`nodeStepC_le`, `rootStepC_le`),
then the cancellation steps of the relaxed tree apply. -/
theorem E2_treeFailC_le
    (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
      C.E2 C.LNBt C.LNBt (C.treeFailC prim fac q₀) ≤
        ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2),
          (3 * logb 2 P.N) ^ r * (2 * exp (-25 * P.llN ^ 2)) := by
  classical
  have H := (descentTreeC_fail_le_sum_rootSumC.and (E2_rootBadC_le hC)).and
    (((E2_nodeBadC_le hC).and (E2_rootStep_le hC)).and
      ((E2_nodeStep_le hC).and
        ((show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩).and Params.evLargeN)))
  refine H.mono fun P hP ⟨⟨hloc, hrb⟩, ⟨hnb, hrc⟩, hnc, hN, hL⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀ prim _ fac hfac hfacOk
  subst hCP
  obtain ⟨hT, hN1, hsN⟩ := Params.capFacts hP hL
  have hr0 : q₀ ∈ C.P.rootPrimes C.g₀ C.g₁ := (Finset.mem_filter.1 hq₀).1
  unfold Params.rootPrimes at hr0
  obtain ⟨-, hq0p, hqd0⟩ := Finset.mem_filter.1 hr0
  have hg1 : ¬ q₀ ∣ C.g₁ := fun h => hqd0 (Dvd.dvd.mul_left h _)
  set K0 := 2 * exp (-25 * C.P.llN ^ 2) with hK0
  set L := 3 * logb 2 (C.P.N : ℝ) with hL'
  have hK0n : 0 ≤ K0 := by positivity
  have hLn : 0 ≤ L := mul_nonneg (by norm_num)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N)))
  -- depth induction below a good node
  have claim : ∀ r, ∀ v, C.GoodNode v →
      C.E2 (C.slice v .one) (C.slice v .two)
        (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).badSumC prim fac r v) ≤ L ^ r * K0 := by
    intro r
    induction r with
    | zero =>
      intro v hv
      simpa [DescCtx.badSumC] using hnb C rfl hHyp hg v hv prim fac hfac hfacOk
    | succ r ih =>
      intro v hv
      obtain ⟨⟨pp, jj, hD⟩, -, -⟩ := id hv
      have hH := TNode.hpos_of_nodeHyp hD
      have hqp : v.q.Prime := hD.2.1
      have hqN : v.q ≤ C.N := by
        obtain ⟨-, -, hqb, -⟩ := hD
        exact (Params.bucket_range hP hL hqb).2.trans Params.Q0_le_N
      have hle : C.E2 (C.slice v .one) (C.slice v .two) (fun c₁ c₂ =>
            C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).badSumC prim fac (r + 1) v) ≤
          C.E2 (C.slice v .one) (C.slice v .two) (fun c₁ c₂ => C.core c₁ c₂ *
            (DescCtx.mk C c₁ c₂).nodeStep
              (fun k => (DescCtx.mk C c₁ c₂).badSumC prim fac r k) v) := by
        refine C.E2_mono fun c₁ _ c₂ _ => ?_
        have e : (DescCtx.mk C c₁ c₂).badSumC prim fac (r + 1) v =
            (DescCtx.mk C c₁ c₂).nodeStepC prim fac
              ((DescCtx.mk C c₁ c₂).badSumC prim fac r) v := rfl
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (DescCtx.nodeStepC_le (X := DescCtx.mk C c₁ c₂) (prim := prim) hP hL hfac hfacOk hT hN1
            hsN (DescCtx.badSumC_nonneg _ prim fac r) v fun _ => ⟨hqp, hqN, hH⟩)
          (C.core_nonneg c₁ c₂)
      have := hnc C rfl hHyp hg v hv
        (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSumC prim fac r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSumC_nonneg _ prim fac r k) ih
      calc _ ≤ _ := hle
        _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  have hroot : ∀ r, C.E2 C.LNBt C.LNBt
      (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ r) ≤ L ^ r * K0 := by
    intro r
    cases r with
    | zero => simpa [DescCtx.rootSumC] using hrb C rfl hHyp hg q₀ hq₀ prim fac hfac hfacOk
    | succ r =>
      have hle : C.E2 C.LNBt C.LNBt (fun c₁ c₂ =>
            C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ (r + 1)) ≤
          C.E2 C.LNBt C.LNBt (fun c₁ c₂ => C.core c₁ c₂ *
            (DescCtx.mk C c₁ c₂).rootStep q₀
              (fun k => (DescCtx.mk C c₁ c₂).badSumC prim fac r k)) := by
        refine C.E2_mono fun c₁ _ c₂ _ => ?_
        have e : (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ (r + 1) =
            (DescCtx.mk C c₁ c₂).rootStepC prim fac q₀
              ((DescCtx.mk C c₁ c₂).badSumC prim fac r) := rfl
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (DescCtx.rootStepC_le (X := DescCtx.mk C c₁ c₂) (prim := prim) hP hL hfac hfacOk hT hsN
            (DescCtx.badSumC_nonneg _ prim fac r) q₀ hq0p hg1)
          (C.core_nonneg c₁ c₂)
      have := hrc C rfl hHyp hg q₀ hq₀
        (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSumC prim fac r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSumC_nonneg _ prim fac r k)
        (claim r)
      calc _ ≤ _ := hle
        _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  calc C.E2 C.LNBt C.LNBt (C.treeFailC prim fac q₀)
      ≤ C.E2 C.LNBt C.LNBt (fun c₁ c₂ => ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2),
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ r) := by
        refine C.E2_mono fun c₁ h₁ c₂ h₂ => ?_
        unfold PolyCtx.treeFailC
        split_ifs with hc
        · obtain ⟨hb₁, hb₂, hq, hgcd⟩ := hc
          have hcore : C.core c₁ c₂ = 1 := by unfold PolyCtx.core; simp [hb₁, hb₂]
          simp only [hcore, one_mul]
          exact hloc C rfl hHyp hg q₀ hq₀ c₁ h₁ c₂ h₂ hq hgcd prim fac hfac hfacOk
        · exact Finset.sum_nonneg fun r _ =>
            mul_nonneg (C.core_nonneg c₁ c₂) (DescCtx.rootSumC_nonneg _ prim fac q₀ r)
    _ = ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2), C.E2 C.LNBt C.LNBt
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ r) :=
        C.E2_sum _ _ _ (fun r c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSumC prim fac q₀ r)
    _ ≤ _ := Finset.sum_le_sum fun r _ => by
        have := hroot r
        simp only [hL', hK0] at this
        exact this

end IntegerFactorization
