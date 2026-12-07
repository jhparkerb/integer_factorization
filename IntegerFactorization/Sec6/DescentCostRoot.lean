module

public import IntegerFactorization.Sec6.DescentCostTree

@[expose] public section

/-!
# The counted cost of `DescentTree(q₀)` (Definition 4.5(1), PDF p. 38; PDF pp. 40, 47, 49)

The root step: `⌊½√N⌋`, `r_{q₀}^{rat} = g₀ g₁⁻¹ mod q₀`, non-skewness, `E_{q₀}` and `T_try(q₀)`,
the sampler's setup, at most `T_try(q₀)` root trials, `FactorPos(n′_alg)`, and the children of
`n_alg`, each an `AlgNode` of potential `≤ ⌊(J − 2)/2⌋` ("root children lie in
`⊔_{j₁=2}^{J−1} I_{j₁}`", PDF p. 40).
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

open _root_.IntegerFactorization.Comp Primitives

variable {X : DescCtx} {prim : Primitives} {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

variable (X) in
/-- What a successful `DescentTree(q₀)` returns, on every coin sequence: at most
`⌊log₂ N⌋ · nodeCnt ⌊log₂ N⌋ ⌊(J − 2)/2⌋` visited nodes, each `NodeOutRangeOK`; the root pair
`a₀ ∈ [1, Q₀]²` primitive; `n_rat ∈ [1, ⌊½√N⌋]` with its factorization; the factorizations of
`n_alg`, `n′_alg ∈ [1, N]`. -/
def RootTree (t : TreeOut) : Prop :=
  t.nodes.length ≤ Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) ∧
    (∀ nd ∈ t.nodes, X.NodeOutRangeOK nd) ∧
    (1 ≤ t.a0.1 ∧ t.a0.1 ≤ X.C.P.Q0 ∧ 1 ≤ t.a0.2 ∧ t.a0.2 ≤ X.C.P.Q0) ∧
    Int.gcd t.a0.1 t.a0.2 = 1 ∧ (1 ≤ t.nrat ∧ t.nrat ≤ (X.C.P.sqrtHalf : ℤ)) ∧
    t.facRat = facList t.nrat.toNat ∧ (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ t.facAlg = facList m) ∧
    ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ t.facAlg' = facList m

variable (X prim) in
/-- `DescentTree(q₀)` after its setup (Definition 4.5(1)): the root trials, `FactorPos(n′_alg)`,
the children of `n_alg`. -/
noncomputable def rootPostC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (q₀ : ℕ) (E : ℤ)
    (bd : BoxData) (Tt : ℕ) : Comp (DOut TreeOut) :=
  Comp.bindDC (Comp.trialLoopC (X.rootTrialC prim fac s q₀ E bd) Tt) fun acc =>
    factorPosC fac acc.2.1.2 >>=ᶜ fun fa' =>
    Comp.bindDC (X.kidsC prim (X.C.P.Y 2) (X.cds .one) acc.1.1 acc.2.2.2 fun p r =>
        X.algNodeC prim fac s X.C.P.J .one p r [(acc.1.1, acc.2.1.1, acc.2.1.2)] 1) fun rs =>
    Comp.pure (.ok ⟨acc.1.1, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩)

theorem Sz.bits_rootAcc (hS : X.Sz prim B V) (hX : X.Num) {q : ℕ} (hq : X.C.P.B < q)
    (hqQ : q ≤ X.C.P.Q0) {a : RootAccTuple} (h : X.RootAccOK (X.C.P.sqrtHalf : ℤ) q a) :
    Sized.bits a ≤ 3 * V := by
  obtain ⟨⟨t1, t2, t3, t4⟩, -, -, -, -, ⟨c1, c2⟩, ⟨o1, o2⟩, ⟨p1, p2⟩, hfr, hfa⟩ := h
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hsp := hS.unit.space
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have e1 := bits_int_le (hS.int_lt_of_le_N (show a.1.1.1.natAbs ≤ X.C.N by omega))
  have e2 := bits_int_le (hS.int_lt_of_le_N (show a.1.1.2.natAbs ≤ X.C.N by omega))
  have e3 := bits_int_le (hS.int_lt_of_le_N (show a.1.2.natAbs ≤ X.C.N by omega))
  have e4 := bits_int_le (hS.int_lt_of_le_N (show a.2.1.1.natAbs ≤ X.C.N by omega))
  have e5 := bits_int_le (hS.int_lt_of_le_N (show a.2.1.2.natAbs ≤ X.C.N by omega))
  have e6 := hS.bits_facList (m := a.1.2.toNat) (by omega) (by omega)
  have e7 := hS.bits_facList (m := a.2.1.1.toNat) (by omega) (by omega)
  rw [← hfr] at e6; rw [← hfa] at e7
  show (Sized.bits a.1.1.1 + Sized.bits a.1.1.2 + Sized.bits a.1.2) +
    ((Sized.bits a.2.1.1 + Sized.bits a.2.1.2) + (Sized.bits a.2.2.1 + Sized.bits a.2.2.2)) ≤ 3 * V
  omega

theorem kids_a_le (l L x : ℕ) (e : l * x ≤ L * x) : l * x + 0 ≤ L * x - 0 := by omega

theorem kids_k_le (l L x : ℕ) (e : l * x ≤ L * x) : l * x + 0 ≤ 1 + L * x - 1 := by omega

theorem kids_n_le (l L NC F : ℕ) (e : l * NC ≤ L * NC) :
    max (4 * (l * NC) + 2 + (F + 4 * NC + 11)) (4 * (l * NC) + 2 + 0) ≤
      8 * (L * NC) + 4 * NC + F + 20 - 1 := by omega

theorem max_pad_le (x u : ℕ) : max (4 + (35 + u)) (4 + (x + 20)) ≤ x + 60 + u := by omega

theorem cst_rootPostC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → X.C.P.Ttry q 2 ≤ Tm) {q₀ : ℕ}
    (hq : X.C.P.B < q₀) (hqQ : q₀ ≤ X.C.P.Q0) {bd : BoxData} (hbd : BoxDataBounded X.C.N bd)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) (Tt : ℕ) :
    (X.rootPostC prim fac (X.C.P.sqrtHalf : ℤ) q₀ (X.C.P.Efun q₀) bd Tt).Cst V S₂ T
      (Tt * (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C (lg X.C.N)) +
        Nat.log 2 X.C.N *
        (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) * X.nodeU prim Tm + 6))
      (Tt * 2 + (1 + Nat.log 2 X.C.N * (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) *
        X.nodeK Tm)))
      (8 * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)) +
        4 * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) +
        ((X.C.P.J - 2) / 2 + 1) * X.nodeFr prim +
          60 + Tuned.unitSpace prim.C (lg X.C.N))
      (fun o => ∀ t, o = .ok t → X.RootTree t) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q₀ hq hqQ
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hJ4 := hX.four_le_J
  set L := Nat.log 2 X.C.N with hLdef
  set NC := nodeCnt L ((X.C.P.J - 2) / 2) with hNC
  -- the trials
  have hst : ∀ s, TrialInv X.C.N (X.RootAccOK (X.C.P.sqrtHalf : ℤ) q₀) s →
      Sized.bits s ≤ 4 * V := by
    intro s hs
    rcases s with _ | _ | g | a
    · show 1 ≤ 4 * V; omega
    · show 1 ≤ 4 * V; omega
    · have := bits_nat_le (hS.nat_lt_B (hs.2 g rfl).le)
      show 1 + Sized.bits g ≤ 4 * V; omega
    · have := hS.bits_rootAcc hX hq hqQ (hs.1 a rfl)
      show 1 + Sized.bits a ≤ 4 * V; omega
  have hTL := cst_trialLoopC (V := V) (S₂ := S₂) (T := T) Tt _ trialInv_skip hst
    (X.cst_rootTrialC hS hX hD hT hfac hq hqQ hbd hK₁ hK₂)
  have hbo : ∀ o, (∃ s, TrialInv X.C.N (X.RootAccOK (X.C.P.sqrtHalf : ℤ) q₀) s ∧
      o = s.toDOut) → Sized.bits o ≤ 4 * V := by
    rintro o ⟨s, hs, rfl⟩
    rcases s with _ | _ | g | a
    · show 1 ≤ 4 * V; omega
    · show 1 ≤ 4 * V; omega
    · have := bits_nat_le (hS.nat_lt_B (hs.2 g rfl).le)
      show 1 + Sized.bits g ≤ 4 * V; omega
    · have := hS.bits_rootAcc hX hq hqQ (hs.1 a rfl)
      show 1 + Sized.bits a ≤ 4 * V; omega
  unfold rootPostC
  refine (hTL.bindDC (m := 4) (a₂ := L * (NC * X.nodeU prim Tm + 6))
    (k₂ := 1 + L * (NC * X.nodeK Tm))
    (n₂ := 8 * (L * NC) + 4 * NC + ((X.C.P.J - 2) / 2 + 1) * X.nodeFr prim + 20)
    (R := fun o => ∀ t, o = .ok t → X.RootTree t) hbo (fun _ t ht => by cases ht)
    (fun g _ t ht => by cases ht) (fun acc hacc => ?_)).mono le_rfl le_rfl (max_pad_le _ _)
    fun _ h => h
  obtain ⟨s', hs', hacc'⟩ := hacc
  have hacc : X.RootAccOK (X.C.P.sqrtHalf : ℤ) q₀ acc := by
    rcases s' with _ | _ | g' | a <;> simp only [TrialStep.toDOut, reduceCtorEq] at hacc'
    cases hacc'; exact hs'.1 _ rfl
  have hacc2 := hacc
  obtain ⟨⟨t1, t2, t3, t4⟩, hg, -, hna, hna', ⟨c1, c2⟩, ⟨o1, o2⟩, ⟨p1, p2⟩, hfr, hfa⟩ := hacc2
  have hwB : acc.1.1 ∈ X.C.P.Bq q₀ := (mem_Bq_iff X.C.P q₀ _).2 ⟨t1, t2, t3, t4⟩
  -- `FactorPos(n′_alg)`
  have hna'10 : RgOK X.C.N Rg (((acc.2.1.2 : ℤ) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)) :=
    hT.mono fun hT => by rw [hna']; exact hT.f_le q₀ hq hqQ acc.1.1 hwB .two
  have hfp := cst_factorPosC (V := V) hfac p1 hna'10 (by unfold Params.sqrtHalf at p2; exact p2)
  refine hfp.bind_sub (m := 1)
    (fun fd hfd => by rw [hfd]; exact hS.bits_facList (by omega) (by omega))
    (fun fa' hfa' => ?_) (by omega) (by omega) (by omega) (by omega)
  -- the children of `n_alg`
  have hY2 : X.C.P.Y 2 = X.C.P.ycap 0 := by
    unfold Params.ycap; rw [show min (0 + 2) X.C.P.J = 2 by omega]
  have hH0 : X.HOK [(acc.1.1, acc.2.1.1, acc.2.1.2)] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    show (0 ≤ acc.1.1.1 ∧ acc.1.1.1 ≤ X.C.P.Q0 ∧ 0 ≤ acc.1.1.2 ∧ acc.1.1.2 ≤ X.C.P.Q0) ∧
      acc.2.1.1.natAbs ≤ X.C.N ^ 2 ∧ acc.2.1.2.natAbs ≤ X.C.N ^ 2
    have hNN : X.C.N ≤ X.C.N ^ 2 := Nat.le_self_pow (by norm_num) _
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
  have hTm' := hTm
  have hcall : ∀ p r, X.C.P.B < p → p ≤ X.C.P.Y 2 → r < p →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) X.C.P.J .one p r
        [(acc.1.1, acc.2.1.1, acc.2.1.2)] 1).Cst V S₂ T (NC * X.nodeU prim Tm) (NC * X.nodeK Tm)
        (((X.C.P.J - 2) / 2 + 1) * X.nodeFr prim) (Res X.C.N NC X.NodeOutRangeOK) := by
    intro p r h1 h2 h3
    obtain ⟨j', hj'2, hj'J, hj'b⟩ := hX.ladder 0 p (by omega) h1 (hY2 ▸ h2)
    have hpQ : p ≤ X.C.P.Q0 := (hY2 ▸ h2).trans (hX.ycap_le _)
    have hpot : X.pot p ≤ (X.C.P.J - 2) / 2 := by
      unfold pot; rw [hX.bucket_eq j' p hj'J hj'b]; omega
    exact (cst_algNodeC hS hX hD hT hfac Tm hTm X.C.P.J .one p r _ 1 h1 hpQ ⟨j', hj'J, hj'b⟩ h3
      hH0 (by simp only [List.length_singleton]; omega) (Or.inl rfl)).mono
      (Nat.mul_le_mul_right _ (nodeCnt_mono _ hpot))
      (Nat.mul_le_mul_right _ (nodeCnt_mono _ hpot)) (Nat.mul_le_mul_right _ (by omega))
      fun o ho => ho.mono (nodeCnt_mono _ hpot)
  have hlen : acc.2.2.2.length ≤ L := by
    rw [hfa]
    have := children_len_le (N := X.C.N) (a := acc.2.1.1.toNat) (b := 1) (by omega) le_rfl
      (by simp; omega)
    simpa [facList_one] using this
  have hent : ∀ pe ∈ acc.2.2.2, pe.1 ≤ X.C.N := fun pe hpe => by
    rw [hfa] at hpe; exact (mem_facList_exp_lt (by omega) (by omega) hpe).2
  have hk := cst_kidsC hS hX (y := X.C.P.Y 2) (cds_natAbs_le hX hD .one)
    (show acc.1.1.1.natAbs ≤ X.C.N by omega) (show acc.1.1.2.natAbs ≤ X.C.N by omega)
    acc.2.2.2 hent (fun x hx => hS.bits_node hX hx) hcall
  set l := acc.2.2.2.length
  have e1 : l * (NC * X.nodeU prim Tm + 6) ≤ L * (NC * X.nodeU prim Tm + 6) :=
    Nat.mul_le_mul_right _ hlen
  have e2 : l * (NC * X.nodeK Tm) ≤ L * (NC * X.nodeK Tm) := Nat.mul_le_mul_right _ hlen
  have e3 : l * NC ≤ L * NC := Nat.mul_le_mul_right _ hlen
  refine (hk.bindDC (m := 4 * (l * NC) + 2) (a₂ := 0) (k₂ := 0) (n₂ := 0)
    (R := fun o => ∀ t, o = .ok t → X.RootTree t)
    (fun o ho => hS.bits_res (fun x hx => hS.bits_node hX hx) ho) (fun _ t ht => by cases ht)
    (fun g _ t ht => by cases ht) (fun rs hrs => ?_)).mono (kids_a_le _ _ _ e1) (kids_k_le _ _ _ e2)
    (kids_n_le _ _ _ _ e3)
    fun _ h => h
  refine cst_pure (V := V) (S₂ := S₂) (T := T) fun t ht => ?_
  cases ht
  obtain ⟨r1, r2⟩ := hrs.1 rs rfl
  show X.RootTree ⟨acc.1.1, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩
  unfold RootTree
  dsimp only
  exact ⟨r1.trans e3, r2, ⟨by omega, by omega, by omega, by omega⟩, hg, ⟨c1, c2⟩, hfr,
    ⟨_, by omega, by omega, hfa⟩, ⟨_, by omega, by omega, hfa'⟩⟩

/-- `⌊½√N⌋` (`sqrtHalfC`: `fsqrtC`, one division). -/
theorem cst_sqrtHalfC (hS : X.Sz prim B V) :
    (X.sqrtHalfC prim).Cst V S₂ T (3 * lg X.C.N + 3) 0 5 (· = (X.C.P.sqrtHalf : ℤ)) := by
  refine Cst.of_allOut (Comp.allOut_of_out (X.out_sqrtHalfC prim)) ?_
  have h := hS.unit
  have hsp := h.space
  have hlgB : 2 * lg X.C.N + 2 ≤ B := by
    have := hS.lgN_le; have := one_le_lg X.C.N; nlinarith
  have hN : ((X.C.N : ℕ) : ℤ).natAbs < 2 ^ lg X.C.N := by simpa using lt_two_pow_lg X.C.N
  unfold sqrtHalfC
  have hsq : ((Nat.sqrt (X.C.N : ℤ).toNat : ℕ) : ℤ).natAbs < 2 ^ B := by
    simp only [Int.toNat_natCast, Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.sqrt_le_self _) (hS.nat_lt_B le_rfl)
  have h2 : (2 : ℤ).natAbs < 2 ^ B := by
    show 2 < 2 ^ B
    exact lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num)
      (by omega))
  refine (prim.cst_fsqrtC h _ hN hlgB).bind_det_sub (m := 1) (h.bits_int hsq) ?_ (by omega)
    (by omega) (by omega)
  refine (prim.cst_divC h hsq h2).bind_det_sub (m := 1) (prim.bits_divmod h hsq h2)
    (cst_pure_any trivial) (by omega) (by omega) (by omega)

variable (X prim) in
/-- The count of one `DescentTree(q₀)` (units `V`). -/
noncomputable def descA (Tm : ℕ) : ℕ :=
  EqTtry.unitTime prim.C (lg X.C.N) + 15 * lg X.C.N + 42 +
    Tm * (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C (lg X.C.N)) +
    Nat.log 2 X.C.N * (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) * X.nodeU prim Tm + 6)

variable (X) in
/-- The `Factor` calls of one `DescentTree(q₀)`. -/
noncomputable def descK (Tm : ℕ) : ℕ :=
  Tm * 2 + (1 + Nat.log 2 X.C.N * (nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) * X.nodeK Tm))

variable (X prim) in
/-- The space of one `DescentTree(q₀)` (units `V`, besides one `Factor` call). -/
noncomputable def descN : ℕ :=
  8 * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)) +
    4 * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) +
    ((X.C.P.J - 2) / 2 + 1) * X.nodeFr prim + 80 + Tuned.unitSpace prim.C (lg X.C.N)

/-- Closes the unit-count inequalities of `cst_descentTreeC`. -/
local macro "cnt_arith" : tactic =>
  `(tactic| first | omega | (simp only [DescCtx.descA, DescCtx.descN, DescCtx.descK]; omega))

/-- **The counted cost of `DescentTree(q₀)`** (Lemma 4.6(1); PDF pp. 40, 47, 49). -/
theorem cst_descentTreeC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) → X.C.P.Ttry q κ ≤ Tm)
    {q₀ : ℕ} (hq : X.C.P.B < q₀) (hqQ : q₀ ≤ X.C.P.Q0) :
    (X.descentTreeC prim fac q₀).Cst V S₂ T (X.descA prim Tm) (X.descK Tm) (DescCtx.descN X prim)
      (fun o => ∀ t, o = .ok t → X.RootTree t) := by
  have hfr1 : EqTtry.unitSpace prim.C (lg X.C.N) ≤ X.nodeFr prim := by unfold nodeFr; omega
  have hfr2 : X.nodeFr prim ≤ ((X.C.P.J - 2) / 2 + 1) * X.nodeFr prim :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hQ4 := hX.Q0_le
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q₀ hq hqQ
  have hlg1 := one_le_lg X.C.N
  have hlgB : 4 * lg X.C.N + 8 ≤ B := by have := hS.lgN_le; nlinarith
  have hEB : (prim.C + 1) * lg X.C.N ≤ B := by
    have := hS.big
    have : lg X.C.N ≤ 16 * lg X.C.N ^ 2 := by nlinarith
    nlinarith
  have lL := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
    (show x.natAbs < 2 ^ lg X.C.N from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
  have hg₀ : X.C.g₀ ≤ X.C.N := hD.1.1
  have hg₁ : X.C.g₁ ≤ X.C.N := hD.1.2
  have hq0 : 0 < q₀ := by have := hX.B_ge; omega
  have hTt : X.C.P.Ttry q₀ 2.75 ≤ Tm := hTm q₀ hq hqQ 2.75 (Or.inr rfl)
  have hTtN : X.C.P.Ttry q₀ 2.75 ≤ X.C.N := by
    have h1 := hX.Ttry_le q₀ hq hqQ 2.75 (Or.inr rfl)
    exact_mod_cast h1.trans hX.L13_le
  unfold descentTreeC
  refine (cst_sqrtHalfC hS).bind_det_sub (m := 1)
    (h.bits_int (hS.int_lt_of_le_N (by
      have : X.C.P.sqrtHalf ≤ X.C.N := (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
      simpa using this))) ?_ (by cnt_arith) (by cnt_arith)
    (by cnt_arith)
  refine (cst_resC prim h hlg1 hEB hq0 (lL _ (by simpa using hg₀)) (lL _ (by simpa using hg₁))
    (lt_of_le_of_lt (by omega) (lt_two_pow_lg X.C.N))).bind_sub (m := 1)
    (fun r hr => bits_nat_le (hS.nat_lt_B (by omega)) |>.trans (by omega)) (fun rr hrr => ?_)
    (by cnt_arith) (by simp) (by cnt_arith) (by cnt_arith)
  obtain ⟨v11, v12, v21, v22⟩ := lg_entries_le prim hrr
  set v := lagrangeGauss ((q₀ : ℤ), 0) ((rr : ℤ), 1) with hv
  have n11 : v.1.1.natAbs ≤ X.C.N := by omega
  have n12 : v.1.2.natAbs ≤ X.C.N := by omega
  have n21 : v.2.1.natAbs ≤ X.C.N := by omega
  have n22 : v.2.2.natAbs ≤ X.C.N := by omega
  have hvb' : Sized.bits v ≤ 4 * (B + 1) := by
    have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
    have := bits_int_le (l v.1.1 n11)
    have := bits_int_le (l v.1.2 n12)
    have := bits_int_le (l v.2.1 n21)
    have := bits_int_le (l v.2.2 n22)
    show (Sized.bits v.1.1 + Sized.bits v.1.2) + (Sized.bits v.2.1 + Sized.bits v.2.2) ≤ _
    omega
  -- the test, at the cost of Lemma 3.6(2)
  obtain ⟨bns, -, hdet⟩ := (lemma_3_6_2.2.1 q₀ rr hq0).2 X prim
  have hrN : q₀ ≤ X.C.N := by omega
  refine (DetB.cst (V := V) (S₂ := S₂) (T := T) (X.ok_nonSkewC prim _ _).1
    ⟨fun ω => (hdet ω).1, fun ω => ((hdet ω).2 hrr hrN).1, fun ω => ((hdet ω).2 hrr hrN).2⟩
    (a := 1) (n := 1) (by have := hS.ns; omega) (by have := hS.nonSkewSpace_le; omega)).bind_det_sub
    (m := 1)
    (by show 1 + Sized.bits v ≤ 1 * V; omega) ?_ (by cnt_arith) (by cnt_arith)
    (by cnt_arith)
  refine cst_ite (fun _ => ?_) fun _ => cst_pure_any fun t ht => by cases ht
  refine (cst_eqTtryC_root hS hX q₀ hq0.ne' (by omega) (by omega) hTtN).bind_det_sub (m := 1)
    (by
      have := bits_nat_le (hS.nat_lt_B (show X.C.P.Efun q₀ ≤ X.C.N by omega))
      have := bits_nat_le (hS.nat_lt_B hTtN)
      show Sized.bits (X.C.P.Efun q₀) + Sized.bits (X.C.P.Ttry q₀ 2.75) ≤ 1 * V; omega) ?_
    (by cnt_arith) (by cnt_arith) (by cnt_arith)
  have hEk : ((X.C.P.Efun q₀ : ℕ) : ℤ).natAbs < 2 ^ lg X.C.N := lL _ (by simp; omega)
  have hk1 := kVal_le (E := ((X.C.P.Efun q₀ : ℕ) : ℤ)) (by positivity) v.1
  have hk2 := kVal_le (E := ((X.C.P.Efun q₀ : ℕ) : ℤ)) (by positivity) v.2
  have hk0 := kVal_nonneg ((X.C.P.Efun q₀ : ℕ) : ℤ) v.1
  have hk0' := kVal_nonneg ((X.C.P.Efun q₀ : ℕ) : ℤ) v.2
  have hN2 : 2 ≤ X.C.N := by have := hX.two_B_le; have := hX.B_ge; omega
  have hkB : ∀ k : ℤ, 0 ≤ k → k ≤ 2 * ((X.C.P.Efun q₀ : ℕ) : ℤ) → 2 * k.natAbs + 2 < 2 ^ B :=
    fun k h0 h1 => hS.lt_of_le_pow (k := 2) (by
      have : X.C.N + 1 ≤ X.C.N ^ 2 := by
        rw [sq]; exact le_trans (by omega) (Nat.mul_le_mul_right _ hN2)
      omega) (by omega)
  refine (cst_boxSetupC prim h hlgB hEk (lL _ (by omega)) (lL _ (by omega)) (lL _ (by omega))
    (lL _ (by omega)) (hkB _ hk0 hk1) (hkB _ hk0' hk2)).bind_det_sub (m := 1)
    (by
      have := bits_int_le (show (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.1).natAbs < 2 ^ B by
        have := hkB _ hk0 hk1; omega)
      have := bits_int_le (show (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.2).natAbs < 2 ^ B by
        have := hkB _ hk0' hk2; omega)
      show Sized.bits v + (Sized.bits (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.1) +
        Sized.bits (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.2)) ≤ 1 * V
      omega) ?_ (by cnt_arith) (by cnt_arith) (by cnt_arith)
  have hK1 : 2 * (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.1).toNat + 1 ≤ X.C.N := by omega
  have hK2 : 2 * (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.2).toNat + 1 ≤ X.C.N := by omega
  have hr := X.cst_rootPostC hS hX hD hT hfac Tm (fun q h1 h2 => hTm q h1 h2 2 (Or.inl rfl))
    hq hqQ (bd := (v, (kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.1, kVal ((X.C.P.Efun q₀ : ℕ) : ℤ) v.2)))
    ⟨n11, n12, n21, n22, hk0, hk0'⟩ hK1 hK2 (X.C.P.Ttry q₀ 2.75)
  have hTA : X.C.P.Ttry q₀ 2.75 *
      (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C (lg X.C.N)) ≤
      Tm * (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C (lg X.C.N)) :=
    Nat.mul_le_mul_right _ hTt
  exact hr.mono (by cnt_arith) (by cnt_arith) (by cnt_arith)
    fun _ h => h

end DescCtx

end IntegerFactorization
