module

public import IntegerFactorization.Sec6.TrialLoopC
public import IntegerFactorization.Sec6.CapNumeric

@[expose] public section

/-!
# The timeout of the capped `AlgNode` (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "Exhausting `T_try(q)` trials or hitting any internal
proposal/coin cap has probability at most `e^{−4(ln N)²}`."

`trialOutC_fail_le`: at a node satisfying the hypotheses of Lemma 4.4(1), on its history
slices and locally good, the capped trial loop of `AlgNode` (Definition 4.5(2), PDF pp. 38–39)
returns `FAIL` with probability `≤ e^{−4(ln N)²}`. The capped loop's `FAIL` is
`≤ T_try(q) δ + Pr_C[skip]^{T_try(q)}` (`TrialLE.trialLoopC_fail_le`), with `δ` the caps' share of
one trial (`nodeTrialC_trialLE`): the draw's timeout (`boxDrawC_none_le`, with the per-proposal
acceptance `≥ 1/825` of Lemma 3.6(2), `lemma_3_6_2`) and the coin's `2^{−T_el}`; and
`Pr_C[skip] ≤ Pr[skip]` of the exact trial, which is `≤ 1 − (L_N(1/3,2.04)/2)/⌈E_q²/(31q)⌉`
(`nodeTrial_prob_skip_le`, "each trial accepts with probability at least
`μ_node(q)/(2|Λ_{q,r_q} ∩ B_q|)`"). The exhausted trials take `e^{−4(ln N)²}/2`
(`timeout_half`: `T_try(q) ≥ 8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(2.00 Λ̂_{1/3})` and
`exp(2.00 Λ̂_{1/3}) ≤ L_N(1/3, 2.04)`), the caps the other `e^{−4(ln N)²}/2` (`capTerm_le`).
-/

namespace IntegerFactorization

open Real MeasureTheory
open scoped ENNReal

/-- The exhausted trials: `s₀^{T_try(q)} ≤ e^{−4(ln N)²}/2` from the per-trial skip bound
`s₀ ≤ 1 − (L_N(1/3,2.04)/2)/K`, `K = ⌈E_q²/(31q)⌉` (`timeout_core` with `2(ln N)²`). -/
theorem timeout_half {P : Params} (hP : P.Spec) (hL : LargeN P.N) (q : ℕ)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) {κ κ' s₀ : ℝ} (hκT : κ' = 2 ∨ κ' = 2.75)
    (hκ0 : 0 ≤ κ') (hκκ : κ' ≤ κ) (hκ : κ' ≤ (κ - κ') * 10 ^ 4)
    (hK : 0 < (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ)) (hs0 : 0 ≤ s₀)
    (hsk : s₀ ≤ 1 - L13 (P.N : ℝ) κ / 2 / (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ)) :
    s₀ ^ P.Ttry q κ' ≤ exp (-4 * log (P.N : ℝ) ^ 2) / 2 := by
  have hΛ : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hle : κ' * (P.Λ13h : ℝ) ≤ κ * Lambda13 (P.N : ℝ) := by
    have h1 : (P.Λ13h : ℝ) ≤ Lambda13 (P.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.Λ13h_near).2]
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0
    have h3 : (κ - κ') * 10 ^ 4 ≤ (κ - κ') * Lambda13 (P.N : ℝ) :=
      mul_le_mul_of_nonneg_left hΛ (by linarith)
    linarith
  have hE : exp (κ' * (P.Λ13h : ℝ)) ≤ L13 (P.N : ℝ) κ := exp_le_exp.2 hle
  have hy4 : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  have hx : 2 * log (P.N : ℝ) ^ 2 ≤ ((P.L1h : ℝ) + 1) ^ 3 := by
    have h1 := (abs_le.1 hP.L1h_near).1
    have h3 : log (P.N : ℝ) ≤ (P.L1h : ℝ) + 1 := by linarith
    have h4 : log (P.N : ℝ) ^ 3 ≤ ((P.L1h : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by linarith) h3 3
    have h5 : 2 * log (P.N : ℝ) ^ 2 ≤ log (P.N : ℝ) * log (P.N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h6 : log (P.N : ℝ) * log (P.N : ℝ) ^ 2 = log (P.N : ℝ) ^ 3 := by ring
    linarith
  have hW := ((hP.Ttry_win q hBq hqQ κ' hκT).1 : P.TtryLo q κ' ≤ P.Ttry q κ')
  have hLo : (8 * ((P.L1h : ℝ) + 1) ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) /
      exp (κ' * P.Λ13h)) ≤ (P.TtryLo q κ' : ℝ) := Nat.le_ceil _
  have h := timeout_core (T := P.Ttry q κ') hK (exp_pos _) hE hx
    (by positivity) (hLo.trans (by exact_mod_cast hW)) hs0 hsk
  refine h.trans ?_
  have h2 : (2 : ℝ) ≤ exp (4 * log (P.N : ℝ) ^ 2) := by
    have := Real.add_one_le_exp (4 * log (P.N : ℝ) ^ 2)
    have : 0 ≤ log (P.N : ℝ) ^ 2 := sq_nonneg _
    have : 1 ≤ log (P.N : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  rw [le_div_iff₀ (by norm_num)]
  calc exp (-4 * (2 * log (P.N : ℝ) ^ 2)) * 2
      ≤ exp (-4 * (2 * log (P.N : ℝ) ^ 2)) * exp (4 * log (P.N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (-4 * log (P.N : ℝ) ^ 2) := by rw [← exp_add]; ring_nf

/-- The ancestor values of a node satisfying the hypotheses of Lemma 4.4(1) are positive
(`1 ≤ y*_{t,S}`, `1 ≤ y*_{t,O}`). -/
theorem TNode.hpos_of_nodeHyp {C : PolyCtx} {v : TNode} {pp jj : Fin v.H.length → ℕ}
    (hD : C.NodeHyp (v.toND C.P pp jj)) : ∀ e ∈ v.H, 0 < e.2.1 ∧ 0 < e.2.2 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨-, -, -, -, -, hS, -, hO, -, -⟩ := hD.2.2.2.2.2.2.2.1 ⟨i, hi⟩
  simp only [TNode.toND, Fin.getElem_fin] at hS hO
  rcases hι : v.ι with _ | _ <;> rw [hι] at hS hO <;>
    simp only [Side.other, DescCtx.hy] at hS hO <;> constructor <;> omega

/-- **Timeout of the capped `AlgNode`** (PDF p. 40; see the module docstring). -/
theorem trialOutC_fail_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, (DescCtx.mk C c c').LocGood v →
      L13 P.N 2.04 ≤ C.μnode ((DescCtx.mk C c c').nd v) →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
        ((DescCtx.mk C c c').trialOutC prim fac v).outProb (· = .fail) ≤
          ENNReal.ofReal (exp (-4 * log P.N ^ 2)) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  obtain ⟨C362, h362⟩ := lemma_3_6_2.1
  refine (((nodeTrial_prob_skip_le).and hLN).and h362).mono fun P hP ⟨⟨hsk, hL⟩, h36⟩ => ?_
  intro C hCP hHyp hg v hv c hc c' hc' hLG hμ prim _ fac hfac hfacOk
  obtain ⟨hne, hKpos, -, hs⟩ := hsk C hCP hHyp hg v hv c hc c' hc' hLG hμ
  subst hCP
  set X := DescCtx.mk C c c' with hX
  obtain ⟨⟨pp, jj, hD⟩, -, -⟩ := hv
  have hH := TNode.hpos_of_nodeHyp hD
  obtain ⟨-, hqp, hqb, -, hrq, hns, -⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hq : v.q.Prime := hqp
  have hy4 : (10 : ℝ) ^ 4 ≤ log (C.P.N : ℝ) := hL.logN
  have hT : 1 ≤ C.P.Tel := Params.one_le_Tel hP (by linarith)
  have hN : 1 < C.P.N := by
    by_contra h
    have h1 : (C.P.N : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
    have : log (C.P.N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  have hsN : (C.P.sqrtHalf : ℤ) < C.N := by
    have : C.P.sqrtHalf < C.P.N :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sqrt_lt_self hN)
    exact_mod_cast this
  have hb := (lemma_3_6_2.2.1 v.q v.rq hq.pos).1
  have htr := X.nodeTrialC_trialLE (prim := prim) hP hL hfac hfacOk hT hN hsN v.ι
    (C.P.bucket v.q) hq (hqQ.trans Params.Q0_le_N) v.H hH hb hne
  have hacc := (h36 v.q v.rq hq hBq hqQ hrq hns).2.2.2 X prim rfl _ _ hb
  have hbox := X.boxDrawC_none_le prim hT _ _ hacc
  have hcap := capTerm_le hP hL hBq hqQ (κ := 2) (Or.inl rfl)
  have hTv := X.valid_nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H
  have hsd0 := Dist.prob_nonneg hTv.1 (fun o => o = TrialStep.skip)
  have hhalf := timeout_half hP hL v.q hBq hqQ (κ' := 2) (Or.inl rfl) (by norm_num)
    (by norm_num) (by norm_num) hKpos hsd0 hs
  unfold DescCtx.trialOutC
  refine (TrialLE.trialLoopC_fail_le htr.meas htr.fail_le _).trans ?_
  have e : ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2)) =
      ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2) / 2) +
        ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2) / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  rw [e]
  refine add_le_add ((mul_le_mul' le_rfl (add_le_add hbox le_rfl)).trans hcap) ?_
  calc _ ≤ ENNReal.ofReal ((X.nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H).prob
          (fun o => o = TrialStep.skip)) ^ C.P.Ttry v.q 2 := pow_le_pow_left₀ zero_le htr.skip_le _
    _ = ENNReal.ofReal ((X.nodeTrial v.ι (C.P.bucket v.q) v.q v.rq v.H).prob
          (fun o => o = TrialStep.skip) ^ C.P.Ttry v.q 2) := (ENNReal.ofReal_pow hsd0 _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hhalf
