import IntegerFactorization.Sec6.DescentLawRec
import IntegerFactorization.Sec6.DescentLawNum
import IntegerFactorization.Sec6.DescentLawUtil
import IntegerFactorization.Sec6.DescentLawLink
import IntegerFactorization.Sec6.Machine

/-!
# The program laws of `DescentTree` and `AlgNode` (program-semantics work, Sec. 6)

Skeleton of the program side of `descentP_lawSpec` (Sec6/ProgLaw.lean). The program `descentS`
realizes the *capped* descent law `DescCtx.descentTreeCap` (Sec6/DescentLawCap.lean) with the
timeouts `Caps.prog pp N` of its actual draws; `descentTreeCap_close` (Sec6/DescentLawRec.lean)
bounds the distance to the exact law.

Every sub-lemma below is true as stated (checked against `Sec6/FactorProgramProcs.lean` and the
leaf specifications `Sec6/LeafSpecs.lean`, `lemma_3_6_2_alg`, `lemma_3_5_1_eval`). The proofs are
the `LawSpec` calculus of `Model/ProbHoare.lean` on the frames of `descentS`/`algNodeS`, with
the leaf calls transferred by `Sec6/DescentLawLink.lean`.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The timeout probabilities of the capped draws of `factorProgram pp` at size `N`:
* `box q rq = (1 - s)^{pcap}`, `s` the acceptance probability of one proposal of the leaf
  `boxProp`, `pcap = ⌈10⁴(L̂₁+1)³⌉` (`drawS`);
* `bern den = (1 - den/2^{⌈log₂ den⌉})^{dcap}`, `dcap = ⌈10(L̂₁+1)²⌉` (procedures `unif`, `bern`:
  one attempt draws `⌈log₂ den⌉` coins and accepts below `den`). -/
noncomputable def Caps.prog (pp : ParamProgs) (N : ℕ) : Caps where
  box q rq := (1 - ((FP.stdLib pp).boxProp.probFr
      ⟨[(q : ℤ), (rq : ℤ), ((pp.toParams N).Efun q : ℤ)], []⟩ {o | o ≠ []}).toReal) ^
      ⌈10 ^ 4 * (((pp.toParams N).L1h : ℝ) + 1) ^ 3⌉₊
  bern den := (1 - (den : ℝ) / 2 ^ Nat.size (den - 1)) ^
      ⌈10 * (((pp.toParams N).L1h : ℝ) + 1) ^ 2⌉₊
  Tn q κ :=
    match (FP.stdLib pp).ttry.runFr ⟨[(N : ℤ), (q : ℤ), if κ = 2.75 then 0 else 1], []⟩
        (fun _ => false) with
    | some r => (r.out.headD 0).toNat
    | none => 0

/-- The capped Bernoulli coin of procedure `bern` on `(num, den, cap)`: `[]` on timeout, else
`[1]`/`[0]`. -/
noncomputable def bernOut (num den : ℤ) (cap : ℕ) : Dist (List ℤ) :=
  (Dist.timeout ((1 - (den.toNat : ℝ) / 2 ^ Nat.size (den.toNat - 1)) ^ cap)
    (coin ((num : ℝ) / den))).map fun o => o.elim [] fun b => [if b then 1 else 0]

/-- **Procedure `bern` (10).** A call `bern(num, den, cap)` with `den ≥ 1` realizes the capped coin
`bernOut`, copied into array `o`. (`unifS`: `Nat.size (den - 1)` coins per attempt, at most `cap`
attempts, an attempt succeeds with probability `den / 2^{nb}`; `bernS` compares with `num`.) -/
theorem bernP_lawSpec (pp : ParamProgs) (fr : Frame) (a b c o : ℕ) (hden : 1 ≤ fr.getSc b)
    (hcap : 0 ≤ fr.getSc c) :
    ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).prog.procs (.call FP.Idx.bern [a, b, c] [] [] [o]) fr
      (fun o' => o'.fr)
      ((bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat).map fun l => fr.setAr o l) T S := by
  sorry

theorem procs_factorPos (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.factorPos .skip = FP.factorPosS := by
  show (FP.table pp (FP.stdLib pp)).getD 11 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem finite_of_lt_top {S : ℝ≥0∞} (h : S < ⊤) : ∃ k : ℕ, S ≤ k := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h.ne
  exact ⟨k, hk.le⟩

/-- The law of `factorPosS` from the frame `[n]`: the factorization word of `n` if `n ≥ 2`
(through the law of `Factor` at `n`), `[]` otherwise. -/
theorem lawSpec_factorPosS (pp : ParamProgs) (n : ℤ) (hF : 2 ≤ n → FactorLawAt pp n.toNat) :
    ∃ T S : ℝ≥0∞, S < ⊤ ∧ LawSpec (factorProgram pp).prog.procs FP.factorPosS ⟨[n], []⟩
      (fun o => o.fr.getAr 0) (Dist.pure (if 2 ≤ n then FP.facWord n.toNat else [])) T S := by
  classical
  set cf : Frame := ⟨[n], []⟩ with hcf
  set fr1 : Frame := cf.setAr 0 [] with hfr1
  have hfr1sc : fr1.getSc 0 = n := by simp [hfr1, hcf, Frame.setAr, Frame.getSc, setPad]
  have h1 : LawSpec (factorProgram pp).prog.procs (.clear 0) cf (fun o => o.fr) (Dist.pure fr1)
      (cf.size + 1 : ℕ) (max cf.size fr1.size : ℕ) :=
    lawSpec_det (procs := (factorProgram pp).prog.procs) (s := .clear 0) (fr := cf)
      (fun o => o.fr) (o₀ := ⟨fr1, 0, cf.size + 1, max cf.size fr1.size⟩) (f := 1)
      (fun ω => by simp [exec, hfr1])
  have hc : evalE fr1 (.lt (.const 1) (.var 0)) ≠ 0 ↔ 2 ≤ n := by
    simp only [evalE, hfr1sc]
    split_ifs with h <;> simp <;> omega
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  have h2 : ∃ T S : ℝ≥0∞, S < ⊤ ∧ LawSpec (factorProgram pp).prog.procs
      (.ite (.lt (.const 1) (.var 0)) (FP.callA FP.Idx.factor [0] 0) .skip) fr1
      (fun o => o.fr.getAr 0) (Dist.pure (if 2 ≤ n then FP.facWord n.toNat else [])) T S := by
    by_cases hn : 2 ≤ n
    · obtain ⟨d, T, S, hS, hL, hAll⟩ := hF hn
      have hd : d.All fun o => o = FP.facWord n.toNat :=
        fun x hx => eq_facWord_of_encode (hAll x hx)
      have hcf' : calleeFrame fr1 [0] [] = ⟨[((n.toNat : ℕ) : ℤ)], []⟩ := by
        simp [calleeFrame, hfr1sc, Int.toNat_of_nonneg (by omega : 0 ≤ n)]
      obtain ⟨Fo, hFo⟩ := ENNReal.exists_nat_gt hS.ne
      obtain ⟨Fr, hFr⟩ := Dist.exists_all_le d fun l => (fr1.setAr 0 l).size
      have hcall := lawSpec_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.factor)
        (args := [0]) (arrArgs := []) (rets := []) (arrRets := [0]) (fr := fr1)
        (g := fun f => f.getAr 0) (ρ := fun l => fr1.setAr 0 l) (fun c => retFrame_out fr1 c 0)
        (proj := fun f => f.getAr 0) (dg := d) (Fo := Fo) (Fr := Fr)
        (by rw [hcf']; exact hL) hFo.le hFr
      have hI := lawSpec_ite hproj (c := .lt (.const 1) (.var 0))
        (s := FP.callA FP.Idx.factor [0] 0) (t := .skip) (by rw [if_pos (hc.2 hn)]; exact hcall)
      refine ⟨_, _, ?_, hI.congr_prob (Dist.valid_pure _) ?_⟩
      · exact max_lt (ENNReal.natCast_lt_top _) (max_lt (ENNReal.add_lt_top.2
          ⟨ENNReal.natCast_lt_top _, hS⟩) (ENNReal.natCast_lt_top _))
      · intro P
        have hfun : (fun b : List ℤ => (fr1.setAr 0 b).getAr 0) = fun b => b := by
          funext b; simp
        rw [hfun, Dist.map_id', if_pos hn]
        exact (Dist.prob_eq_of_all hL.valid hd P).symm
    · have hI : LawSpec (factorProgram pp).prog.procs .skip fr1 (fun o => o.fr.getAr 0)
          (Dist.pure (fr1.getAr 0)) ((fr1.size + 1 : ℕ) : ℝ≥0∞) (fr1.size : ℕ) :=
        lawSpec_det (procs := (factorProgram pp).prog.procs) (s := .skip) (fr := fr1)
          (fun o => o.fr.getAr 0) (o₀ := ⟨fr1, 0, fr1.size + 1, fr1.size⟩) (f := 1)
          (fun ω => by simp [exec])
      have hI' := lawSpec_ite hproj (c := .lt (.const 1) (.var 0))
        (s := FP.callA FP.Idx.factor [0] 0) (t := .skip) (by
          rw [if_neg (fun h => hn (hc.1 h))]; exact hI)
      have h0 : fr1.getAr 0 = [] := by simp [hfr1]
      refine ⟨_, _, ?_, hI'.congr_prob (Dist.valid_pure _) ?_⟩
      · simp [max_lt_iff, ENNReal.natCast_lt_top]
      · intro P
        rw [h0, if_neg hn]
  obtain ⟨T2, S2, hS2, hI⟩ := h2
  have hfp : FP.factorPosS = .seq (.clear 0)
      (.ite (.lt (.const 1) (.var 0)) (FP.callA FP.Idx.factor [0] 0) .skip) := rfl
  have hseq := lawSpec_seq (procs := (factorProgram pp).prog.procs) (s := .clear 0)
    (t := .ite (.lt (.const 1) (.var 0)) (FP.callA FP.Idx.factor [0] 0) .skip) (fr := cf)
    (d := Dist.pure fr1) (projf := fun a => a)
    (k := fun _ => Dist.pure (if 2 ≤ n then FP.facWord n.toNat else [])) hproj h1
    (fun a ha => by
      obtain ⟨w, hw⟩ := ha
      simp only [Dist.pure, List.mem_singleton, Prod.mk.injEq] at hw
      obtain ⟨-, rfl⟩ := hw
      exact hI)
  rw [hfp]
  refine ⟨_, _, ?_, hseq.congr_prob (Dist.valid_pure _) fun P => ?_⟩
  · exact max_lt (ENNReal.natCast_lt_top _) hS2
  · rw [Dist.prob_pure_bind]

/-- **Procedure `factorPos` (11).** `FactorPos(m)` is deterministic: the factorization word of `m`
if `m ≥ 2` (a call of `Factor`), `[]` otherwise. Takes the law of `Factor` at `m`
(`FactorLawAt`, the conclusion of `factorP_lawSpec`; supplied by the strong induction there) as a
hypothesis, which avoids an import cycle with `Sec6/ProgLaw.lean`. -/
theorem factorPosP_lawSpec (pp : ParamProgs) (_K : ℝ) (_hpp : pp.Good _K) (fr : Frame) (m o : ℕ)
    (hF : 2 ≤ fr.getSc m → FactorLawAt pp (fr.getSc m).toNat) :
    ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).prog.procs (.call FP.Idx.factorPos [m] [] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else []))) T S := by
  obtain ⟨T, S, hS, hL⟩ := lawSpec_factorPosS pp (fr.getSc m) hF
  have hcf : calleeFrame fr [m] [] = ⟨[fr.getSc m], []⟩ := by simp [calleeFrame]
  obtain ⟨Fo, hFo⟩ := finite_of_lt_top hS
  have h := lawSpec_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.factorPos)
    (args := [m]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f) (dg := Dist.pure (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat
      else [])) (Fo := Fo) (Fr := (fr.setAr o (if 2 ≤ fr.getSc m then
        FP.facWord (fr.getSc m).toNat else [])).size)
    (by rw [hcf, procs_factorPos]; exact hL) hFo (Dist.all_pure le_rfl)
  exact ⟨_, _, h⟩

/-- The output word of `AlgNode`: `[0]`, `[1, g]` or `2 ::` the node words. -/
def encodeAlgOut : DOut (List NodeRec) → List ℤ
  | .fail => [0]
  | .split g => [1, (g : ℤ)]
  | .ok rs => 2 :: rs.flatMap encodeNodeRec

/-- The start frame of a call of `AlgNode(ι, q, r_q; H)` with sign `σ` and fuel, inside the descent
rooted at `q₀`: scalars `[ι, q, r_q, σ, fuel]`, arrays `[[], descentInput, histWord H, paramWord]`
(`childCallS`). -/
noncomputable def algFrame (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side) (q rq : ℕ)
    (H : List HEntry)
    (σ : ℤ) (fuel : ℕ) : Frame :=
  ⟨[encodeSide ι, (q : ℤ), (rq : ℤ), σ, (fuel : ℤ)],
    [[], FactorProgram.descentInput C q₀ c₁ c₂, FP.histWord H, FP.paramWord C.P]⟩

/-- **`AlgNode` program law** (procedure 4), by induction on the fuel. From the call frame of a
node with `QOK q r_q`, `algNodeS` realizes `DescCtx.algNodeCap` with the program's timeouts:
the checks (`nodeChecksS`, `bucketS`), the capped trial loop (`nodeTrialS`: `drawS`, the leaves
`aalg`/`formEval`/`tuned`/`wt`, `factorPos`, and `bern`), the children loop (`nodeAcceptS`,
`childCallS`, the recursive call by the induction hypothesis). -/
theorem algNodeP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
        ∀ (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), QOK P q rq →
          ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).prog.procs
            ((factorProgram pp).prog.procs.getD FP.Idx.algNode .skip)
            (algFrame C q₀ c₁ c₂ ι q rq H σ fuel) (fun o => o.fr.getAr 0)
            (((DescCtx.mk C c₁ c₂).algNodeCap (Caps.prog pp P.N) fuel ι q rq H σ).map
              encodeAlgOut) T S := by
  sorry

/-- **`DescentTree` program law, capped form.** `descentS` (root checks, the `Ttry`-windowed root
trial loop `rootTrialS`, `rootAcceptS` with its calls of `algNodeS`) realizes
`DescCtx.descentTreeCap` with the program's timeouts, on the word `encodeDOut`. -/
theorem descentP_lawSpec_cap (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
        ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).descentP.procs
          ((factorProgram pp).descentP.procs.getD (factorProgram pp).descentP.main .skip)
          (FactorProgram.descentFrame C q₀ c₁ c₂) (fun o => o.fr.getAr 0)
          (((DescCtx.mk C c₁ c₂).descentTreeCap (Caps.prog pp P.N) q₀).map encodeDOut) T S := by
  sorry

/-! ### The caps of the program and the numeric closeness -/

/-- `(1 - s)^k ≤ exp(-s k)` for `0 ≤ s ≤ 1`. -/
theorem one_sub_pow_le_exp {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    (1 - s) ^ k ≤ exp (-(s * k)) := by
  have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s) (Real.one_sub_le_exp_neg s) k
  rwa [← Real.exp_nat_mul, show (k : ℝ) * -s = -(s * k) by ring] at this

/-- The bound for a cap with success probability `≥ s₀` and `k ≥ c` trials. -/
theorem cap_le_capDelta {s s₀ : ℝ} {k : ℕ} {L : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hs : s₀ ≤ s)
    (hk : 6 * L ^ 2 ≤ s₀ * k) : (1 - s) ^ k ≤ exp (-6 * L ^ 2) := by
  refine (one_sub_pow_le_exp h0 h1 k).trans (Real.exp_le_exp.2 ?_)
  nlinarith only [hs, hk, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The coin's attempt ratio `den / 2^{size(den-1)}` lies in `(1/2, 1]` for `den ≥ 1`
(`1` for `den = 1`). -/
theorem bern_ratio {den : ℕ} (hd : 1 ≤ den) :
    (1 : ℝ) / 2 ≤ (den : ℝ) / 2 ^ Nat.size (den - 1) ∧ (den : ℝ) / 2 ^ Nat.size (den - 1) ≤ 1 := by
  have hpos : (0 : ℝ) < 2 ^ Nat.size (den - 1) := by positivity
  rw [le_div_iff₀ hpos, div_le_one hpos]
  have hlt : den - 1 < 2 ^ Nat.size (den - 1) := Nat.lt_size_self _
  have hle : den ≤ 2 ^ Nat.size (den - 1) := by omega
  refine ⟨?_, by exact_mod_cast hle⟩
  rcases Nat.eq_zero_or_pos (Nat.size (den - 1)) with h | h
  · have : den - 1 = 0 := Nat.size_eq_zero.1 h
    rw [h]; have : den = 1 := by omega
    subst this; norm_num
  · have h2 : 2 ^ (Nat.size (den - 1) - 1) ≤ den - 1 := by
      have := Nat.size_le.1 (le_refl (Nat.size (den - 1)))
      rcases Nat.eq_zero_or_pos (den - 1) with hz | hz
      · simp [hz] at h
      · exact Nat.lt_size.1 (by omega)
    have h3 : (2 : ℝ) ^ Nat.size (den - 1) = 2 * 2 ^ (Nat.size (den - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : (2 : ℝ) ^ (Nat.size (den - 1) - 1) ≤ ((den - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have h5 : ((den - 1 : ℕ) : ℝ) = den - 1 := by rw [Nat.cast_sub hd]; simp
    rw [h3]; nlinarith only [h4, h5]

/-- The timeouts of `Caps.prog` are in `[0, 1]` and at most `capDelta N` where it matters:
the box draw at a non-skewed `(q, r_q)` accepts with probability `≥ 1/825` per proposal
(`lemma_3_6_2_alg`), so `(1 - 1/825)^{⌈10⁴(L̂₁+1)³⌉} ≤ e^{-12 (ln N)³}`; the coin times out
with probability `≤ 2^{-⌈10 (L̂₁+1)²⌉} ≤ e^{-6.9 (ln N)²}`. -/
theorem caps_prog_good (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → (Caps.prog pp P.N).Good P (capDelta P.N) := by
  have h362 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    lemma_3_6_2_alg))
  have hbp : (FP.stdLib pp).boxProp = Classical.choose (Classical.choose_spec lemma_3_6_2_alg) :=
    rfl
  have hLg : EvParams fun P => 1 ≤ log (P.N : ℝ) := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_log_ge 1] with N hN P hPN _
    rwa [hPN]
  refine (h362.and hLg).mono fun P hP ⟨h36, hlog⟩ hPe => ?_
  have hPe' : pp.toParams P.N = P := hPe.symm
  have hnear := hP.L1h_near
  have hX : log (P.N : ℝ) ≤ (P.L1h : ℝ) + 1 := by
    have := (abs_le.1 hnear).1; linarith only [this]
  have hX1 : 1 ≤ (P.L1h : ℝ) + 1 := hlog.trans hX
  have hk1 : 5000 * log (P.N : ℝ) ^ 2 ≤ ((⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊ : ℕ) : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h3 : log (P.N : ℝ) ^ 2 ≤ ((P.L1h : ℝ) + 1) ^ 3 :=
      (pow_le_pow_left₀ (by linarith only [hlog]) hX 2).trans
        (pow_le_pow_right₀ hX1 (by norm_num))
    nlinarith only [h3]
  have hk2 : 10 * log (P.N : ℝ) ^ 2 ≤ ((⌈10 * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have := pow_le_pow_left₀ (by linarith only [hlog]) hX 2
    nlinarith only [this]
  have hle : ∀ q rq : ℕ, (FP.stdLib pp).boxProp.probFr
      ⟨[(q : ℤ), (rq : ℤ), (P.Efun q : ℤ)], []⟩ {o | o ≠ []} ≤ 1 := fun q rq => by
    have : MeasureTheory.IsProbabilityMeasure coinMeasure := by
      unfold coinMeasure; infer_instance
    exact MeasureTheory.prob_le_one
  have hs1 := fun q rq => (ENNReal.toReal_mono ENNReal.one_ne_top (hle q rq)).trans_eq
    ENNReal.toReal_one
  refine ⟨fun q rq => ?_, fun den => ?_, fun q rq hq hns => ?_, fun den hden => ?_⟩
  · simp only [Caps.prog, hPe']
    have hs := ENNReal.toReal_nonneg (a := (FP.stdLib pp).boxProp.probFr
      ⟨[(q : ℤ), (rq : ℤ), (P.Efun q : ℤ)], []⟩ {o | o ≠ []})
    have h1 := hs1 q rq
    exact ⟨pow_nonneg (by linarith only [h1]) _, pow_le_one₀ (by linarith only [h1])
      (by linarith only [hs])⟩
  · simp only [Caps.prog, hPe']
    have hr0 : (0 : ℝ) ≤ den / 2 ^ Nat.size (den - 1) := by positivity
    have hr1 : (den : ℝ) / 2 ^ Nat.size (den - 1) ≤ 1 := by
      rcases Nat.eq_zero_or_pos den with h | h
      · simp [h]
      · exact (bern_ratio h).2
    exact ⟨pow_nonneg (by linarith only [hr1]) _, pow_le_one₀ (by linarith only [hr1])
      (by linarith only [hr0])⟩
  · have hacc := (h36.2 q rq hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hns).2.1
    rw [← hbp] at hacc
    simp only [Caps.prog, hPe', capDelta]
    have hs0 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hle q rq)) hacc
    have h825 : ((1 / 825 : ℝ≥0∞)).toReal = 1 / 825 := by
      rw [ENNReal.toReal_div]; simp
    rw [h825] at hs0
    refine cap_le_capDelta (ENNReal.toReal_nonneg) (hs1 q rq) hs0 ?_
    set kk := ((⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊ : ℕ) : ℝ) with hkk
    linarith only [hk1, sq_nonneg (log (P.N : ℝ))]
  · simp only [Caps.prog, hPe', capDelta]
    obtain ⟨hr2, hr1⟩ := bern_ratio hden
    have hb : 1 - (den : ℝ) / 2 ^ Nat.size (den - 1) ≤ 1 / 2 := by linarith only [hr2]
    have hb0 : 0 ≤ 1 - (den : ℝ) / 2 ^ Nat.size (den - 1) := by linarith only [hr1]
    refine (pow_le_pow_left₀ hb0 hb _).trans ?_
    have h12 : (1 / 2 : ℝ) = exp (-log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h12, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith only [hk2, half_lt_log2, (sq_nonneg (log (P.N : ℝ))), log_two_gt_d9,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((⌈10 * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) : ℝ))]

/-- The program's trial counts `Caps.prog.Tn` are `Params.Ttry` (leaf `ttry`, `ttry_spec`), for
`κ ∈ {2, 2.75}` and `B < q ≤ Q₀`. -/
theorem caps_prog_tn (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → ∀ q κ, (κ = 2 ∨ κ = 2.75) → P.B < q → q ≤ P.Q0 →
      (Caps.prog pp P.N).Tn q κ = P.Ttry q κ := by
  obtain ⟨K', hK'⟩ := (Classical.choose_spec (ttry_spec pp)).2 K hpp
  refine ⟨0, fun P hP _ hPe q κ hκ h1 h2 => ?_⟩
  have hPe' : pp.toParams P.N = P := hPe.symm
  have hd := hK' P.N hP.N_gt
  simp only [hPe'] at hd
  obtain ⟨hd0, hd1⟩ := hd q h1 h2
  rcases hκ with rfl | rfl
  · obtain ⟨r, hr, ho, -⟩ := hd1 (fun _ => false)
    simp only [Caps.prog, FP.stdLib]
    rw [if_neg (by norm_num), hr]
    simp [ho]
  · obtain ⟨r, hr, ho, -⟩ := hd0 (fun _ => false)
    simp only [Caps.prog, FP.stdLib]
    simp only [if_true]
    rw [hr]
    simp [ho]

/-- The root prime `q₀ ∈ P₀(g₀, g₁)` satisfies `QOK` (`B < Q₀/2 < q₀ ≤ Q₀`, prime, `r_q < q`). -/
theorem qok_root : EvParams fun P => ∀ g₀ g₁ q₀ : ℕ, q₀ ∈ P.rootPrimes g₀ g₁ →
    QOK P q₀ (Params.rrat g₀ g₁ q₀) := by
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine hLN.mono fun P hP hL g₀ g₁ q₀ hq => ?_
  have hq' := Finset.mem_filter.1 hq
  have hI := Finset.mem_Ioc.1 hq'.1
  have hp : q₀.Prime := hq'.2.1
  have h2B := Params.two_B_lt hP hL
  have hY := Params.Y_le_Q0 hP hL (P.J - 1)
  have : NeZero q₀ := ⟨hp.ne_zero⟩
  exact ⟨hp, by omega, hI.2, ZMod.val_lt _⟩

/-- **The numeric half of the closeness bound.** For large `N` and every descent context, there are
`Tm` (a bound on the number of trials per node) and `Km` (on the number of children, `log₂ N`)
such that, for every good `Caps` whose trial counts are those of `Params.Ttry`, the recursion
data hold (`ycap ≤ Q₀`, trial counts `≤ Tm = N²`, child counts `≤ Km = 2 ln N` on accepted nodes)
and the accumulated error is below `exp(-(ln N)²)`: `Tm·2δ + Km·err(J) ≤ 2δ Tm (Km+1)^{J+1}`
with `δ = exp(-6 (ln N)²)` and `J ≤ 1.2 ln ln N`.

Generalised (2026-11-27, hypothesis `cp.Tn q κ = P.Ttry q κ` added, for `κ ∈ {2, 2.75}` and
`B < q ≤ Q₀`) — the original quantified over every good `cp`, which is false (`CapData.tn`). -/
theorem capData_numeric : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ cp : Caps, cp.Good P (capDelta P.N) →
      (∀ q κ, (κ = 2 ∨ κ = 2.75) → P.B < q → q ≤ P.Q0 → cp.Tn q κ = P.Ttry q κ) →
      ∃ Tm Km : ℝ, 0 ≤ Tm ∧ 0 ≤ Km ∧ DescCtx.CapData (DescCtx.mk C c₁ c₂) cp (capDelta P.N) Tm Km ∧
        Tm * (2 * capDelta P.N) + Km * capErr Tm Km (capDelta P.N) P.J ≤ descentCapLoss P.N := by
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  have hev : EvParams fun P => 40 * (log (P.N : ℝ) + 2) ^ 3 ≤ P.N :=
    EvParams.of_eventually (by
      filter_upwards [eventually_polylog_le] with N hN P hPN _
      rwa [hPN])
  refine (hLN.and hev).mono fun P hP ⟨hL, hpoly⟩ C hC hH c₁ hc₁ c₂ hc₂ cp hcp htn => ?_
  subst hC
  have hlog := hL.logN
  have hN1 : 1 ≤ C.P.N := by
    have := hP.four_le_N; omega
  have hkid : ∀ n : ℕ, n ≤ Nat.log 2 C.P.N → (n : ℝ) ≤ 2 * log C.P.N := fun n hn =>
    (Nat.cast_le.2 hn).trans (natLog_le_two_log hN1)
  refine ⟨(C.P.N : ℝ) ^ 2, 2 * log C.P.N, sq_nonneg _, by linarith only [hlog], ?_,
    total_small hlog (Params.J_le hP hL)⟩
  have hTt := fun q (h1 : C.P.B < q) (h2 : q ≤ C.P.Q0) κ (hκ : κ = 2 ∨ κ = 2.75) =>
    Ttry_le_sq hP hL hpoly h1 h2 hκ
  refine ⟨hcp, fun j => Params.Y_le_Q0 hP hL _, Params.Y_le_Q0 hP hL 2, htn,
    fun q h1 h2 => ⟨hTt q h1 h2 2 (Or.inl rfl), hTt q h1 h2 2.75 (Or.inr rfl)⟩, ?_, ?_⟩
  · intro ι q rq H _
    have := all_trialLoop' (C.P.Ttry q 2) ((DescCtx.mk C c₁ c₂).nodeTrial_cs ι
      (C.P.bucket q) q rq H)
    intro z hz w hw
    have h := this z hz
    rw [hw] at h
    obtain ⟨a, b, c, d⟩ := h
    exact hkid _ ((DescCtx.mk C c₁ c₂).kidsOf_length_le a b c d)
  · intro q₀ _
    have := all_trialLoop' (C.P.Ttry q₀ 2.75) ((DescCtx.mk C c₁ c₂).rootTrial_cs q₀)
    intro z hz x hx
    have h := this z hz
    rw [hx] at h
    obtain ⟨a, b⟩ := h
    refine (Nat.cast_le.2 ?_).trans (natLog_le_two_log hN1)
    set A := (DescCtx.mk C c₁ c₂).fs .one x.1 with hA
    have b' : A ≤ (C.P.sqrtHalf : ℤ) := b
    have e : A.natAbs ≤ C.P.sqrtHalf := by omega
    have e2 : A.natAbs * (1 : ℤ).natAbs ≤ C.P.N :=
      calc A.natAbs * (1 : ℤ).natAbs ≤ C.P.sqrtHalf * C.P.sqrtHalf := by
            exact Nat.mul_le_mul e (by have : 1 ≤ A.natAbs := by omega
                                       simp; omega)
        _ ≤ C.P.N := DescCtx.sqrtHalf_mul_le _
    exact (Nat.le_add_right _ _).trans (children_count_le a (le_refl 1) e2 _ _ _ 0)

end IntegerFactorization
