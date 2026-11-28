import IntegerFactorization.Sec6.DescentLawRec
import IntegerFactorization.Sec6.DescentLawNum
import IntegerFactorization.Sec6.DescentLawUtil
import IntegerFactorization.Sec6.DescentLawLink
import IntegerFactorization.Sec6.DescentLawBern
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

theorem procs_unif (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.unif .skip = FP.unifS := by
  show (FP.table pp (FP.stdLib pp)).getD 9 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_bern (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.bern .skip = FP.bernS := by
  show (FP.table pp (FP.stdLib pp)).getD 10 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

/-- **Procedure `bern` (10).** A call `bern(num, den, cap)` with `den ≥ 1` realizes the capped coin
`bernOut`, copied into array `o`. (`unifS`: `Nat.size (den - 1)` coins per attempt, at most `cap`
attempts, an attempt succeeds with probability `den / 2^{nb}`; `bernS` compares with `num`.) -/
theorem bernP_lawSpec (pp : ParamProgs) (fr : Frame) (a b c o : ℕ) (hden : 1 ≤ fr.getSc b)
    (hcap : 0 ≤ fr.getSc c) :
    ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).prog.procs (.call FP.Idx.bern [a, b, c] [] [] [o]) fr
      (fun o' => o'.fr)
      ((bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat).map fun l => fr.setAr o l) T S := by
  have hcf : calleeFrame fr [a, b, c] [] = ⟨[fr.getSc a, fr.getSc b, fr.getSc c], []⟩ := by
    simp [calleeFrame]
  have h := lawEx_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.bern)
    (args := [a, b, c]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f) (dg := bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat)
    (by rw [procs_bern, hcf]; exact lawEx_bernS _ (procs_unif pp) _ _ _ hden hcap)
  obtain ⟨T, S, h⟩ := h
  exact ⟨T, S, h⟩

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
        (s := FP.callA FP.Idx.factor [0] 0) (t := .skip)
        (by rw [ite_eq_left (hc.2 hn)]; exact hcall)
      refine ⟨_, _, ?_, hI.congr_prob (Dist.valid_pure _) ?_⟩
      · exact max_lt (ENNReal.natCast_lt_top _) (max_lt (ENNReal.add_lt_top.2
          ⟨ENNReal.natCast_lt_top _, hS⟩) (ENNReal.natCast_lt_top _))
      · intro P
        have hfun : (fun b : List ℤ => (fr1.setAr 0 b).getAr 0) = fun b => b := by
          funext b; simp
        rw [hfun, Dist.map_id', ite_eq_left hn]
        exact (Dist.prob_eq_of_all hL.valid hd P).symm
    · have hI : LawSpec (factorProgram pp).prog.procs .skip fr1 (fun o => o.fr.getAr 0)
          (Dist.pure (fr1.getAr 0)) ((fr1.size + 1 : ℕ) : ℝ≥0∞) (fr1.size : ℕ) :=
        lawSpec_det (procs := (factorProgram pp).prog.procs) (s := .skip) (fr := fr1)
          (fun o => o.fr.getAr 0) (o₀ := ⟨fr1, 0, fr1.size + 1, fr1.size⟩) (f := 1)
          (fun ω => by simp [exec])
      have hI' := lawSpec_ite hproj (c := .lt (.const 1) (.var 0))
        (s := FP.callA FP.Idx.factor [0] 0) (t := .skip) (by
          rw [ite_eq_right (fun h => hn (hc.1 h))]; exact hI)
      have h0 : fr1.getAr 0 = [] := by simp [hfr1]
      refine ⟨_, _, ?_, hI'.congr_prob (Dist.valid_pure _) ?_⟩
      · simp [max_lt_iff, ENNReal.natCast_lt_top]
      · intro P
        rw [h0, ite_eq_right hn]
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

end IntegerFactorization
