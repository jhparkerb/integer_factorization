import IntegerFactorization.Sec6.DescentLawRec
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

/-- The cap error per elementary draw: `exp(-6 (ln N)²)`. -/
noncomputable def capDelta (N : ℕ) : ℝ := exp (-6 * log N ^ 2)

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

/-- **Procedure `factorPos` (11).** `FactorPos(m)` is deterministic: the factorization word of `m`
if `m ≥ 2` (a call of `Factor`, `factorP_lawSpec`: halts, zero-error), `[]` otherwise. -/
theorem factorPosP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) (fr : Frame) (m o : ℕ) :
    ∃ T S : ℝ≥0∞, LawSpec (factorProgram pp).prog.procs (.call FP.Idx.factorPos [m] [] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else []))) T S := by
  sorry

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

/-- The timeouts of `Caps.prog` are in `[0, 1]` and at most `capDelta N` where it matters:
the box draw at a non-skewed `(q, r_q)` accepts with probability `≥ 1/825` per proposal
(`lemma_3_6_2_alg`), so `(1 - 1/825)^{⌈10⁴(L̂₁+1)³⌉} ≤ e^{-12 (ln N)³}`; the coin times out
with probability `≤ 2^{-⌈10 (L̂₁+1)²⌉} ≤ e^{-6.9 (ln N)²}`. -/
theorem caps_prog_good (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → (Caps.prog pp P.N).Good P (capDelta P.N) := by
  sorry

/-- The root prime `q₀ ∈ P₀(g₀, g₁)` satisfies `QOK` (`B < Q₀/2 < q₀ ≤ Q₀`, prime, `r_q < q`). -/
theorem qok_root : EvParams fun P => ∀ g₀ g₁ q₀ : ℕ, q₀ ∈ P.rootPrimes g₀ g₁ →
    QOK P q₀ (Params.rrat g₀ g₁ q₀) := by
  sorry

/-- **The numeric half of the closeness bound.** For large `N` and every descent context, there are
`Tm` (a bound on the number of trials per node) and `Km` (on the number of children, `log₂ N`)
such that, for every good `Caps`, the recursion data hold (`ycap ≤ Q₀`, trial counts `≤ Tm`,
child counts `≤ Km` on accepted nodes) and the accumulated error is below
`exp(-(ln N)²)`: `Tm·2δ + Km·err(J) ≤ 2δ Tm (Km^{J+1}) ≤ exp(-(ln N)²)` with
`δ = exp(-6 (ln N)²)`, `J ≤ 1.2 ln ln N` and `Tm = L_N(2/3, ·)`-sized. -/
theorem capData_numeric : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ cp : Caps, cp.Good P (capDelta P.N) →
      ∃ Tm Km : ℝ, 0 ≤ Tm ∧ 0 ≤ Km ∧ DescCtx.CapData (DescCtx.mk C c₁ c₂) cp (capDelta P.N) Tm Km ∧
        Tm * (2 * capDelta P.N) + Km * capErr Tm Km (capDelta P.N) P.J ≤ descentCapLoss P.N := by
  sorry

end IntegerFactorization
