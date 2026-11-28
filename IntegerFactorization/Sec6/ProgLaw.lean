import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec6.DescentTrace
import IntegerFactorization.Model.ProbHoare
import IntegerFactorization.Model.Linking
import IntegerFactorization.Sec6.DescentLawProg
import IntegerFactorization.Sec6.ProgLawFactor

/-!
# Program-law restatements for §6 (owner decisions, 2026-11-27)

The statements that connect the proved `Dist`-layer results to the program entry points, restated
in the forms the owner fixed. Everything here builds; the substantive proofs are `sorry` and are
discharged once the `LawSpec` bridge (`Model/ProbHoare.lean`) is filled in.

Contents:
* `step_6_3_abstract` — the abstract outer-phase success restated at `0.36` (margin for the capped
  draws), the input to `Prob.success_survives`;
* `step_6_3_abstract_survives` — the `0.36 → 1/3` transport (proved from the toolkit);
* `lemma_5_1_3_sampler_fr`, `lemma_4_2_2_sampler_fr` — the samplers restated with `runFr` (input in
  an array, so it can be iterated) and `ℝ≥0∞` cost bounds;
* `DescIn'` — `DescIn` with the paper's `q₀ ∈ Q₀(g₀,g₁)` restriction;
* `descentNodeBound` and `lemma_4_6_1_split` — the Lemma 4.6(1) split (deterministic tree size as a
  named coefficient, times the per-call cost);
* `ttry_tail` — the `Ttry`-windowed trial loop tail.
-/

namespace IntegerFactorization

open Model Real IntegerFactorization.Phase
open scoped ENNReal

/-! ### T6.3, abstract, at 0.36 -/

/-- **T6.3 (abstract), at `0.36`.** The same hypotheses as `OuterPhase.phase_success`, but the
conclusion is strengthened from `1/3 < success` to `0.36 ≤ success`. The raw proof already gives
`99/100 · 1/2 · (3/4 · 98/100) = 0.36015… ≥ 0.36`; stating it at `0.36` leaves a `> 0.02` cushion
so the capped/discretized program law (which is `Prob.Close` to this exact law) still clears `1/3`
via `Prob.success_survives`. -/
theorem step_6_3_abstract {N : ℕ} [NeZero N] (Φ : OuterPhase N) (hN : Odd N) (h1 : 1 < N)
    (hk : 2 ≤ N.primeFactors.card) (Good : Φ.S → Prop)
    (hsetup : (3 / 4 : ℝ) * (98 / 100) ≤ Φ.setup.expect (Φ.goodValue Good))
    (hgood : ∀ σ, Good σ → ∃ p : ℝ, 0 < p ∧ 8 ≤ (Φ.blind σ).R ∧ (Φ.blind σ).SplitsProper ∧
      (Φ.blind σ).TrialRate p ∧ (Φ.blind σ).FinishSpec ∧ 16 * ((Φ.blind σ).R : ℝ) ≤ Φ.M σ * p) :
    (0.36 : ℝ) ≤ Φ.success := by
  classical
  -- Same chain as `OuterPhase.phase_success`, but reading off the raw lower bound
  -- `0.99·0.5·0.75·0.98 = 0.3638… ≥ 0.36` rather than discarding it to `1/3 < success`.
  have hval : ∀ x : SetupOut Φ.S,
      (99 / 100 * (1 / 2) : ℝ) * Φ.goodValue Good x ≤ Φ.value x := by
    intro x
    cases x with
    | early d => simp only [OuterPhase.goodValue, OuterPhase.value]; split_ifs <;> norm_num
    | restart => simp [OuterPhase.goodValue, OuterPhase.value]
    | ok σ =>
      simp only [OuterPhase.goodValue, OuterPhase.value]
      split_ifs with hg
      · obtain ⟨p, hp, hR, hsp, hrate, hfin, hM⟩ := hgood σ hg
        have := (Φ.blind σ).blind_success hN h1 hk p hp hR hsp hrate hfin hM
        linarith
      · rw [mul_zero]
        unfold Blind.success
        refine Finset.sum_nonneg fun ω _ =>
          mul_nonneg (Blind.W_nonneg _ ω) (div_nonneg
            (Finset.sum_nonneg fun z _ => Dist.prob_nonneg ((Φ.blind σ).outcome_valid ω z).1 _) ?_)
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h1.le
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
        positivity
  have key : (99 / 100 * (1 / 2) : ℝ) * Φ.setup.expect (Φ.goodValue Good) ≤ Φ.success := by
    rw [← Dist.expect_const_mul]
    exact Dist.expect_mono Φ.setup_valid.1 fun x _ => hval x
  have hm : (99 / 100 * (1 / 2) : ℝ) * (3 / 4 * (98 / 100)) ≤
      (99 / 100 * (1 / 2) : ℝ) * Φ.setup.expect (Φ.goodValue Good) :=
    mul_le_mul_of_nonneg_left hsetup (by norm_num)
  have hnum : (0.36 : ℝ) ≤ (99 / 100 * (1 / 2) : ℝ) * (3 / 4 * (98 / 100)) := by norm_num
  linarith

/-- The `0.36 → 1/3` transport at the program level. If the program's output law `d` is
`Prob.Close` (within `ε ≤ 0.02`) to an abstract law `dAbs` with `0.36 ≤ dAbs.prob Proper`, then
the program succeeds with probability `> 1/3`. Proved directly from the toolkit. -/
theorem step_6_3_abstract_survives {α : Type} {d dAbs : Dist α} {ε : ℝ} (Proper : α → Prop)
    (hclose : Prob.Close d dAbs ε) (hε : ε ≤ 0.02) (habs : (0.36 : ℝ) ≤ dAbs.prob Proper) :
    (1 / 3 : ℝ) < d.prob Proper := by
  classical
  have hb : ∀ a, 0 ≤ (fun a => if Proper a then (1 : ℝ) else 0) a ∧
      (fun a => if Proper a then (1 : ℝ) else 0) a ≤ 1 := by
    intro a; dsimp only; split_ifs <;> norm_num
  have := Prob.success_survives (d := d) (d' := dAbs)
    (fun a => if Proper a then (1 : ℝ) else 0) hb hclose (by simpa [Dist.prob] using habs) hε
  simpa [Dist.prob] using this

/-! ### Samplers restated with `runFr`

**Moved (round 3b):** the `runFr` samplers are now the *main* statements, in `Sec5/Algorithms.lean`
(`lemma_5_1_3_sampler`, `ℝ≥0∞` costs + halting) and `Sec4/Sampler.lean` (`lemma_4_2_2_sampler`). The
round-1 `_fr` duplicates that lived here are deleted. -/

/-! ### `DescIn` with the `q₀ ∈ Q₀(g₀,g₁)` restriction -/

/-- `DescIn` with the paper's restriction `q₀ ∈ Q₀(g₀,g₁) = goodRootPrimes` (the root prime must be
a *good* root prime): the input set on which the Lemma 4.6(1) tree bound holds. **The owner's swap
is now applied in `Budget.lean`: `FactorProgram.DescIn` carries this exact restriction.** This copy
remains for the program-law layer (ProgLaw does not import Budget) and is definitionally equal to
`FactorProgram.DescIn`. -/
def DescIn' (P : Params) (x : List ℤ) : Prop :=
  ∃ (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec), C.P = P ∧ C.Hyp ∧ c₁ ∈ C.LNBt ∧ c₂ ∈ C.LNBt ∧
    q₀ ∈ P.rootPrimes C.g₀ C.g₁ ∧ x = FactorProgram.descentInput C q₀ c₁ c₂

/-! ### Lemma 4.6(1) split -/

/-- The deterministic descent-tree size coefficient `e^{(ln ln N)²} · L_N(1/3, 2.06)` (Lemma 4.6(1),
tree layer). Isolated here as a named coefficient so the program-cost lemma reads as "tree size ×
per-call cost". -/
noncomputable def descentNodeBound (P : Params) : ℝ := exp (P.llN ^ 2) * L13 P.N 2.06

/-- **L4.6(1), program-cost half (split form).** The descent's expected cost is the deterministic
tree size `descentNodeBound` times the worst cost of one `Factor` call on an integer `≤ N^{1/10}`,
plus `(ln N)^{K'}`. The tree-size factor is the deterministic Lemma 4.6(1) bound (Dist/tree layer,
`Sec6/Lemma46Tree.lean`); this lemma only multiplies it by the per-call program cost through the
`LawSpec` bridge. Same content as the existing `lemma_4_6_1`, with the coefficient named. -/
theorem lemma_4_6_1_split (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    let fp := factorProgram pp
    ∃ K' : ℝ, EvParams fun P => P = pp.toParams P.N → ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ (q₀ : ℕ) (c₁ c₂ : C.Vec), c₁ ∈ C.LNBt → c₂ ∈ C.LNBt →
        q₀ ∈ P.rootPrimes C.g₀ C.g₁ →
        let S : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10)
        fp.descentP.expTimeFr (FactorProgram.descentFrame C q₀ c₁ c₂) ≤
          ENNReal.ofReal (descentNodeBound P) *
          (ENNReal.ofReal ((logb 2 P.N) ^ K') + ⨆ (m : ℕ) (_ : S m), fp.factorP.expTime [(m : ℤ)])
          := by
  sorry

/-! ### `Ttry` windowed trial loop -/

/-- The `Ttry`-windowed trial loop tail: if each of the `P.Ttry q κ` windows rejects with
probability `≤ 1/2`, the loop fails with probability `≤ (1/2)^{Ttry}`. This is the instance of
`Prob.reject_tail_half` that the program's capped trial loop uses (the window `Ttry` is already the
computed quantity `Params.Ttry`). -/
theorem ttry_tail (P : Params) (q : ℕ) (κ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    r ^ P.Ttry q κ ≤ (1 / 2 : ℝ) ^ P.Ttry q κ := Prob.reject_tail_half hr0 hr _

/-! ### Encoding `DOut DescRel → List ℤ` (Task 4)

The `DescentTree` procedure's output word, matching the convention documented on
`FactorProgram.descent`: `[0]` for FAIL, `[1, g]` for SPLIT(g), `2 :: relations` for success. This
is the `α`-side of the descent `LawSpec`: the program law on `List ℤ` is the image of the Dist-layer
law `DescCtx.descentTree q₀` under `encodeDOut`.

The encoding (`encodeSide`, `encodeNodeRec`, `encodeDescRel`, `encodeDOut`) is defined in
`Sec6/LeafSpecs.lean`, with the other data words of the program (it is needed by the leaf
specifications, which are imported by `Sec6/Machine.lean`). -/

/-! ### Lemma 4.6(1), tree half

Moved to `Sec6/DescentTrace.lean` (round 3a): `descentTree_nodeCount_bound` and
`descentTree_cofactor_le` are now per-execution (`Dist.All`) statements about the traced descent
`DescCtx.descentTreeT`, as in the paper. The round-2 versions here were an expectation of the node
count of successful outputs, and a bound on `SPLIT` values (which are divisors of `N` and need not
be `≤ N^{1/10}`); both are deleted. `lemma_4_6_1_split` multiplies the node bound by the number of
trials per node and the per-call cost. -/

/-! ### Per-procedure `LawSpec` statements

Each §6 procedure is tied to its `Dist`-layer object. The program draws are capped and its
Bernoulli coins are built from fair coins with a cap, so the program laws are not equal to the
abstract laws: `DescentTree` is `Prob.Close` to `DescCtx.descentTree`, and the outer phase loses at
most `0.02` of the success probability of `Phase.outerPhase`. -/

open Model in
/-- **`DescentTree` program law.** For large `N`, on every descent input the phase can produce
(`C.Hyp`, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`, `q₀ ∈ P₀(g₀, g₁)`), running `DescentTree(q₀)` realizes a law `d` on
the output word that is within `descentCapLoss N` (total variation, `Prob.Close`) of the image of
the abstract `DescCtx.descentTree q₀` under `encodeDOut`. (Round 2 claimed equality of the laws
for all inputs, which the capped draws rule out.)

Generalised (2026-11-27, hypothesis `hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m` added, the law
of `Factor` on smaller inputs, supplied by the strong induction of `factorP_lawSpec`: the descent
calls `Factor` only on integers below `N`) — can be undone. -/
theorem descentP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → (∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) →
      ∀ C : PolyCtx, C.P = P → C.Hyp →
      ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
        ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞),
          LawSpec (factorProgram pp).descentP.procs
            ((factorProgram pp).descentP.procs.getD (factorProgram pp).descentP.main .skip)
            (FactorProgram.descentFrame C q₀ c₁ c₂) (fun o => o.fr.getAr 0) d T S ∧
          Prob.Close d (((DescCtx.mk C c₁ c₂).descentTree q₀).map encodeDOut)
            (descentCapLoss P.N) := by
  refine ((descentP_lawSpec_cap pp K hpp).and ((caps_prog_good pp K hpp).and
    (qok_root.and (capData_numeric.and (caps_prog_tn pp K hpp))))).mono ?_
  intro P _ ⟨h1, h2, h3, h4, h5⟩ hP hF C hC hH c₁ hc₁ c₂ hc₂ q₀ hq₀
  obtain ⟨T, S, hLaw⟩ := h1 hP hF C hC hH c₁ hc₁ c₂ hc₂ q₀ hq₀
  obtain ⟨Tm, Km, hT, hK, hD, hle⟩ := h4 C hC hH c₁ hc₁ c₂ hc₂ _ (h2 hP) (h5 hP)
  subst hC
  have hcl := (DescCtx.mk C c₁ c₂).close_descentTreeCap _ hD hT hK (h3 _ _ _ hq₀)
  exact ⟨_, T, S, hLaw, Prob.close_mono (Prob.close_map hcl encodeDOut) hle⟩

open Model in
/-- **`Factor` program law.** On every `N ≥ 2`, `Factor(N)` halts on every coin sequence and
every output encodes the factorization of `N` (zero error); `step_6_1` in law form. By strong
induction on `N` (Sec6/ProgLawFactor.lean: `factorP_of_singleSplit`, `singleSplitP_lawSpec_of`). -/
theorem factorP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N →
      ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        LawSpec (factorProgram pp).factorP.procs
          ((factorProgram pp).factorP.procs.getD (factorProgram pp).factorP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
        d.All fun o => encodeOut o = encodeFactorization N :=
  factorP_lawSpec_aux pp K hpp

open Model in
/-- **Outer-phase program law, tied to `Phase.outerPhase`.** For large `N` as in `step_6_3`, there
is a sampler law `palg` satisfying Lemma 4.2(2) (`PolyCtx.SamplerLaw`) such that one program phase
from `⟨[N], []⟩` realizes a law `d` on its output word with
* every output either `[]` (restart) or `[g]` with `g` a proper divisor of `N` (zero error), and
* `Pr_d[proper divisor] ≥ (Phase.outerPhase P palg).success − 0.02`.
With `step_6_3_abstract` at `0.36` this gives `step_6_3`. Replaces round 2's `phaseP_close`, which
asserted closeness to an unspecified law and therefore said nothing. -/
theorem phaseP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p) →
      ∀ [NeZero (pp.toParams N).N],
      ∃ (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
        (fin : Finisher (pp.toParams N)) (d : Dist (List ℤ)) (T S : ℝ≥0∞),
        (∀ C : PolyCtx, C.P = pp.toParams N → C.Hyp → C.SamplerLaw (palg C)) ∧
        Admissible fin ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD (factorProgram pp).phaseP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
        (d.All fun o => o = [] ∨ ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g) ∧
        (outerPhase (pp.toParams N) palg hpalg fin).success - 0.02 ≤
          d.prob fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g := by
  obtain ⟨N₁, h⟩ := phaseP_lawSpec_of pp K hpp
  refine ⟨N₁, fun N hN hodd hnp hnpp hB => ?_⟩
  intro inst
  exact h N hN hodd hnp hnpp hB (fun m hm _ => factorP_lawSpec pp K hpp m hm)

open Model in
/-- **`SingleSplit` program law.** On every odd composite `N > N_alg`, `SingleSplit(N)` halts on
every coin sequence (finite worst-case space) and every output is `[g]` with `g` a proper divisor
(zero error: phase cap `⌈3 ln N⌉`, i.e. `⌈3 L̂₁⌉` in the program, then trial division; D9a,
to be undone per owner decision 2026-11-27). -/
theorem singleSplitP_lawSpec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, Nalg < N → Odd N → ¬ N.Prime →
      ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        LawSpec (factorProgram pp).singleSplitP.procs
          ((factorProgram pp).singleSplitP.procs.getD (factorProgram pp).singleSplitP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
        d.All fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g := by
  intro N hN hodd hnp
  exact singleSplitP_lawSpec_of pp K hpp N hN hodd hnp fun m hm _ => factorP_lawSpec pp K hpp m hm

end IntegerFactorization
