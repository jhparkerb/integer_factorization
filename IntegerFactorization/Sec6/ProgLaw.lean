import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Model.ProbHoare
import IntegerFactorization.Model.Linking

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
  sorry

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

/-! ### Samplers restated with `runFr` (variable-length input in an array) -/

open Classical in
/-- **L5.1(3)** (sampler), restated with `runFr` and `ℝ≥0∞` cost bounds. The input word
`x = [N, K_ch, c₀, …, c_d]` is supplied as array `0` of the start frame (so the sampler can iterate
over it, which `run`'s scalar-only input forbids). Expected time `≤ L_N(1/3, 7)`, worst-case space
`≤ L_N(1/3, 4)` as `ℝ≥0∞`, with halting on every coin sequence and the same output law. -/
theorem lemma_5_1_3_sampler_fr :
    ∃ samp : Prog, EvParams fun P => ∀ (F : FormField) (_ : F.Hyp), F.d = P.d →
      (∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ)) → Int.gcd F.cd P.N = 1 →
      let x : List ℤ := (P.N : ℤ) :: (P.Kch : ℤ) :: F.input
      let fr : Frame := ⟨[], [x]⟩
      let I := F.Ich P.N P.xch
      (∀ ω, samp.HaltsFr fr ω) ∧
      (∀ ω r, samp.runFr fr ω = some r → r.out = [] ∨ ∃ ls ∈ I, r.out = [(ls.1 : ℤ), (ls.2 : ℤ)]) ∧
      (samp.probFr fr {[]}).toReal ≤ L13 P.N (-1) ∧
      (∀ ls ∈ I, (samp.probFr fr {[(ls.1 : ℤ), (ls.2 : ℤ)]}).toReal * I.card =
          1 - (samp.probFr fr {[]}).toReal) ∧
      samp.expTimeFr fr ≤ ENNReal.ofReal (L13 P.N 7) ∧
      (samp.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal (L13 P.N 4) := by
  sorry

open Classical in
/-- **L4.2(2)** (sampler), restated with `runFr`. Input `C.input` in array `0`; the output law is
within `L_N(2/3, −1/2) + e^{−5(ln N)²}` of `P_Lap` in total variation (`Prob.Close`), with the
`[]`-failure mass `≤ e^{−5(ln N)²}`. -/
theorem lemma_4_2_2_sampler_fr (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ (samp : Prog) (K' : ℝ) (N₀ : ℕ), ∀ C : PolyCtx, C.P = pp.toParams C.N → N₀ ≤ C.N → C.Hyp →
      let fr : Frame := ⟨[], [C.input]⟩
      (∀ ω, samp.HaltsFr fr ω) ∧
      samp.expTimeFr fr ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.probFr fr {[]}).toReal ≤ exp (-5 * log C.N ^ 2) ∧
      ∀ S ⊆ C.LNBt,
        |(samp.probFr fr (C.encVec '' S)).toReal - C.P0 C.LNBt S| ≤
          L23 C.N (-1 / 2) + exp (-5 * log C.N ^ 2) := by
  sorry

/-! ### `DescIn` with the `q₀ ∈ Q₀(g₀,g₁)` restriction -/

/-- `DescIn` (Budget.lean) with the paper's restriction `q₀ ∈ Q₀(g₀,g₁) = goodRootPrimes` added
(the root prime must be a *good* root prime). This is the input set on which the Lemma 4.6(1) tree
bound holds; the existing `FactorProgram.DescIn` should be replaced by this. -/
def DescIn' (P : Params) (x : List ℤ) : Prop :=
  ∃ (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec), C.P = P ∧ C.Hyp ∧ c₁ ∈ C.LNBt ∧ c₂ ∈ C.LNBt ∧
    q₀ ∈ P.goodRootPrimes C.g₀ C.g₁ ∧ x = FactorProgram.descentInput C q₀ c₁ c₂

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
        q₀ ∈ P.goodRootPrimes C.g₀ C.g₁ →
        let x := FactorProgram.descentInput C q₀ c₁ c₂
        let S : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10)
        fp.descentP.expTime x ≤ ENNReal.ofReal (descentNodeBound P) *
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

end IntegerFactorization
