import IntegerFactorization.Sec6.Dist
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Probability toolkit for the Prog→Dist bridge (T0.2)

The analytic facts the `LawSpec` bridge (`Model/ProbHoare.lean`) and the §6 program obligations
consume. Three groups:

* **Capped rejection sampling.** A loop that draws from a superset and retries on reject, capped
  at `T` iterations, realizes the exact rejection law *conditioned on success* plus a failure mass
  `≤ (reject prob)^T`; with reject prob `≤ 1/2` this is `≤ (1/2)^T = 2^{-T}` (paper §2.1, the
  capped draws of Definition 6.1, Step 1). This is how `Dist.uniform` is realized by a program
  `while`, and how the `Ttry`-windowed trial loops lose only `2^{-Ttry}` against the abstract
  `trialLoop`.
* **Wald-type expected-time sums.** The expected number of i.i.d. phases to a first success of
  probability `q > 0` is `1/q`; the capped sum is `≤ 1/q` (used by `step_6_4_singleSplit`).
* **Total variation / coupling on `Dist`.** `Dist.Close d d' ε` — expectations of every
  `[0,1]`-valued test agree within `ε` — is the vehicle that transfers the exact-law results
  (`phase_success`, `valid_descentTree`, `lemma_4_6_2`) to the capped program laws with an `o(1)`
  loss. Closure is preserved by `bind` (with additive error) and controls `prob`/`expect`.

Only small sanity facts are proved here; the substance is stated with `sorry` and discharged when
the bridge is built.
-/

namespace IntegerFactorization.Prob

open scoped ENNReal
open Real

/-! ### Total variation / coupling on `Dist` -/

/-- `Close d d' ε`: the expectations of every `[0,1]`-valued test agree within `ε`. This is the
total-variation bound in the form the bridge uses (the exact-law §6 results transfer to the
capped program laws with error `ε`). -/
def Close {α : Type} (d d' : Dist α) (ε : ℝ) : Prop :=
  ∀ ψ : α → ℝ, (∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) → |d.expect ψ - d'.expect ψ| ≤ ε

/-- A success functional valued in `[0,1]` is transferred across a `Close` bound. -/
theorem close_expect {α : Type} {d d' : Dist α} {ε : ℝ} (h : Close d d' ε) (φ : α → ℝ)
    (hb : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) : |d.expect φ - d'.expect φ| ≤ ε := h φ hb

/-- `Close` controls event probabilities. -/
theorem close_prob {α : Type} {d d' : Dist α} {ε : ℝ} (hd : d.Valid) (hd' : d'.Valid)
    (h : Close d d' ε) (P : α → Prop) : |d.prob P - d'.prob P| ≤ ε := by
  sorry

/-- `Close` is preserved by `bind`, with errors adding: if `d` is `ε`-close to `d'` and each
continuation `f a` is `δ`-close to `g a`, then `d >>= f` is `(ε + δ)`-close to `d' >>= g`. This is
the compositional step behind pushing `phase_success` through `seq`/`call`. -/
theorem close_bind {α β : Type} {d d' : Dist α} {f g : α → Dist β} {ε δ : ℝ}
    (hd : d.Valid) (hd' : d'.Valid) (hfg : ∀ a, (f a).Valid ∧ (g a).Valid)
    (he : Close d d' ε) (hc : ∀ a, Close (f a) (g a) δ) :
    Close (d.bind f) (d'.bind g) (ε + δ) := by
  sorry

/-- A `0.36 ≤ exact` success, transported across a `Close ε` bound with `ε ≤ 0.02`, still clears
`1/3`. The numeric cushion `0.36 − 0.333… > 0.02` is why `step_6_3_abstract` is stated at `0.36`
rather than at the raw `> 1/3` of `phase_success`. -/
theorem success_survives {α : Type} {d d' : Dist α} {ε : ℝ} (φ : α → ℝ)
    (hb : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) (h : Close d d' ε)
    (hexact : (0.36 : ℝ) ≤ d'.expect φ) (hε : ε ≤ 0.02) : (1 / 3 : ℝ) < d.expect φ := by
  have hb' := close_expect h φ hb
  rw [abs_sub_le_iff] at hb'
  linarith [hb'.2]

/-! ### Capped rejection sampling -/

/-- If each of `T` independent attempts rejects with probability `≤ r`, all of them reject with
probability `≤ r^T` (the capped-loop failure mass). -/
theorem reject_all_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) (fail : ℕ → ℝ)
    (hfail : ∀ k, 0 ≤ fail k ∧ fail k ≤ r) :
    (∏ k ∈ Finset.range T, fail k) ≤ r ^ T := by
  sorry

/-- With reject probability `≤ 1/2`, the capped-loop failure mass is `≤ (1/2)^T = 2^{-T}`. -/
theorem reject_tail_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (T : ℕ) :
    r ^ T ≤ (1 / 2 : ℝ) ^ T := pow_le_pow_left₀ hr0 hr T

open Classical in
/-- The capped rejection loop as a `Dist`: draw from `base`, return the draw if `acc` holds,
otherwise retry; after `T` failed draws return `dflt`. -/
noncomputable def cappedLoop {α : Type} (base : Dist α) (acc : α → Prop) (dflt : α) :
    ℕ → Dist α
  | 0 => Dist.pure dflt
  | T + 1 => base.bind fun a => if acc a then Dist.pure a else cappedLoop base acc dflt T

open Classical in
/-- **Capped rejection exactness.** For valid `base` with acceptance probability `s > 0`, the
capped loop is exactly the conditional law `base | acc` with mass `1 - (1-s)^T`, plus mass
`(1-s)^T` on `dflt`: for every test `ψ`,
`E[ψ] = (1 - (1-s)^T)/s · E_base[ψ 1_acc] + (1-s)^T ψ(dflt)`. -/
theorem capped_exact {α : Type} (base : Dist α) (hbase : base.Valid) (acc : α → Prop)
    (s : ℝ) (hs : base.prob acc = s) (hs0 : 0 < s) (dflt : α) (T : ℕ) (ψ : α → ℝ) :
    (cappedLoop base acc dflt T).expect ψ =
      (1 - (1 - s) ^ T) / s * base.expect (fun a => if acc a then ψ a else 0) +
        (1 - s) ^ T * ψ dflt := by
  sorry

/-- The capped loop is a probability distribution. -/
theorem valid_cappedLoop {α : Type} (base : Dist α) (hbase : base.Valid) (acc : α → Prop)
    (dflt : α) (T : ℕ) : (cappedLoop base acc dflt T).Valid := by
  sorry

/-! ### Wald-type expected-time sums -/

/-- Wald: with per-trial success `q`, `∑_k (1-q)^k · (q · c) = c` (expected cost of a geometric
number of trials each of cost proportional to its reaching probability). -/
theorem wald_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (c : ℝ) :
    ∑' k : ℕ, (1 - q) ^ k * (q * c) = c := by
  sorry

/-- Capped Wald: the cost of at most `T` i.i.d. trials, each reached with probability `(1-q)^k`,
is `≤ c/q`. -/
theorem wald_capped {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    (∑ k ∈ Finset.range T, (1 - q) ^ k) * c ≤ c / q := by
  sorry

end IntegerFactorization.Prob
