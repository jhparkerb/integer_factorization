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

namespace IntegerFactorization.Dist

open scoped ENNReal

variable {α β γ : Type}

/-! ### `Dist` combinators for the program bridge

`map`/`bind` algebra at the level of atom lists, the `ℝ≥0∞`-valued expectation `lexpect` (expected
running times live in `ℝ≥0∞`), and the bounded iterate `iter` (the law of a `while` loop). -/

@[simp] theorem map_pure (g : α → β) (a : α) : map g (pure a) = pure (g a) := rfl

theorem map_bind (g : β → γ) (d : Dist α) (f : α → Dist β) :
    map g (bind d f) = bind d fun a => map g (f a) := by
  simp [map, bind, List.map_flatMap, Function.comp_def]

theorem map_map (g : β → γ) (f : α → β) (d : Dist α) : map g (map f d) = map (g ∘ f) d := by
  simp [map]

@[simp] theorem map_id' (d : Dist α) : map (fun a => a) d = d := by
  simp [map]

theorem supp_map {f : α → β} {d : Dist α} {a : α} (h : d.Supp a) : (map f d).Supp (f a) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, by simp only [map, List.mem_map]; exact ⟨(w, a), hw, rfl⟩⟩

theorem valid_of_valid_map {f : α → β} {d : Dist α} (h : (map f d).Valid) : d.Valid := by
  refine ⟨fun x hx => ?_, ?_⟩
  · exact h.1 (x.1, f x.2) (by simp only [map, List.mem_map]; exact ⟨x, hx, rfl⟩)
  · have := h.2
    unfold mass at this ⊢
    rwa [expect_map] at this

theorem all_iff_supp {d : Dist α} {Q : α → Prop} : d.All Q ↔ ∀ a, d.Supp a → Q a :=
  ⟨fun h a ⟨w, hw⟩ => h (w, a) hw, fun h x hx => h x.2 ⟨x.1, hx⟩⟩

/-- `ℝ≥0∞`-valued expectation `∑ wᵢ f(xᵢ)` (for expected running times). -/
noncomputable def lexpect (d : Dist α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (d.atoms.map fun x => ENNReal.ofReal x.1 * f x.2).sum

theorem lexpect_add (d : Dist α) (f g : α → ℝ≥0∞) :
    d.lexpect (fun a => f a + g a) = d.lexpect f + d.lexpect g := by
  simp only [lexpect, mul_add, List.sum_map_add]

/-- `E[ofReal(φ) · B] = ofReal(E[φ]) · B` for nonnegative weights and `φ ≥ 0`. -/
theorem lexpect_ofReal_mul {d : Dist α} (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) {φ : α → ℝ}
    (hφ : ∀ a, 0 ≤ φ a) (B : ℝ≥0∞) :
    d.lexpect (fun a => ENNReal.ofReal (φ a) * B) = ENNReal.ofReal (d.expect φ) * B := by
  obtain ⟨l⟩ := d
  simp only [lexpect, expect] at hd ⊢
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : 0 ≤ x.1 := hd x (by simp)
    have hl : ∀ y ∈ l, 0 ≤ y.1 := fun y hy => hd y (by simp [hy])
    have hsum : 0 ≤ (l.map fun y => y.1 * φ y.2).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact mul_nonneg (hl y hy) (hφ _)
    simp only [List.map_cons, List.sum_cons]
    rw [ih hl, ENNReal.ofReal_add (mul_nonneg hx (hφ _)) hsum, ENNReal.ofReal_mul hx, add_mul,
      mul_assoc]

/-- The expectation of a constant under a probability distribution. -/
theorem lexpect_const {d : Dist α} (hd : d.Valid) (c : ℝ≥0∞) : d.lexpect (fun _ => c) = c := by
  have h := lexpect_ofReal_mul hd.1 (φ := fun _ => 1) (fun _ => zero_le_one) c
  have hm : d.expect (fun _ => 1) = 1 := hd.2
  simpa [hm] using h

theorem lexpect_mono {d : Dist α} {f g : α → ℝ≥0∞} (h : ∀ a, d.Supp a → f a ≤ g a) :
    d.lexpect f ≤ d.lexpect g := by
  simp only [lexpect]
  refine List.sum_le_sum fun x hx => ?_
  exact mul_le_mul_right (h x.2 ⟨x.1, hx⟩) _

/-- A bound on the support bounds the expectation (probability distributions). -/
theorem lexpect_le_of_le {d : Dist α} (hd : d.Valid) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a, d.Supp a → f a ≤ c) : d.lexpect f ≤ c :=
  (lexpect_mono h).trans (lexpect_const hd c).le

/-- `E[A + 1_P · B] = A + Pr[P] · B`. -/
theorem lexpect_add_indicator {d : Dist α} (hd : d.Valid) (P : α → Prop) [DecidablePred P]
    (A B : ℝ≥0∞) :
    d.lexpect (fun a => A + if P a then B else 0) = A + ENNReal.ofReal (d.prob P) * B := by
  classical
  rw [lexpect_add, lexpect_const hd]
  congr 1
  have h := lexpect_ofReal_mul hd.1 (φ := fun a => if P a then (1 : ℝ) else 0)
    (fun a => by split_ifs <;> norm_num) B
  unfold prob
  convert h using 3 with a
  · split_ifs <;> simp
  · congr 1; funext a; congr

open Classical in
/-- **The law of a bounded loop**: iterate the one-step law `step` while `cont` holds, at most `n`
times. `iter step cont n a` is the law of the state after running
`while cont do state ← step state` from `a`, truncated at `n` iterations (the truncation is never
reached when a counter variant of the loop is `≤ n`). -/
noncomputable def iter (step : α → Dist α) (cont : α → Prop) : ℕ → α → Dist α
  | 0, a => pure a
  | n + 1, a => if cont a then (step a).bind (iter step cont n) else pure a

@[simp] theorem iter_zero (step : α → Dist α) (cont : α → Prop) (a : α) :
    iter step cont 0 a = pure a := rfl

theorem iter_succ_of_cont {step : α → Dist α} {cont : α → Prop} {a : α} (h : cont a) (n : ℕ) :
    iter step cont (n + 1) a = (step a).bind (iter step cont n) := by
  simp [iter, h]

theorem iter_of_not_cont {step : α → Dist α} {cont : α → Prop} {a : α} (h : ¬ cont a) (n : ℕ) :
    iter step cont n a = pure a := by
  cases n <;> simp [iter, h]

/-- The iterate of valid steps is valid. -/
theorem valid_iter {step : α → Dist α} (cont : α → Prop) (hstep : ∀ a, (step a).Valid) (n : ℕ) :
    ∀ a, (iter step cont n a).Valid := by
  classical
  induction n with
  | zero => intro a; exact valid_pure a
  | succ n ih =>
    intro a
    by_cases h : cont a
    · rw [iter_succ_of_cont h]; exact valid_bind_all (hstep a) ih
    · rw [iter_of_not_cont h]; exact valid_pure a

end IntegerFactorization.Dist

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
  classical
  exact h _ fun a => by split_ifs <;> norm_num

/-- `Close` is preserved by `bind`, with errors adding: if `d` is `ε`-close to `d'` and each
continuation `f a` is `δ`-close to `g a`, then `d >>= f` is `(ε + δ)`-close to `d' >>= g`. This is
the compositional step behind pushing `phase_success` through `seq`/`call`. -/
theorem close_bind {α β : Type} {d d' : Dist α} {f g : α → Dist β} {ε δ : ℝ}
    (hd : d.Valid) (hd' : d'.Valid) (hfg : ∀ a, (f a).Valid ∧ (g a).Valid)
    (he : Close d d' ε) (hc : ∀ a, Close (f a) (g a) δ) :
    Close (d.bind f) (d'.bind g) (ε + δ) := by
  intro ψ hψ
  rw [Dist.expect_bind, Dist.expect_bind]
  have hF : ∀ a, 0 ≤ (f a).expect ψ ∧ (f a).expect ψ ≤ 1 := fun a =>
    ⟨Dist.expect_nonneg (hfg a).1.1 fun b _ => (hψ b).1,
      Dist.expect_le_mass (hfg a).1 fun b _ => (hψ b).2⟩
  have h1 := he (fun a => (f a).expect ψ) hF
  have hm : ∀ c : ℝ, d'.expect (fun _ => c) = c := fun c => by
    have h := Dist.expect_const_mul d' c (fun _ => (1 : ℝ))
    have hm1 : d'.expect (fun _ => (1 : ℝ)) = 1 := hd'.2
    simp only [mul_one] at h
    rw [h, hm1, mul_one]
  have hsub : d'.expect (fun a => (f a).expect ψ - (g a).expect ψ) =
      d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ) := by
    have h : (fun a => (f a).expect ψ - (g a).expect ψ) =
        fun a => (f a).expect ψ + (-1) * (g a).expect ψ := by
      funext a; ring
    rw [h, Dist.expect_add, Dist.expect_const_mul]
    ring
  have h2 : |d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ)| ≤ δ := by
    rw [← hsub, abs_le]
    have hb : ∀ a, |(f a).expect ψ - (g a).expect ψ| ≤ δ := fun a => hc a ψ hψ
    constructor
    · have h := Dist.expect_mono hd'.1 (φ := fun _ => -δ)
        (ψ := fun a => (f a).expect ψ - (g a).expect ψ) fun a _ => (abs_le.1 (hb a)).1
      rw [hm] at h
      exact h
    · have h := Dist.expect_mono hd'.1 (ψ := fun _ => δ)
        (φ := fun a => (f a).expect ψ - (g a).expect ψ) fun a _ => (abs_le.1 (hb a)).2
      rw [hm] at h
      exact h
  calc |d.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ)|
      = |(d.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (f a).expect ψ)) +
        (d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ))| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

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
  calc (∏ k ∈ Finset.range T, fail k) ≤ ∏ _k ∈ Finset.range T, r :=
        Finset.prod_le_prod₀ (fun k _ => (hfail k).1) fun k _ => (hfail k).2
    _ = r ^ T := by simp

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
  induction T with
  | zero => simp [cappedLoop]
  | succ T ih =>
    have hbind : (cappedLoop base acc dflt (T + 1)).expect ψ = base.expect
        (fun a => if acc a then ψ a else (cappedLoop base acc dflt T).expect ψ) := by
      show (base.bind _).expect ψ = _
      rw [Dist.expect_bind]
      congr 1; funext a
      split_ifs <;> simp
    set c := (cappedLoop base acc dflt T).expect ψ with hc
    have hsplit : (fun a => if acc a then ψ a else c) =
        fun a => (if acc a then ψ a else 0) + c * (1 - if acc a then (1 : ℝ) else 0) := by
      funext a; split_ifs <;> ring
    have hs' : base.expect (fun a => if acc a then (1 : ℝ) else 0) = s := hs
    rw [hbind, hsplit, Dist.expect_add, Dist.expect_const_mul, Dist.expect_one_sub hbase, hs', ih]
    field_simp
    ring

open Classical in
/-- The capped loop is a probability distribution. -/
theorem valid_cappedLoop {α : Type} (base : Dist α) (hbase : base.Valid) (acc : α → Prop)
    (dflt : α) (T : ℕ) : (cappedLoop base acc dflt T).Valid := by
  induction T with
  | zero => exact Dist.valid_pure dflt
  | succ T ih =>
    exact Dist.valid_bind_all hbase fun a => Dist.valid_ite (fun _ => Dist.valid_pure a)
      fun _ => ih

/-! ### Wald-type expected-time sums -/

/-- Wald: with per-trial success `q`, `∑_k (1-q)^k · (q · c) = c` (expected cost of a geometric
number of trials each of cost proportional to its reaching probability). -/
theorem wald_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (c : ℝ) :
    ∑' k : ℕ, (1 - q) ^ k * (q * c) = c := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith),
    show (1 : ℝ) - (1 - q) = q by ring]
  have hq : q ≠ 0 := hq0.ne'
  field_simp

/-- Capped Wald: the cost of at most `T` i.i.d. trials, each reached with probability `(1-q)^k`,
is `≤ c/q`. -/
theorem wald_capped {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    (∑ k ∈ Finset.range T, (1 - q) ^ k) * c ≤ c / q := by
  have hne : (1 - q) ≠ 1 := by intro h; linarith
  have hgeo : ∑ k ∈ Finset.range T, (1 - q) ^ k = (1 - (1 - q) ^ T) / q := by
    rw [geom_sum_eq hne]
    field_simp
    ring
  have hp : 0 ≤ (1 - q) ^ T := pow_nonneg (by linarith) T
  rw [hgeo, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq0]
  nlinarith only [hp, hc]

end IntegerFactorization.Prob
