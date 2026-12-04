module

public import IntegerFactorization.Sec6.FactorCostC

@[expose] public section

/-!
# `Factor`'s worst-case time `≤ C₁ N (log₂ N)³` (Step 1 of the proof of Theorem 1.1, PDF pp. 46–47)

Step 1 (PDF pp. 46–47): "Every call to `SingleSplit(N₂)` receives an odd composite integer
`N₂ > N_alg`, so either the `ParamsValid(N₂)` fallback or the interleaved background
trial-division thread halts deterministically within `C₀ N₂ (log₂ N₂)²` transitions on every coin
tape `ω ∈ {0,1}^ℕ`. Because every split replaces `N₂` by proper divisors `d*, N₂/d* ≥ 3`,
`Factor(N)` calls `SingleSplit` at most `log₂ N` times and halts deterministically within
`C₁ N (log₂ N)³` transitions for every `N ≥ 2`."

All bounds hold on every coin sequence. Operands are below `2^E`, `E = lg N + 1`.
* `time_singleSplitC_le`: `SingleSplit(N₂)` takes `≤ C E^C + 2 N₂ C E²`: the parameters
  (`polyLogC`), then the fallback (`≤ N₂` §2.1 `divmod`s) or the race, whose time is
  `2 · min(…) ≤ 2 ×` the background trial division (`RaceAdmissible`, PDF pp. 45, 49);
* `time_findDivC_le`: the search for `d*` of an item `N₂` takes
  `≤ 2^64 C E^8 + C E^C + 3 N₂ C E²` (the first term `B(N₂)`'s own computation, `detB_paramBCore`);
* `procC_time_le`: the worklist on `N₁` takes `≤ (2Ω(N₁) − 1)(ownT E + K)`, `K` a bound on the
  search for `d*` (the count of popped items of `procC_expTime_le`, Step 4, PDF p. 48);
* `factorC_time_le`: `T(Factor(N); ω) ≤ fQ E + 6 N C E³`, `fQ` a polynomial in `E`;
* `exists_factorC_time_le`: there is `C₁` with `T(Factor(N); ω) ≤ C₁ N (log₂ N)³` for every `N ≥ 2`
  and every `ω` (the polynomial part is `≤ c 2^E ≤ 4cN`).
-/

namespace IntegerFactorization

open Real Filter LapCost ArithmeticFunction
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- A polynomial is eventually below an exponential, with one constant for all `E`:
`E^k ≤ c · 2^E`. -/
theorem exists_pow_le_mul_two_pow (k : ℕ) : ∃ c : ℕ, ∀ E : ℕ, E ^ k ≤ c * 2 ^ E := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  refine ⟨⌈M⌉₊, fun E => ?_⟩
  have h1 : (E : ℝ) ^ k / 2 ^ E ≤ M := hM ⟨E, rfl⟩
  have h2 : (E : ℝ) ^ k ≤ M * 2 ^ E := by rwa [div_le_iff₀ (by positivity)] at h1
  have h3 : M * 2 ^ E ≤ (⌈M⌉₊ : ℝ) * 2 ^ E :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil M) (by positivity)
  exact_mod_cast h2.trans h3

/-- `2^{size N - 1} ≤ N` for `N ≥ 1`. -/
theorem two_pow_size_sub_one_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ (N.size - 1) ≤ N := by
  by_contra h
  push Not at h
  have h1 := Nat.size_le.2 h
  have h2 : 0 < N.size := Nat.size_pos.2 (by omega)
  omega

/-- `2^{lg N + 1} ≤ 4N` for `N ≥ 1`. -/
theorem two_pow_lg_succ_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ (lg N + 1) ≤ 4 * N := by
  have hs := two_pow_size_sub_one_le hN
  have h2 : 0 < N.size := Nat.size_pos.2 (by omega)
  have hlg : lg N = N.size := by unfold lg; omega
  calc 2 ^ (lg N + 1) = 2 ^ (N.size - 1) * 4 := by
        rw [hlg, show N.size + 1 = (N.size - 1) + 2 by omega, pow_add]; norm_num
    _ ≤ N * 4 := Nat.mul_le_mul_right 4 hs
    _ = 4 * N := by ring

/-- `lg N + 1 ≤ 3 log₂ N` for `N ≥ 2`. -/
theorem lg_succ_le_three_logb {N : ℕ} (hN : 2 ≤ N) : ((lg N + 1 : ℕ) : ℝ) ≤ 3 * logb 2 N := by
  have hs := two_pow_size_sub_one_le (by omega : 1 ≤ N)
  have h2 : 0 < N.size := Nat.size_pos.2 (by omega)
  have hlg : lg N = N.size := by unfold lg; omega
  have hk : ((N.size - 1 : ℕ) : ℝ) ≤ logb 2 N := by
    have : ((2 : ℝ) ^ (N.size - 1)) ≤ N := by exact_mod_cast hs
    calc ((N.size - 1 : ℕ) : ℝ) = logb 2 ((2 : ℝ) ^ (N.size - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ logb 2 N := Real.logb_le_logb_of_le (by norm_num) (by positivity) this
  have h1 : (1 : ℝ) ≤ logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]; exact_mod_cast hN
  have : ((N.size - 1 : ℕ) : ℝ) = N.size - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hlg]
  push_cast
  linarith

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-! ### Trial division and `SingleSplit` -/

/-- Trial division of `n < 2^E` by the candidates `ts` (each `≤ n`), with fallback `1`: one
§2.1 `divmod` per candidate. -/
theorem time_trialDiv_getD_le {n E : ℕ} (hE : 1 ≤ E) (hn : n < 2 ^ E) {ts : List ℕ}
    (hts : ∀ t ∈ ts, t ≤ n) (ω : ℕ → Bool) :
    (prim.trialDivC n ts >>=ᶜ fun o => Comp.pure (o.getD 1)).time ω ≤
      ((ts.length * (prim.C * E ^ 2) : ℕ) : ℕ∞) := by
  have htd := prim.detB_trialDivC hE hn hts
  have := Comp.time_bind_le (c := prim.trialDivC n ts) (f := fun o => Comp.pure (o.getD 1))
    (t₁ := ((ts.length * (prim.C * E ^ 2) : ℕ) : ℕ∞)) (t₂ := 0) htd.time
    (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω
  simpa using this

/-- `min{t ≥ 3 : t ∣ n}` by trial division, `n < 2^E`: at most `n` `divmod`s. -/
theorem time_minDivC_le {n E : ℕ} (hE : 1 ≤ E) (hn : n < 2 ^ E) (ω : ℕ → Bool) :
    (prim.minDivC n).time ω ≤ ((n * (prim.C * E ^ 2) : ℕ) : ℕ∞) := by
  unfold minDivC
  refine (prim.time_trialDiv_getD_le hE hn (ts := List.range' 3 (n - 3))
    (fun t ht => by rw [List.mem_range'_1] at ht; omega) ω).trans ?_
  exact_mod_cast Nat.mul_le_mul_right _ (by rw [List.length_range']; omega)

/-- The background thread of `SingleSplit(n)`, `n < 2^E`: at most `n` `divmod`s. -/
theorem time_bgC_le {n E : ℕ} (hE : 1 ≤ E) (hn : n < 2 ^ E) (ω : ℕ → Bool) :
    (prim.bgC n).time ω ≤ ((n * (prim.C * E ^ 2) : ℕ) : ℕ∞) := by
  unfold bgC
  refine (prim.time_trialDiv_getD_le hE hn (ts := oddList (n - 2))
    (fun t ht => by have := mem_oddList ht; omega) ω).trans ?_
  exact_mod_cast Nat.mul_le_mul_right _ (by rw [length_oddList]; omega)

/-- A `polyLogC` step on `N < 2^E`: time `≤ C (lg N)^C ≤ C E^C`. -/
theorem time_polyLogC_le {α : Type} {N E : ℕ}
    {k : StatedCost (prim.C * lg N ^ prim.C) (prim.C * lg N ^ prim.C)} (hE : 1 ≤ E)
    (hN : N < 2 ^ E) (v : α) (ω : ℕ → Bool) :
    (prim.polyLogC k v).time ω ≤ ((prim.C * E ^ prim.C : ℕ) : ℕ∞) :=
  ((detB_charge _ _ v).time ω).trans (by
    exact_mod_cast k.time_le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_le_of_lt hN hE) _)))

variable (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- **`SingleSplit(N)`, worst-case time** (Step 1, PDF p. 46: "either the `ParamsValid(N₂)`
fallback or the interleaved background trial-division thread halts deterministically within
`C₀ N₂ (log₂ N₂)²` transitions on every coin tape"): the parameters, then the fallback, or the
race, whose time `2 · min(…)` is at most twice the background thread's. -/
theorem time_singleSplitC_le [StatedStepCosts prim.C] {N E : ℕ} (hE : 1 ≤ E) (hN : N < 2 ^ E)
    (ω : ℕ → Bool) :
    (prim.singleSplitC fac N).time ω ≤
      ((prim.C * E ^ prim.C + 2 * (N * (prim.C * E ^ 2)) : ℕ) : ℕ∞) := by
  unfold singleSplitC paramsC
  refine (Comp.time_bind_le (t₂ := ((2 * (N * (prim.C * E ^ 2)) : ℕ) : ℕ∞))
    (prim.time_polyLogC_le hE hN _) (fun _ v _ ω' => ?_) ω).trans (by push_cast; exact le_rfl)
  split
  · rw [(raceAdmissible_race _ _ ω').2.1]
    calc 2 * min (loopTime _ ω') ((prim.bgC N).time ω') ≤ 2 * (prim.bgC N).time ω' :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le
      _ ≤ 2 * ((N * (prim.C * E ^ 2) : ℕ) : ℕ∞) :=
          mul_le_mul_of_nonneg_left (prim.time_bgC_le hE hN ω') zero_le
      _ = ((2 * (N * (prim.C * E ^ 2)) : ℕ) : ℕ∞) := by norm_cast
  · exact (prim.time_minDivC_le hE hN ω').trans (by norm_cast; omega)

/-- **The search for `d*`, worst-case time** (Definition 6.1 (2), PDF p. 45): `d* := min{t ≥ 3}`
for `N₂ ≤ N_alg`; otherwise `B(N₂)`, trial division by the odd `t ≤ min(B, N₂ − 2)`, and
`SingleSplit(N₂)`. -/
theorem time_findDivC_le [StatedStepCosts prim.C] {N2 E : ℕ} (hE : 1 ≤ E) (hN : N2 < 2 ^ E)
    (ω : ℕ → Bool) :
    (prim.findDivC fac N2).time ω ≤
      ((2 ^ 64 * (prim.C * E ^ 8) + prim.C * E ^ prim.C + 3 * (N2 * (prim.C * E ^ 2)) : ℕ) :
        ℕ∞) := by
  unfold findDivC
  split_ifs with hNa
  · clear hNa
    exact (prim.time_minDivC_le hE hN ω).trans (by norm_cast; omega)
  refine (Comp.time_bind_le
    (t₂ := ((prim.C * E ^ prim.C + 3 * (N2 * (prim.C * E ^ 2)) : ℕ) : ℕ∞))
    ((prim.detB_paramBCore (N := N2) (E := E) ⟨by omega, hE, hN⟩).time)
    (fun _ B _ ω' => ?_) ω).trans (by norm_cast; omega)
  have hts : ∀ t ∈ oddList (min B (N2 - 2)), t ≤ N2 := fun t ht => by
    have := mem_oddList ht; omega
  have htd := prim.detB_trialDivC hE hN hts
  have hlen : (oddList (min B (N2 - 2))).length * (prim.C * E ^ 2) ≤ N2 * (prim.C * E ^ 2) :=
    Nat.mul_le_mul_right _ (by rw [length_oddList]; omega)
  refine (Comp.time_bind_le
    (t₁ := (((oddList (min B (N2 - 2))).length * (prim.C * E ^ 2) : ℕ) : ℕ∞))
    (t₂ := ((prim.C * E ^ prim.C + 2 * (N2 * (prim.C * E ^ 2)) : ℕ) : ℕ∞))
    htd.time (fun _ o _ ω'' => ?_) ω').trans (by norm_cast; omega)
  rcases o with _ | d
  · exact prim.time_singleSplitC_le _ hE hN ω''
  · simp [Comp.time, Comp.pure]

/-! ### The worklist -/

/-- **The worklist, worst-case time** (Step 1, PDF pp. 46–47: "every split replaces `N₂` by
proper divisors …, `Factor(N)` calls `SingleSplit` at most `log₂ N` times"): by strong induction,
`T(procC N₁; ω) ≤ (2Ω(N₁) − 1) · (ownT E + K)` for every item `N₁ ≤ N` and every `ω`, with `K` a
bound on the search for `d*` of every item `≤ N` (the count `2Ω(N₁) − 1` of popped items is that
of `procC_expTime_le`). -/
theorem procC_time_le [StatedStepCosts prim.C] {N E : ℕ} (hE : 2 ≤ E) (hNE : N < 2 ^ E) (K : ℕ)
    (hfd : ∀ N2, N2 ≤ N → ∀ ω, (prim.findDivC fac N2).time ω ≤ K) :
    ∀ N1, N1 ≤ N → ∀ ω, (prim.procC fac N1).time ω ≤
      (((2 * cardFactors N1 - 1) * (prim.ownT E + K) : ℕ) : ℕ∞) := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  intro hN1 ω
  rw [procC]
  split_ifs with h3
  swap
  · simp [Comp.time, Comp.pure]
  have hN1E : N1 < 2 ^ E := lt_of_le_of_lt hN1 hNE
  have hΩ1 : 1 ≤ cardFactors N1 := cardFactors_pos_iff_one_lt.2 (by omega)
  obtain ⟨v, hv⟩ := prim.detB_ppExtC (by omega) (by omega : 2 ≤ N1) hN1E
  obtain ⟨n0, k0, hx, hpow, h2, hk, -⟩ := prim.out_ppExtC (by omega : 2 ≤ N1) (fun _ => false)
  rw [hv.out] at hx
  cases hx
  have hle : n0 ≤ N1 := (pow_facts hpow h2 hk).1
  have hn0E : n0 < 2 ^ E := lt_of_le_of_lt hle hN1E
  have hlgE : lg n0 ≤ E := lg_le_of_lt hn0E (by omega)
  set Kt := prim.ownT E + K with hKt
  set m := 2 * cardFactors N1 - 2 with hm
  refine (Comp.time_bind_le (t₁ := ((E * (prim.C * E ^ 4 + prim.C * E ^ 2) : ℕ) : ℕ∞))
    (t₂ := ((prim.C * E ^ 11 + (K + (prim.C * E ^ 2 + m * Kt)) : ℕ) : ℕ∞)) hv.time
    (fun ω' x hx' ω'' => ?_) ω).trans ?_
  · rw [hv.out] at hx'
    cases hx'
    simp only [h2, hle, and_self, ↓reduceDIte]
    refine (Comp.time_bind_le (t₁ := ((prim.C * E ^ 11 : ℕ) : ℕ∞))
      (t₂ := ((K + (prim.C * E ^ 2 + m * Kt) : ℕ) : ℕ∞))
      (fun ω => ((prim.aks n0 h2).detB.time ω).trans
        (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlgE 11)))
      (fun ω₁ isP hisP ω₂ => ?_) ω'').trans (by push_cast; exact le_rfl)
    rw [DetCost.out_run] at hisP
    cases hisP
    split_ifs with hP
    · simp [Comp.time, Comp.pure]
    refine (Comp.time_bind_le (t₁ := (K : ℕ∞)) (t₂ := ((prim.C * E ^ 2 + m * Kt : ℕ) : ℕ∞))
      (hfd n0 (le_trans hle hN1)) (fun ω₃ d hd ω₄ => ?_) ω₂).trans (by push_cast; exact le_rfl)
    have hdle : d ≤ n0 := by
      have := prim.allOut_findDivC_le fac n0 ω₃ d hd
      rwa [max_eq_right (by omega)] at this
    have hdv := prim.detB_dvdC_nat (by omega) hdle hn0E
    refine (Comp.time_bind_le (t₁ := ((prim.C * E ^ 2 : ℕ) : ℕ∞)) (t₂ := ((m * Kt : ℕ) : ℕ∞))
      hdv.time (fun ω₅ ok hok ω₆ => ?_) ω₄).trans (by push_cast; exact le_rfl)
    rw [hdv.out] at hok
    cases hok
    split_ifs with hd'
    swap
    · simp [Comp.time, Comp.pure]
    obtain ⟨hd1, hdn, hok'⟩ := hd'
    have hdn' : d < n0 := hdn
    have hdvd : d ∣ n0 := Int.natCast_dvd_natCast.1 (of_decide_eq_true hok')
    have hqlt : n0 / d < N1 := lt_of_lt_of_le (Nat.div_lt_self (by omega) hd1) hle
    have hq1 : 1 < n0 / d := by
      rcases Nat.lt_or_ge 1 (n0 / d) with h | h
      · exact h
      · exfalso
        have := Nat.div_mul_cancel hdvd
        interval_cases h' : n0 / d <;> omega
    set Td := (2 * cardFactors d - 1) * Kt
    set Tq := (2 * cardFactors (n0 / d) - 1) * Kt
    have hpass : ∀ (acc : List ℕ) ω, (prim.procC fac d >>=ᶜ fun a =>
        prim.procC fac (n0 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b)).time ω ≤
          ((Td + Tq : ℕ) : ℕ∞) := by
      intro acc ω
      have := Comp.time_bind_le (c := prim.procC fac d)
        (f := fun a => prim.procC fac (n0 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b))
        (t₁ := Td) (t₂ := Tq) (ih d (by omega) (by omega)) (fun _ a _ ω' =>
        (Comp.time_bind_le (c := prim.procC fac (n0 / d))
          (f := fun b => Comp.pure (acc ++ a ++ b)) (t₁ := Tq) (t₂ := 0)
          (ih _ hqlt (by omega)) (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω').trans
          (by simp)) ω
      exact this.trans (by push_cast; rfl)
    refine (Comp.time_iterate_le _ (fun _ => True) (fun _ => ((Td + Tq : ℕ) : ℕ∞))
      (fun _ _ _ _ _ _ => trivial) (fun _ acc _ ω => hpass acc ω)
      (List.range k0) [] trivial ω₆).trans ?_
    rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
    -- `k₀ (2Ω(d) − 1 + 2Ω(N₂/d) − 1) ≤ 2Ω(N₁) − 2`
    have hΩd : 1 ≤ cardFactors d := cardFactors_pos_iff_one_lt.2 hd1
    have hΩq : 1 ≤ cardFactors (n0 / d) := cardFactors_pos_iff_one_lt.2 hq1
    have hΩn0 : cardFactors n0 = cardFactors d + cardFactors (n0 / d) := by
      rw [← cardFactors_mul (by omega) (by omega), Nat.mul_div_cancel' hdvd]
    have hΩN1 : cardFactors N1 = k0 * cardFactors n0 := by rw [← hpow, cardFactors_pow]
    have hcount : k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1)) ≤ m := by
      have : k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1)) + 2 * k0 =
          2 * cardFactors N1 := by
        rw [hΩN1, hΩn0]
        have e : (2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1) + 2 =
            2 * (cardFactors d + cardFactors (n0 / d)) := by omega
        calc _ = k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1) + 2) := by ring
          _ = _ := by rw [e]; ring
      omega
    have : k0 * (Td + Tq) ≤ m * Kt := by
      calc k0 * (Td + Tq) =
            (k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1))) * Kt := by
            simp only [Td, Tq]; ring
        _ ≤ m * Kt := Nat.mul_le_mul_right _ hcount
    exact_mod_cast this
  · -- `E C E⁴ + C E¹¹ + K + C E² + m Kt = (m + 1) Kt`
    have h1 : 2 * cardFactors N1 - 1 = m + 1 := by omega
    rw [h1]
    have : E * (prim.C * E ^ 4 + prim.C * E ^ 2) +
        (prim.C * E ^ 11 + (K + (prim.C * E ^ 2 + m * Kt))) =
        (m + 1) * Kt := by
      simp only [hKt, ownT]; ring
    rw [← this]
    push_cast
    exact le_rfl

/-! ### `Factor(N)` -/

/-- The polynomial part of the bound on `Factor(N)` (operands below `2^E`): stripping `2`, the
own steps of the `< 2E` popped items with the parameters of their searches for `d*`, and
step (3). -/
def fQ (E : ℕ) : ℕ :=
  E * (prim.C * E ^ 2) +
    2 * E * (prim.ownT E + (2 ^ 64 * (prim.C * E ^ 8) + prim.C * E ^ prim.C)) +
    (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)))

theorem fQ_le {E : ℕ} (hE : 1 ≤ E) : prim.fQ E ≤ 2 ^ 66 * prim.C * E ^ (prim.C + 12) := by
  have h3 := pow_le_pow_of hE (show 3 ≤ prim.C + 12 by omega)
  have h4 := pow_le_pow_of hE (show 4 ≤ prim.C + 12 by omega)
  have h5 := pow_le_pow_of hE (show 5 ≤ prim.C + 12 by omega)
  have h6 := pow_le_pow_of hE (show 6 ≤ prim.C + 12 by omega)
  have h9 := pow_le_pow_of hE (show 9 ≤ prim.C + 12 by omega)
  have h12 := pow_le_pow_of hE (show 12 ≤ prim.C + 12 by omega)
  have hc := pow_le_pow_of hE (show prim.C + 1 ≤ prim.C + 12 by omega)
  have e : prim.fQ E = 3 * (prim.C * E ^ 3) + 2 * (prim.C * E ^ 4) + 2 * (prim.C * E ^ 5) +
      2 * (prim.C * E ^ 6) + 2 ^ 65 * (prim.C * E ^ 9) + 3 * (prim.C * E ^ 12) +
      2 * (prim.C * E ^ (prim.C + 1)) := by
    unfold fQ ownT; ring
  rw [e]
  have := Nat.mul_le_mul_left prim.C h3
  have := Nat.mul_le_mul_left prim.C h4
  have := Nat.mul_le_mul_left prim.C h5
  have := Nat.mul_le_mul_left prim.C h6
  have := Nat.mul_le_mul_left prim.C h9
  have := Nat.mul_le_mul_left prim.C h12
  have := Nat.mul_le_mul_left prim.C hc
  nlinarith

/-- **`Factor(N)`, worst-case time** (Step 1, PDF pp. 46–47), `E = lg N + 1`: on every coin
sequence, `T(Factor(N); ω) ≤ fQ E + 6 N C E³`. -/
theorem factorC_time_le [StatedStepCosts prim.C] {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Bool) :
    (prim.factorC N).time ω ≤
      ((prim.fQ (lg N + 1) + 6 * (N * (prim.C * (lg N + 1) ^ 3)) : ℕ) : ℕ∞) := by
  set E := lg N + 1 with hEdef
  have hE : 2 ≤ E := by have := one_le_lg N; omega
  have hlgE : lg N ≤ E := by omega
  have hNE : N < 2 ^ E := lt_of_lt_of_le (LapCost.lt_two_pow_lg N)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen : (facList N).length ≤ E := by
    have h1 := length_facList_le N
    have h2 := two_pow_cardFactors_le hN
    have : cardFactors N < E :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h2 hNE)
    omega
  rw [factorC_eq]
  split_ifs with hNa
  · -- step (1): `lg N` trial-division passes, then step (3)
    unfold baseC
    refine (Comp.time_bind_le (t₁ := (((List.range (lg N)).map
        fun _ => ((N * (prim.C * E ^ 2) : ℕ) : ℕ∞)).sum))
      (t₂ := ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℕ∞))
      (fun ω => Comp.time_iterate_le _ (fun s => s.1 ≤ N)
        (fun _ => ((N * (prim.C * E ^ 2) : ℕ) : ℕ∞)) (fun u s hs ω s' hs' => ?_)
        (fun u s hs ω => ?_) _ _ le_rfl ω) (fun ω' s hs ω'' => ?_) ω).trans ?_
    · rw [prim.out_basePass] at hs'
      cases hs'
      unfold baseStep
      split_ifs
      · exact hs
      · split
        · exact le_trans (Nat.div_le_self _ _) hs
        · exact hs
    · unfold basePass
      split_ifs with h1
      · simp [Comp.time, Comp.pure]
      · have hts : ∀ t ∈ List.range' 2 (s.1 - 1), t ≤ s.1 := fun t ht => by
          rw [List.mem_range'_1] at ht; omega
        have htd := prim.detB_trialDivC (by omega) (lt_of_le_of_lt hs hNE) hts
        refine (Comp.time_bind_le (t₂ := 0) htd.time
          (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω).trans ?_
        simp only [add_zero, List.length_range']
        exact_mod_cast Nat.mul_le_mul_right _ (by omega)
    · rw [Comp.out_iterate_foldl _ (fun _ s => baseStep s) (prim.out_basePass)] at hs
      cases hs
      obtain ⟨hp, hprod⟩ := baseFold_spec hN
      obtain ⟨w, hw⟩ := prim.detB_finishC (by omega) hN hNE hp hprod
      exact hw.time ω''
    · rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
      have : lg N * (N * (prim.C * E ^ 2)) + (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)))
          ≤ prim.fQ E + 6 * (N * (prim.C * E ^ 3)) := by
        have h1 : lg N * (N * (prim.C * E ^ 2)) ≤ E * (N * (prim.C * E ^ 2)) :=
          Nat.mul_le_mul_right _ hlgE
        have h2 : E * (N * (prim.C * E ^ 2)) = N * (prim.C * E ^ 3) := by ring
        unfold fQ
        omega
      exact_mod_cast this
  · -- step (2): strip `2`, the worklist; step (3)
    obtain ⟨v, hv⟩ := prim.detB_strip2C hE hN hNE
    obtain ⟨m, k, hmk, hprod, hodd⟩ := prim.out_strip2C hN (fun _ => false)
    rw [hv.out] at hmk
    cases hmk
    have hmN : m ≤ N := by rw [← hprod]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hm1 : 1 ≤ m := by obtain ⟨j, rfl⟩ := hodd; omega
    have hΩm : cardFactors m < E := by
      have h2 := two_pow_cardFactors_le hm1
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h2.trans hmN) hNE)
    set Kfd := 2 ^ 64 * (prim.C * E ^ 8) + prim.C * E ^ prim.C + 3 * (N * (prim.C * E ^ 2))
      with hKfd
    have hfd : ∀ N2, N2 ≤ N → ∀ ω, (prim.findDivC (prim.facBelow N) N2).time ω ≤ Kfd :=
      fun N2 hN2 ω => (prim.time_findDivC_le _ (by omega) (lt_of_le_of_lt hN2 hNE) ω).trans
        (by have := Nat.mul_le_mul_right (prim.C * E ^ 2) hN2; rw [hKfd]; norm_cast; omega)
    have hpc := prim.procC_time_le (prim.facBelow N) hE hNE Kfd hfd m hmN
    refine (Comp.time_bind_le (t₁ := ((E * (prim.C * E ^ 2) : ℕ) : ℕ∞))
      (t₂ := ((((2 * cardFactors m - 1) * (prim.ownT E + Kfd)) +
        (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4))) : ℕ) : ℕ∞)) hv.time
      (fun ω' x hx ω'' => ?_) ω).trans ?_
    · rw [hv.out] at hx
      cases hx
      refine (Comp.time_bind_le (t₁ := (((2 * cardFactors m - 1) * (prim.ownT E + Kfd) : ℕ) :
        ℕ∞)) (t₂ := ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℕ∞))
        hpc (fun ω₁ O hO ω₂ => ?_) ω'').trans (by push_cast; exact le_rfl)
      obtain ⟨hp, hpr⟩ := prim.allOut_procC _ m hodd ω₁ O hO
      have hp' : ∀ p ∈ List.replicate k 2 ++ O, p.Prime := by
        intro p hp'
        rcases List.mem_append.1 hp' with h | h
        · rw [List.eq_of_mem_replicate h]; exact Nat.prime_two
        · exact hp p h
      have hprod' : (List.replicate k 2 ++ O).prod = N := by
        rw [List.prod_append, List.prod_replicate, hpr, ← hprod, mul_comm]
      obtain ⟨w, hw⟩ := prim.detB_finishC (by omega) hN hNE hp' hprod'
      exact hw.time ω₂
    · have hc : 2 * cardFactors m - 1 ≤ 2 * E := by omega
      have : E * (prim.C * E ^ 2) + ((2 * cardFactors m - 1) * (prim.ownT E + Kfd) +
          (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)))) ≤
          prim.fQ E + 6 * (N * (prim.C * E ^ 3)) := by
        have h1 := Nat.mul_le_mul_right (prim.ownT E + Kfd) hc
        have h2 : 2 * E * (prim.ownT E + Kfd) =
            2 * E * (prim.ownT E + (2 ^ 64 * (prim.C * E ^ 8) + prim.C * E ^ prim.C))
            + 6 * (N * (prim.C * E ^ 3)) := by rw [hKfd]; ring
        unfold fQ
        omega
      exact_mod_cast this

end Primitives

/-- **Step 1 of the proof of Theorem 1.1, the worst-case time** (PDF pp. 46–47): "`Factor(N)` …
halts deterministically within `C₁ N (log₂ N)³` transitions for every `N ≥ 2`": one constant
`C₁` such that on every coin sequence `ω`, `T(Factor(N); ω) ≤ C₁ N (log₂ N)³`. -/
theorem exists_factorC_time_le (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ C₁ : ℝ, ∀ N, 2 ≤ N → ∀ ω, ((prim.factorC N).time ω : ℝ≥0∞) ≤
      ENNReal.ofReal (C₁ * N * logb 2 N ^ 3) := by
  obtain ⟨c, hc⟩ := exists_pow_le_mul_two_pow (prim.C + 12)
  refine ⟨2 ^ 68 * prim.C * c + 162 * prim.C, fun N hN ω => ?_⟩
  have hT := prim.factorC_time_le (by omega : 1 ≤ N) ω
  set E := lg N + 1
  have hE : 1 ≤ E := by omega
  -- the polynomial part: `fQ E ≤ 16 C E^{C+12} ≤ 16 C c 2^E ≤ 64 C c N`
  have hQ : prim.fQ E ≤ 2 ^ 68 * prim.C * c * N := by
    have h1 := prim.fQ_le hE
    have h2 := Nat.mul_le_mul_left (2 ^ 66 * prim.C) (hc E)
    have h3 := Nat.mul_le_mul_left (2 ^ 66 * prim.C * c) (two_pow_lg_succ_le (by omega : 1 ≤ N))
    calc prim.fQ E ≤ 2 ^ 66 * prim.C * E ^ (prim.C + 12) := h1
      _ ≤ 2 ^ 66 * prim.C * (c * 2 ^ E) := h2
      _ = 2 ^ 66 * prim.C * c * 2 ^ E := by ring
      _ ≤ 2 ^ 66 * prim.C * c * (4 * N) := h3
      _ = 2 ^ 68 * prim.C * c * N := by ring
  have hL1 : (1 : ℝ) ≤ logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]; exact_mod_cast hN
  have hEL : (E : ℝ) ≤ 3 * logb 2 N := lg_succ_le_three_logb hN
  have hL3 : (1 : ℝ) ≤ logb 2 N ^ 3 := one_le_pow₀ hL1
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hE3 : (E : ℝ) ^ 3 ≤ 27 * logb 2 N ^ 3 := by
    calc (E : ℝ) ^ 3 ≤ (3 * logb 2 N) ^ 3 := pow_le_pow_left₀ hE0 hEL 3
      _ = 27 * logb 2 N ^ 3 := by ring
  have hreal : ((prim.fQ E + 6 * (N * (prim.C * E ^ 3)) : ℕ) : ℝ) ≤
      (2 ^ 68 * prim.C * c + 162 * prim.C) * N * logb 2 N ^ 3 := by
    have hQ' : (prim.fQ E : ℝ) ≤ 2 ^ 68 * prim.C * c * N := by exact_mod_cast hQ
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hC0 : (0 : ℝ) ≤ prim.C := by positivity
    have hc0 : (0 : ℝ) ≤ c := by positivity
    push_cast
    have a1 : 2 ^ 68 * (prim.C : ℝ) * c * N ≤ 2 ^ 68 * prim.C * c * N * logb 2 N ^ 3 :=
      le_mul_of_one_le_right (by positivity) hL3
    have a2 : 6 * ((N : ℝ) * (prim.C * E ^ 3)) ≤ 162 * prim.C * N * logb 2 N ^ 3 := by
      have := mul_le_mul_of_nonneg_left hE3 (show (0 : ℝ) ≤ 6 * N * prim.C by positivity)
      linarith
    linarith
  calc ((prim.factorC N).time ω : ℝ≥0∞)
      ≤ (((prim.fQ E + 6 * (N * (prim.C * E ^ 3)) : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.2 hT
    _ = ENNReal.ofReal ((prim.fQ E + 6 * (N * (prim.C * E ^ 3)) : ℕ) : ℝ) := by
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 ^ 68 * prim.C * c + 162 * prim.C) * N * logb 2 N ^ 3) :=
        ENNReal.ofReal_le_ofReal hreal

end IntegerFactorization
