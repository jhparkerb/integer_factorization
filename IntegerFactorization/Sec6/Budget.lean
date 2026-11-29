import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Asymp.LNotation

/-!
# §6 Steps 2 and 4: workspace and expected-time budgets (PDF pp. 47–49) —
items T6.2, T6.4 (depth 1)

Both bounds are proved by strong induction (`strong_induction_closure3`, two recursion scales:
`Factor` on `M ≤ √N/2` from Step 3(b) and on `M ≤ N^{1/10}` from the descent trees). The
per-procedure cost statements are the skeleton steps:

| step | paper | bound |
|---|---|---|
| `step_6_4_base` | Step 1 (`C₁ N (log₂N)³`) | `E[T(N)] < ∞` for every `N ≥ 2` |
| `step_6_4_factor` | Step 4 ¶2 (worklist) | `L(19) + 2 log₂N · (C₀ + max E[T_SingleSplit(N₂)])` |
| `step_6_4_singleSplit` | Step 4 ¶3 (Wald; program: D9a) | `L(1) + 6 · E[T_phase(N)]` |
| `step_6_4_phase` | Step 4 bullets |
`L(91) + L(21.2)·max_{M ≤ √N/2} E[T(M)] + L(21.2)·max E[T_DescentTree]` |
| `lemma_4_6_1` (existing) | L4.6(1) |
`E[T_DescentTree] ≤ e^{(ln ln N)²} L(2.06) ((log₂N)^K + max_{M ≤ N^{1/10}} E[T(M)])` |

and the same for space (`step_6_2_*`), with `L(37.4)` for the phase workspace.

**Exponents with the frame-seek charges of the cost model `Model/Prog.lean`.** The paper's Step 4
has `L(55)` for Gaussian elimination; in the frame-local RAM every statement is also charged the
current frame size (`R_tot² ≈ L(36.2)` bits for the matrix), giving `L(90.5)`; Step 3 bookkeeping
costs `M_cap · L(37) = L(58)`. Hence `91` for the non-recursive part of a phase. The coefficient
`21.2` bounds both `2 M_cap` and `2 r₀ M_cap` (`M_cap = ⌈8 R_tot e^{3.1 Λ̂}⌉`,
`R_tot ≤ 4 d B ≈ L(18)`). All three recursion terms close: `92 < 104`, `21.4 + 104·2^{-1/3} < 104`,
`24 + 104·10^{-1/3} < 104` (`runtime_constants_close`); for space `37.6 < 38` and
`38·2^{-1/3} < 38` (`space_constants_close`).
-/

namespace IntegerFactorization

open Model Real Filter
open scoped ENNReal

namespace FactorProgram

variable (fp : FactorProgram)

/-- `max_{2 ≤ M ≤ X} E[T_Factor(M)]`. -/
noncomputable def supTime (X : ℝ) : ℝ≥0∞ :=
  ⨆ (M : ℕ) (_ : 2 ≤ M ∧ (M : ℝ) ≤ X), fp.factorP.expTime [(M : ℤ)]

/-- `max_{2 ≤ M ≤ X} S_Factor(M)`. -/
noncomputable def supSpace (X : ℝ) : ℝ≥0∞ :=
  ⨆ (M : ℕ) (_ : 2 ≤ M ∧ (M : ℝ) ≤ X), (fp.factorP.worstSpace [(M : ℤ)] : ℝ≥0∞)

/-- Inputs of `DescentTree` inside an outer phase for the parameters `P`.

**Owner decision (2026-11-27, round 3b): the `q₀ ∈ P₀(g₀,g₁)` restriction (`rootPrimes`).**
`DescentTree` is called on every root prime `q₀ ∈ A_m ∪ B_m ⊆ P.rootPrimes C.g₀ C.g₁`
(`Phase.trialLaw`), and the Lemma 4.6(1) tree-size bound holds on all of `P₀(g₀,g₁)` (the paper's
proof uses only `q₀ ≤ Q₀`, not rational goodness). The round-2 restriction to `goodRootPrimes` did
not cover the phase's calls; this replaces it with `rootPrimes` so `step_6_4_phase`/`step_6_2_phase`
(bounded by `descTime`/`descSpace`) are discharged by `lemma_4_6_1` on every call. Enlarging the
descent-input set only raises the suprema `descTime`/`descSpace`, which the already-proved
`step_6_4_rec`/`step_6_2_rec` consume as upper bounds via `lemma_4_6_1` (now also stated over
`rootPrimes`), so they keep compiling.

**Entry convention (round 3b).** `DescentTree` is entered from its frame (`descentFrame`): the
variable-length input word in array `0`, so the cost is the frame-started `expTimeFr`/`worstSpaceFr`
from `⟨[], [x]⟩` (`= descentFrame C q₀ c₁ c₂` when `x = descentInput C q₀ c₁ c₂`). -/
def DescIn (P : Params) (x : List ℤ) : Prop :=
  ∃ (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec), C.P = P ∧ C.Hyp ∧ c₁ ∈ C.LNBt ∧ c₂ ∈ C.LNBt ∧
    q₀ ∈ P.rootPrimes C.g₀ C.g₁ ∧ x = descentInput C q₀ c₁ c₂

/-- `max E[T_DescentTree]` over the descent inputs for `P` (frame-started from array `0`). -/
noncomputable def descTime (P : Params) : ℝ≥0∞ :=
  ⨆ (x : List ℤ) (_ : DescIn P x), fp.descentP.expTimeFr ⟨[], [x]⟩

/-- `max S_DescentTree` over the descent inputs for `P` (frame-started from array `0`). -/
noncomputable def descSpace (P : Params) : ℝ≥0∞ :=
  ⨆ (x : List ℤ) (_ : DescIn P x), (fp.descentP.worstSpaceFr ⟨[], [x]⟩ : ℝ≥0∞)

end FactorProgram

/-- The inputs on which `Factor` calls `SingleSplit` for large `N` (as in `step_6_3`). -/
def SSInput (pp : ParamProgs) (N : ℕ) : Prop :=
  Odd N ∧ ¬ N.Prime ∧ ¬ IsPrimePow N ∧ ∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p

/-! ### Analytic helpers -/

theorem L13_le_L13 {x y c : ℝ} (hx1 : 1 ≤ x) (hx : exp 1 ≤ log x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    L13 x c ≤ L13 y c := by
  have hy : exp 1 ≤ log y := le_trans hx (log_le_log (by linarith) hxy)
  unfold L13
  rw [← Lam_eq_Lambda13 hx, ← Lam_eq_Lambda13 hy]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (Lam_mono hx1 hxy) hc)

theorem exp_loglog_sq_mono {x y : ℝ} (hx1 : 1 ≤ x) (hx : exp 1 ≤ log x) (hxy : x ≤ y) :
    exp (log (log x) ^ 2) ≤ exp (log (log y) ^ 2) := by
  have hl : 0 < log x := lt_of_lt_of_le (exp_pos 1) hx
  have h1 : log x ≤ log y := log_le_log (by linarith) hxy
  have h0 : 0 ≤ log (log x) := log_nonneg (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hx)
  have h2 : log (log x) ≤ log (log y) := log_le_log hl h1
  exact exp_le_exp.2 (pow_le_pow_left₀ h0 h2 2)

/-- `(log₂ x)^K ≤ L_N[1/3, δ]` uniformly for `2 ≤ x ≤ N`, eventually in `N`. -/
theorem logb_rpow_le_L13 (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, 2 ≤ x → x ≤ N → logb 2 (x : ℝ) ^ K ≤ exp (δ * Lambda13 N) := by
  set k := ⌈max K 0⌉₊
  filter_upwards [polylog_le_L13 (2 ^ k) k hδ] with N hN x hx hxN
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxN' : (x : ℝ) ≤ N := by exact_mod_cast hxN
  have hx1 : 1 ≤ logb 2 (x : ℝ) := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hx2
  have hl2 := Real.log_two_gt_d9
  have hlN : logb 2 (x : ℝ) ≤ 2 * (log N + 1) := by
    have hlx : log (x : ℝ) ≤ log N := log_le_log (by linarith) hxN'
    have hl0 : 0 ≤ log (x : ℝ) := log_nonneg (by linarith)
    rw [logb, div_le_iff₀ (by linarith)]
    nlinarith
  calc logb 2 (x : ℝ) ^ K ≤ logb 2 (x : ℝ) ^ (k : ℝ) :=
        rpow_le_rpow_of_exponent_le hx1 (le_trans (le_max_left _ _) (Nat.le_ceil _))
    _ = logb 2 (x : ℝ) ^ k := rpow_natCast _ _
    _ ≤ (2 * (log N + 1)) ^ k := pow_le_pow_left₀ (by linarith) hlN k
    _ = 2 ^ k * (log N + 1) ^ k := mul_pow _ _ _
    _ ≤ _ := hN

/-! ### Compactness: halting on every ω ⇒ finite expected time and worst-case space -/

/-- **Compactness lemma (round 3b).** If `Factor(N)` halts on *every* coin sequence `ω`, then its
expected time and worst-case space are finite. `Prog.run` reads coins sequentially (`exec` consumes
`ω` at strictly increasing indices) and reads only finitely many before halting; so halting on every
`ω ∈ {0,1}^ℕ` bounds, by compactness of the coin space, the halting time uniformly — hence the space
and the number of coins read — making `expTime` (an integral of a bounded function) and `worstSpace`
(a supremum of a bounded function) finite.

This is the mechanism of the paper's `C_time, C_sp < ∞` (Step 1 ⇒ Steps 2, 4): on every `ω` the
phase cap `⌈3 ln N⌉` (`⌈3 L̂₁⌉` in the program, D9a, to be undone per owner decision
2026-11-27) with the deterministic trial-division fallback halts the machine, bounding time
and space on every coin sequence (owner note). The measure/topology content is the one new
obligation (`sorry`) behind `step_6_4_base`/`step_6_2_base`. -/
theorem expTime_worstSpace_lt_top_of_halts {p : Prog} {x : List ℤ}
    (h : ∀ ω, (p.run x ω).isSome) :
    p.expTime x < ⊤ ∧ (p.worstSpace x : ℝ≥0∞) < ⊤ := by
  classical
  obtain ⟨B, hB⟩ := Model.Prog.exists_run_congr_prefix p x h
  let ext : (Fin B → Bool) → (ℕ → Bool) := fun f i => if hi : i < B then f ⟨i, hi⟩ else false
  have hext : ∀ ω : ℕ → Bool, p.run x ω = p.run x (ext fun i => ω i) := fun ω =>
    hB _ _ fun i hi => by simp [ext, hi]
  let T : ℕ∞ := Finset.univ.sup fun f => p.time x (ext f)
  let S : ℕ∞ := Finset.univ.sup fun f => p.space x (ext f)
  have hfin : ∀ ω, (p.run x ω).isSome := h
  have hT : T < ⊤ := by
    refine (Finset.sup_lt_iff (by simp)).2 fun f _ => ?_
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hfin (ext f))
    simp [Model.Prog.time, hr]
  have hS : S < ⊤ := by
    refine (Finset.sup_lt_iff (by simp)).2 fun f _ => ?_
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hfin (ext f))
    simp [Model.Prog.space, hr]
  have htime : ∀ ω, p.time x ω ≤ T := fun ω => by
    have : p.time x ω = p.time x (ext fun i => ω i) := by simp only [Model.Prog.time, hext ω]
    rw [this]
    exact Finset.le_sup (f := fun f => p.time x (ext f)) (b := fun i => ω i) (Finset.mem_univ _)
  have hspace : ∀ ω, p.space x ω ≤ S := fun ω => by
    have : p.space x ω = p.space x (ext fun i => ω i) := by simp only [Model.Prog.space, hext ω]
    rw [this]
    exact Finset.le_sup (f := fun f => p.space x (ext f)) (b := fun i => ω i) (Finset.mem_univ _)
  have : MeasureTheory.IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
  refine ⟨?_, ?_⟩
  · calc p.expTime x ≤ ∫⁻ _, (T : ℝ≥0∞) ∂coinMeasure :=
          MeasureTheory.lintegral_mono fun ω => ENat.toENNReal_le.2 (htime ω)
      _ = T := by simp
      _ < ⊤ := by exact_mod_cast hT
  · have : p.worstSpace x ≤ S := iSup_le hspace
    have h2 : p.worstSpace x < ⊤ := lt_of_le_of_lt this hS
    exact_mod_cast h2

/-! ### T6.4 skeleton steps -/

/-- **T6.4 step (base).** Every expected running time is finite (the paper's `C_time < ∞`).
**Derived (round 3b)** from `step_6_1` (halting on every coin sequence) by the compactness lemma
`expTime_worstSpace_lt_top_of_halts`. -/
theorem step_6_4_base (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → (factorProgram pp).factorP.expTime [(N : ℤ)] < ⊤ := by
  intro N hN
  have h : ∀ ω, ((factorProgram pp).factorP.run [(N : ℤ)] ω).isSome := by
    intro ω
    obtain ⟨r, hr, -⟩ := step_6_1_prog pp K hpp N hN ω
    rw [hr]; rfl
  exact (expTime_worstSpace_lt_top_of_halts h).1

/-- **T6.4 step (worklist, `Factor` Steps 1–3).** `SingleSplit` is called at most `log₂ N` times
and at most `2 log₂ N` worklist items are popped; preprocessing, perfect-power tests, AKS and
trial division up to `B(N₂) ≤ 2B(N)` cost `L(19)`; calls `SingleSplit(N₂)` with `N₂ ≤ N₀` cost
at most a constant `C₀`. -/
theorem step_6_4_factor (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N : ℕ, max N₀ N₁ < N →
      (factorProgram pp).factorP.expTime [(N : ℤ)] ≤ ENNReal.ofReal (L13 N 19) +
        ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
            (factorProgram pp).singleSplitP.expTime [(N₂ : ℤ)]) := by
  sorry

/-- **T6.4 step (`SingleSplit`).** Parameters and `ParamsValid` cost `(ln N)^{O(1)}`; the
outer phases are i.i.d. with success probability `> 1/3` (`step_6_3`), so Wald's identity gives
at most `3` expected phases. The paper doubles this for the 1:1 interleaving with trial division;
under D9a (option B: at most `⌈3 ln N⌉` phases, then trial division) the fallback adds
`≤ (2/3)^{3 ln N} N (log N)³ = o(1)`. The factor `6` covers both readings. -/
theorem step_6_4_singleSplit (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → SSInput pp N →
      (factorProgram pp).singleSplitP.expTime [(N : ℤ)] ≤
        ENNReal.ofReal (L13 N 1) + 6 * (factorProgram pp).phaseP.expTime [(N : ℤ)] := by
  sorry

/-- **T6.4 step (one outer phase).** Steps 1–2 `L(54)`, Step 3 bookkeeping `L(58)`, Gaussian
elimination `L(90.5)`, Lemma 5.2 `L(56)`, `Y, Z, gcd` `L(19)` (frame-charged): total `L(91)`.
At most `2 M_cap ≤ L(21.2)` calls of `Factor` on integers `≤ √N/2` (Step 3(b)) and at most
`2 r₀ M_cap ≤ L(21.2)` calls of `DescentTree` (Step 3(c)). Uniform over the coin outcomes of
Steps 1–2 since `M_cap` is bounded uniformly. -/
theorem step_6_4_phase (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → SSInput pp N →
      (factorProgram pp).phaseP.expTime [(N : ℤ)] ≤ ENNReal.ofReal (L13 N 91) +
        ENNReal.ofReal (L13 N 21.2) * (factorProgram pp).supTime (sqrt N / 2) +
        ENNReal.ofReal (L13 N 21.2) * (factorProgram pp).descTime (pp.toParams N) := by
  sorry

/-! ### T6.2 skeleton steps -/

/-- **T6.2 step (base).** Every worst-case space is finite (`C_sp < ∞`, paper Step 2).
**Derived (round 3b)** from `step_6_1` by the compactness lemma
`expTime_worstSpace_lt_top_of_halts`. -/
theorem step_6_2_base (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞) < ⊤ := by
  intro N hN
  have h : ∀ ω, ((factorProgram pp).factorP.run [(N : ℤ)] ω).isSome := by
    intro ω
    obtain ⟨r, hr, -⟩ := step_6_1_prog pp K hpp N hN ω
    rw [hr]; rfl
  exact (expTime_worstSpace_lt_top_of_halts h).2

/-- **T6.2 step (worklist).** `W` and `O` occupy `O((log₂ N)²)` bits; each `SingleSplit(N₂)` call
overwrites the same segment; calls with `N₂ ≤ N₀` use at most a constant `C₀`. -/
theorem step_6_2_factor (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N : ℕ, max N₀ N₁ < N →
      ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞) ≤ ENNReal.ofReal (L13 N 1) +
        (ENNReal.ofReal C₀ + ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
            ((factorProgram pp).singleSplitP.worstSpace [(N₂ : ℤ)] : ℝ≥0∞)) := by
  sorry

/-- **T6.2 step (`SingleSplit`).** The background trial-division thread and the parameters take
`(ln N)^{O(1)}`; failed phases overwrite the same workspace. -/
theorem step_6_2_singleSplit (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → SSInput pp N →
      ((factorProgram pp).singleSplitP.worstSpace [(N : ℤ)] : ℝ≥0∞) ≤
        ENNReal.ofReal (L13 N 1) + ((factorProgram pp).phaseP.worstSpace [(N : ℤ)] : ℝ≥0∞) := by
  sorry

/-- **T6.2 step (one outer phase).** Steps 1–2 `L(19)`; Step 3 relation store and sealed array
`L(37)`; Gaussian elimination `L(37)`; Lemma 5.2 `L(19)`; total `L(37.4)`, plus one active call
of `Factor` (on `M ≤ √N/2`) or of `DescentTree`. -/
theorem step_6_2_phase (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → SSInput pp N →
      ((factorProgram pp).phaseP.worstSpace [(N : ℤ)] : ℝ≥0∞) ≤ ENNReal.ofReal (L13 N 37.4) +
        ((factorProgram pp).supSpace (sqrt N / 2) +
            (factorProgram pp).descSpace (pp.toParams N)) := by
  sorry

/-! ### The recurrences -/

/-- The absorption inequalities behind `step_6_4_rec`: with `a = 2 log₂ N`, `E = e^{(ln ln N)²}`,
`P = e^{0.01Λ}` (a bound for `(log₂ N₂)^{K'}`), the non-recursive part is `≤ e^{92Λ}`, the
coefficient of `S₁` is `≤ e^{21.4Λ}` and that of `S₂` is `≤ e^{24Λ}`. -/
theorem step_6_4_absorb (C₀ K' : ℝ) (hC₀ : 0 ≤ C₀) : ∀ᶠ N : ℕ in atTop,
    L13 N 19 + 2 * logb 2 N * (C₀ + L13 N 1 + 6 * L13 N 91 +
        6 * L13 N 21.2 * (exp (log (log (N : ℝ)) ^ 2) * L13 N 2.06) * exp (0.01 * Lambda13 N))
      ≤ exp (92 * Lam N) ∧
    2 * logb 2 N * (6 * L13 N 21.2) ≤ exp (21.4 * Lam N) ∧
    2 * logb 2 N * (6 * L13 N 21.2 * (exp (log (log (N : ℝ)) ^ 2) * L13 N 2.06))
      ≤ exp (24 * Lam N) ∧
    ∀ x : ℕ, 2 ≤ x → x ≤ N → logb 2 (x : ℝ) ^ K' ≤ exp (0.01 * Lambda13 N) := by
  filter_upwards [polylog_le_L13 (60 * (1 + C₀)) 1 (show (0 : ℝ) < 0.1 by norm_num),
    exp_loglog_sq_le_L13 (show (0 : ℝ) < 0.01 by norm_num), eventually_exp_one_le_log,
    logb_rpow_le_L13 K' (show (0 : ℝ) < 0.01 by norm_num), eventually_ge_atTop 2]
    with N h1 h2 he h4 hN2
  refine ⟨?_, ?_, ?_, h4⟩ <;> rw [Lam_eq_Lambda13 he] <;> unfold L13 <;>
    set Λ := Lambda13 (N : ℝ) with hΛdef <;>
    set E := exp (log (log (N : ℝ)) ^ 2) <;> set a := 2 * logb 2 (N : ℝ) with ha_def
  all_goals
    have hΛ : 0 ≤ Λ :=
      Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he)
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlb : 1 ≤ logb 2 (N : ℝ) := by
      rw [le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hN2'
    have hl2 := Real.log_two_gt_d9
    have hlN0 : 0 ≤ log (N : ℝ) := log_nonneg (by linarith)
    have ha2 : 2 ≤ a := by rw [ha_def]; linarith
    have ha : 20 * a * (1 + C₀) ≤ exp (0.1 * Λ) := by
      have hab : a ≤ 3 * log (N : ℝ) := by
        rw [ha_def, logb, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      simp only [pow_one] at h1
      nlinarith
    have hE0 : 0 < E := exp_pos _
  · -- constant term
    have hX1 : 1 ≤ exp (91 * Λ) := one_le_exp (by positivity)
    have t1 : exp (19 * Λ) ≤ exp (91 * Λ) := exp_le_exp.2 (by nlinarith)
    have t2 : exp (1 * Λ) ≤ exp (91 * Λ) := exp_le_exp.2 (by nlinarith)
    have t3 : exp (21.2 * Λ) * (E * exp (2.06 * Λ)) * exp (0.01 * Λ) ≤ exp (91 * Λ) := by
      calc exp (21.2 * Λ) * (E * exp (2.06 * Λ)) * exp (0.01 * Λ)
          ≤ exp (21.2 * Λ) * (exp (0.01 * Λ) * exp (2.06 * Λ)) * exp (0.01 * Λ) := by gcongr
        _ = exp (23.28 * Λ) := by rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
        _ ≤ _ := exp_le_exp.2 (by nlinarith)
    have hsum : exp (19 * Λ) + a * (C₀ + exp (1 * Λ) + 6 * exp (91 * Λ) +
        6 * exp (21.2 * Λ) * (E * exp (2.06 * Λ)) * exp (0.01 * Λ)) ≤
        20 * a * (1 + C₀) * exp (91 * Λ) := by
      have hc : C₀ ≤ C₀ * exp (91 * Λ) := le_mul_of_one_le_right hC₀ hX1
      have : C₀ + exp (1 * Λ) + 6 * exp (91 * Λ) +
          6 * exp (21.2 * Λ) * (E * exp (2.06 * Λ)) * exp (0.01 * Λ) ≤
          (13 + C₀) * exp (91 * Λ) := by nlinarith
      have h' := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ a)
      nlinarith
    calc _ ≤ 20 * a * (1 + C₀) * exp (91 * Λ) := hsum
      _ ≤ exp (0.1 * Λ) * exp (91 * Λ) := by gcongr
      _ = exp (91.1 * Λ) := by rw [← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  · calc a * (6 * exp (21.2 * Λ)) = 6 * a * exp (21.2 * Λ) := by ring
      _ ≤ exp (0.1 * Λ) * exp (21.2 * Λ) := by gcongr; nlinarith
      _ = exp (21.3 * Λ) := by rw [← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  · calc a * (6 * exp (21.2 * Λ) * (E * exp (2.06 * Λ)))
          = 6 * a * (exp (21.2 * Λ) * (E * exp (2.06 * Λ))) := by ring
      _ ≤ exp (0.1 * Λ) * (exp (21.2 * Λ) * (exp (0.01 * Λ) * exp (2.06 * Λ))) := by
          gcongr; nlinarith
      _ = exp (23.37 * Λ) := by rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)

/-- **T6.4 recurrence.** From the steps and `lemma_4_6_1`: for large `N`,
`E[T(N)] ≤ e^{92Λ} + e^{21.4Λ} S₁ + e^{24Λ} S₂` with `S₁`, `S₂` bounds on `E[T(M)]` for
`M ≤ √N/2`, resp. `M ≤ N^{1/10}`. -/
theorem step_6_4_rec (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 →
        (factorProgram pp).factorP.expTime [(M : ℤ)] ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        (factorProgram pp).factorP.expTime [(M : ℤ)] ≤ ENNReal.ofReal S₂) →
      (factorProgram pp).factorP.expTime [(N : ℤ)] ≤
        ENNReal.ofReal (exp (92 * Lam N) + exp (21.4 * Lam N) * S₁ + exp (24 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := step_6_4_factor pp K hpp
  obtain ⟨N₂, hs⟩ := step_6_4_singleSplit hC pp K hpp
  obtain ⟨N₃, hph⟩ := step_6_4_phase pp K hpp
  obtain ⟨K', N₄, hd⟩ := lemma_4_6_1 pp K hpp
  obtain ⟨N₅, he⟩ := eventually_atTop.1 eventually_exp_one_le_log
  set N₀ := max (max (max N₂ N₃) (max N₄ N₅)) (Nalg + 1) with hN₀
  obtain ⟨C₀, hC₀⟩ := hf N₀
  set C₀' := max C₀ 0
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 (step_6_4_absorb C₀' K' (le_max_right _ _))
  refine ⟨max (max N₀ N₁) N₆, fun N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂ => ?_⟩
  have hNN₀ : N₀ < N := by omega
  obtain ⟨hA, hB, hCc, hP⟩ := h6 N (by omega)
  have hNe : exp 1 ≤ log (N : ℝ) := he N (by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have ha0 : 0 ≤ 2 * logb 2 (N : ℝ) := by
    have : 0 ≤ logb 2 (N : ℝ) := logb_nonneg one_lt_two (by linarith)
    linarith
  set E := exp (log (log (N : ℝ)) ^ 2)
  set R : ℝ := L13 N 1 + 6 * (L13 N 91 + L13 N 21.2 * S₁ +
    L13 N 21.2 * ((E * L13 N 2.06) * (exp (0.01 * Lambda13 N) + S₂))) with hR
  have key : (⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
      (factorProgram pp).singleSplitP.expTime [(N₂ : ℤ)]) ≤ ENNReal.ofReal R := by
    refine iSup₂_le fun N₂ ⟨hlt, hle, hSS⟩ => ?_
    have hN₂e : exp 1 ≤ log (N₂ : ℝ) := he N₂ (by omega)
    have hN₂1 : (1 : ℝ) ≤ N₂ := by exact_mod_cast (show 1 ≤ N₂ by omega)
    have hN₂N : (N₂ : ℝ) ≤ N := by exact_mod_cast hle
    have hsup : (factorProgram pp).supTime (sqrt N₂ / 2) ≤ ENNReal.ofReal S₁ :=
      iSup₂_le fun M ⟨hM2, hMs⟩ => hb₁ M hM2 (hMs.trans (by gcongr))
    have hdesc : (factorProgram pp).descTime (pp.toParams N₂) ≤
        ENNReal.ofReal (E * L13 N 2.06) *
          (ENNReal.ofReal (exp (0.01 * Lambda13 N)) + ENNReal.ofReal S₂) := by
      refine iSup₂_le fun x ⟨C, q₀, c₁, c₂, hCP, hHyp, hc₁, hc₂, hq₀, hx⟩ => ?_
      subst hx
      have := (hd (pp.toParams N₂) (hpp N₂ (by omega)).1 (show N₄ ≤ N₂ by omega) rfl C hCP hHyp
        q₀ c₁ c₂ hc₁ hc₂ hq₀).1
      refine this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (add_le_add
        (ENNReal.ofReal_le_ofReal (hP N₂ (by omega) hle))
        (iSup₂_le fun m ⟨hm2, hm⟩ => hb₂ m hm2 ?_)))
      · exact mul_le_mul (exp_loglog_sq_mono hN₂1 hN₂e hN₂N)
          (L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)) (by unfold L13; positivity) (exp_pos _).le
      · exact hm.trans (rpow_le_rpow (by positivity) hN₂N (by norm_num))
    calc (factorProgram pp).singleSplitP.expTime [(N₂ : ℤ)]
        ≤ ENNReal.ofReal (L13 N₂ 1) + 6 * (factorProgram pp).phaseP.expTime [(N₂ : ℤ)] :=
          hs N₂ (by omega) hSS
      _ ≤ ENNReal.ofReal (L13 N₂ 1) + 6 * (ENNReal.ofReal (L13 N₂ 91) +
          ENNReal.ofReal (L13 N₂ 21.2) * (factorProgram pp).supTime (sqrt N₂ / 2) +
          ENNReal.ofReal (L13 N₂ 21.2) * (factorProgram pp).descTime (pp.toParams N₂)) := by
          gcongr; exact hph N₂ (by omega) hSS
      _ ≤ ENNReal.ofReal (L13 N 1) + 6 * (ENNReal.ofReal (L13 N 91) +
          ENNReal.ofReal (L13 N 21.2) * ENNReal.ofReal S₁ +
          ENNReal.ofReal (L13 N 21.2) * (ENNReal.ofReal (E * L13 N 2.06) *
            (ENNReal.ofReal (exp (0.01 * Lambda13 N)) + ENNReal.ofReal S₂))) := by
          gcongr <;> exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
      _ = ENNReal.ofReal R := by
          have h1 : 0 ≤ L13 N 1 := (exp_pos _).le
          have h2 : 0 ≤ L13 N 91 := (exp_pos _).le
          have h3 : 0 ≤ L13 N 21.2 := (exp_pos _).le
          have h4 : 0 ≤ E * L13 N 2.06 := by unfold L13; positivity
          have h5 : 0 ≤ exp (0.01 * Lambda13 N) := (exp_pos _).le
          rw [hR, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp]
          simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have hR0 : 0 ≤ R := by rw [hR]; unfold L13; positivity
  calc (factorProgram pp).factorP.expTime [(N : ℤ)]
      ≤ ENNReal.ofReal (L13 N 19) + ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
            (factorProgram pp).singleSplitP.expTime [(N₂ : ℤ)]) := hC₀ N (by omega)
    _ ≤ ENNReal.ofReal (L13 N 19) + ENNReal.ofReal (2 * logb 2 N) *
          (ENNReal.ofReal C₀' + ENNReal.ofReal R) := by
        gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (L13 N 19 + 2 * logb 2 N * (C₀' + R)) := by
        have h1 : 0 ≤ L13 N 19 := (exp_pos _).le
        have h2 : 0 ≤ C₀' := le_max_right _ _
        simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hB' := mul_le_mul_of_nonneg_right hB hS₁
        have hC' := mul_le_mul_of_nonneg_right hCc hS₂
        have : L13 N 19 + 2 * logb 2 N * (C₀' + R) =
            (L13 N 19 + 2 * logb 2 N * (C₀' + L13 N 1 + 6 * L13 N 91 +
              6 * L13 N 21.2 * (E * L13 N 2.06) * exp (0.01 * Lambda13 N))) +
            2 * logb 2 N * (6 * L13 N 21.2) * S₁ +
            2 * logb 2 N * (6 * L13 N 21.2 * (E * L13 N 2.06)) * S₂ := by
          rw [hR]; ring
        rw [this]
        linarith

/-- **T6.2 recurrence.** `S(N) ≤ e^{37.6Λ} + S₁ + S₂` for large `N`. -/
theorem step_6_2_rec (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 →
        ((factorProgram pp).factorP.worstSpace [(M : ℤ)] : ℝ≥0∞) ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        ((factorProgram pp).factorP.worstSpace [(M : ℤ)] : ℝ≥0∞) ≤ ENNReal.ofReal S₂) →
      ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞) ≤
        ENNReal.ofReal (exp (37.6 * Lam N) + exp (0 * Lam N) * S₁ + exp (0 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := step_6_2_factor pp K hpp
  obtain ⟨N₂, hs⟩ := step_6_2_singleSplit pp K hpp
  obtain ⟨N₃, hph⟩ := step_6_2_phase pp K hpp
  obtain ⟨K', N₄, hd⟩ := lemma_4_6_1 pp K hpp
  obtain ⟨N₅, he⟩ := eventually_atTop.1 eventually_exp_one_le_log
  set N₀ := max (max (max N₂ N₃) (max N₄ N₅)) (Nalg + 1) with hN₀
  obtain ⟨C₀, hC₀⟩ := hf N₀
  -- absorption of the non-recursive terms
  have habs : ∀ᶠ N : ℕ in atTop, L13 N 1 + (max C₀ 0 + (L13 N 1 + L13 N 37.4 +
      exp (0.1 * Lambda13 N))) ≤ exp (37.6 * Lam N) := by
    filter_upwards [polylog_le_L13 (max C₀ 0) 0 (show (0 : ℝ) < 0.1 by norm_num),
      polylog_le_L13 5 0 (show (0 : ℝ) < 0.1 by norm_num), eventually_exp_one_le_log]
      with N h1 h2 he
    simp only [pow_zero, mul_one] at h1 h2
    rw [Lam_eq_Lambda13 he]
    unfold L13
    have hΛ : 0 ≤ Lambda13 N :=
      Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he)
    have e1 : exp (1 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e2 : exp (37.4 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e3 : exp (0.1 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e4 : exp (37.6 * Lambda13 N) = exp (0.1 * Lambda13 N) * exp (37.5 * Lambda13 N) := by
      rw [← exp_add]; ring_nf
    have e5 := exp_pos (37.5 * Lambda13 N)
    rw [e4]; nlinarith
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 (habs.and (logb_rpow_le_L13 K' (show (0 : ℝ) <
      0.1 by norm_num)))
  refine ⟨max (max N₀ N₁) N₆, fun N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂ => ?_⟩
  have hNN₀ : N₀ < N := by omega
  have hN6 := h6 N (by omega)
  have hNe : exp 1 ≤ log (N : ℝ) := he N (by omega)
  have key : (⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
      ((factorProgram pp).singleSplitP.worstSpace [(N₂ : ℤ)] : ℝ≥0∞)) ≤
      ENNReal.ofReal (L13 N 1 + L13 N 37.4 + exp (0.1 * Lambda13 N)) + ENNReal.ofReal S₁ +
        ENNReal.ofReal S₂ := by
    refine iSup₂_le fun N₂ ⟨hlt, hle, hSS⟩ => ?_
    have hN₂e : exp 1 ≤ log (N₂ : ℝ) := he N₂ (by omega)
    have hN₂1 : (1 : ℝ) ≤ N₂ := by exact_mod_cast (show 1 ≤ N₂ by omega)
    have hN₂N : (N₂ : ℝ) ≤ N := by exact_mod_cast hle
    have hsup : (factorProgram pp).supSpace (sqrt N₂ / 2) ≤ ENNReal.ofReal S₁ :=
      iSup₂_le fun M ⟨hM2, hMs⟩ => hb₁ M hM2 (hMs.trans (by gcongr))
    have hdesc : (factorProgram pp).descSpace (pp.toParams N₂) ≤
        ENNReal.ofReal (logb 2 (N₂ : ℝ) ^ K') + ENNReal.ofReal S₂ := by
      refine iSup₂_le fun x ⟨C, q₀, c₁, c₂, hCP, hHyp, hc₁, hc₂, hq₀, hx⟩ => ?_
      subst hx
      have := (hd (pp.toParams N₂) (hpp N₂ (by omega)).1 (show N₄ ≤ N₂ by omega) rfl C hCP hHyp
        q₀ c₁ c₂ hc₁ hc₂ hq₀).2
      refine this.trans (add_le_add le_rfl (iSup₂_le fun m ⟨hm2, hm⟩ => hb₂ m hm2 ?_))
      exact hm.trans (rpow_le_rpow (by positivity) hN₂N (by norm_num))
    calc ((factorProgram pp).singleSplitP.worstSpace [(N₂ : ℤ)] : ℝ≥0∞)
        ≤ ENNReal.ofReal (L13 N₂ 1) + ((factorProgram pp).phaseP.worstSpace [(N₂ : ℤ)] : ℝ≥0∞) :=
          hs N₂ (by omega) hSS
      _ ≤ ENNReal.ofReal (L13 N₂ 1) + (ENNReal.ofReal (L13 N₂ 37.4) +
          ((factorProgram pp).supSpace (sqrt N₂ / 2) +
            (factorProgram pp).descSpace (pp.toParams N₂))) := by
          gcongr; exact hph N₂ (by omega) hSS
      _ ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal (L13 N 37.4) +
          (ENNReal.ofReal S₁ + (ENNReal.ofReal (exp (0.1 * Lambda13 N)) + ENNReal.ofReal S₂))) := by
          gcongr
          · exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
          · exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
          · exact hdesc.trans (add_le_add (ENNReal.ofReal_le_ofReal
              (hN6.2 N₂ (by omega) hle)) le_rfl)
      _ = _ := by
          rw [ENNReal.ofReal_add (p := L13 N 1 + L13 N 37.4) (by unfold L13; positivity)
              (by positivity),
            ENNReal.ofReal_add (p := L13 N 1) (by unfold L13; positivity)
                (by unfold L13; positivity)]
          ring
  calc ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞)
      ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSInput pp N₂),
            ((factorProgram pp).singleSplitP.worstSpace [(N₂ : ℤ)] : ℝ≥0∞)) :=
        hC₀ N (by omega)
    _ ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal C₀ +
          (ENNReal.ofReal (L13 N 1 + L13 N 37.4 + exp (0.1 * Lambda13 N)) + ENNReal.ofReal S₁ +
            ENNReal.ofReal S₂)) := by gcongr
    _ ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal (max C₀ 0) +
          (ENNReal.ofReal (L13 N 1 + L13 N 37.4 + exp (0.1 * Lambda13 N)) + ENNReal.ofReal S₁ +
            ENNReal.ofReal S₂)) := by
        gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (L13 N 1 + (max C₀ 0 + (L13 N 1 + L13 N 37.4 + exp (0.1 * Lambda13 N))))
          + ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
        have h0 : 0 ≤ L13 N 1 + L13 N 37.4 + exp (0.1 * Lambda13 N) := by unfold L13; positivity
        rw [ENNReal.ofReal_add (p := L13 N 1) (by unfold L13; positivity) (by positivity),
          ENNReal.ofReal_add (p := max C₀ 0) (le_max_right _ _) h0]
        ring
    _ ≤ ENNReal.ofReal (exp (37.6 * Lam N)) + ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
        gcongr
        exact hN6.1
    _ = _ := by
        simp only [zero_mul, exp_zero, one_mul]
        rw [ENNReal.ofReal_add (by positivity) hS₂, ENNReal.ofReal_add (by positivity) hS₁]

/-! ### Closing the induction -/

/-- A finite-valued (for `N ≥ 2`) cost function satisfying a recurrence of the form
`strong_induction_closure3` is `L_N[1/3, c]`. -/
theorem LeL13_of_rec (T : ℕ → ℝ≥0∞) (hfin : ∀ N, 2 ≤ N → T N < ⊤) (c c₀ c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (h₀ : c₀ < c)
    (h₁ : c₁ + (2 : ℝ) ^ (-(1 : ℝ) / 3) * c < c)
    (h₂ : c₂ + (10 : ℝ) ^ (-(1 : ℝ) / 3) * c < c) (N₀ : ℕ)
    (hrec : ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → T M ≤ ENNReal.ofReal S₂) →
      T N ≤ ENNReal.ofReal (exp (c₀ * Lam N) + exp (c₁ * Lam N) * S₁ + exp (c₂ * Lam N) * S₂)) :
    LeL13 T c := by
  have hofr : ∀ M, 2 ≤ M → T M = ENNReal.ofReal (T M).toReal := fun M hM =>
    (ENNReal.ofReal_toReal (hfin M hM).ne).symm
  obtain ⟨C, hC⟩ := strong_induction_closure3 (fun N => (T N).toReal)
      (fun _ => ENNReal.toReal_nonneg)
    c c₀ c₁ c₂ hc₁ h₀ h₁ h₂ (max N₀ 1) (by
      intro N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂
      have hN2 : 2 ≤ N := by omega
      have := hrec N (lt_of_le_of_lt (le_max_left _ _) hN) S₁ S₂ hS₁ hS₂
        (fun M hM hMs => (hofr M hM).trans_le (ENNReal.ofReal_le_ofReal (hb₁ M hM hMs)))
        (fun M hM hMs => (hofr M hM).trans_le (ENNReal.ofReal_le_ofReal (hb₂ M hM hMs)))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this)
  intro ε hε
  filter_upwards [polylog_le_L13 C 0 hε, eventually_exp_one_le_log,
    eventually_ge_atTop 2] with N hCN he hN2
  simp only [pow_zero, mul_one] at hCN
  rw [hofr N hN2]
  apply ENNReal.ofReal_le_ofReal
  calc (T N).toReal ≤ C * Fc c N := hC N (by omega)
    _ = C * exp (c * Lambda13 N) := by rw [Fc, Lam_eq_Lambda13 he]
    _ ≤ exp (ε * Lambda13 N) * exp (c * Lambda13 N) :=
        mul_le_mul_of_nonneg_right hCN (exp_pos _).le
    _ = exp ((c + ε) * Lambda13 N) := by rw [← exp_add]; ring_nf

/-- **T6.2** (§6 Step 2) worst-case workspace `S(N) ≤ L_N[1/3, 38]`. -/
theorem step_6_2_prog (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    LeL13 (fun N => ((factorProgram pp).factorP.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  obtain ⟨N₀, hrec⟩ := step_6_2_rec pp K hpp
  exact LeL13_of_rec _ (step_6_2_base pp K hpp) 38 37.6 0 0 le_rfl (by norm_num)
    space_constants_close.1 space_constants_close.2 N₀ hrec

/-- **T6.4** (§6 Step 4) expected running time `E[T(N)] ≤ L_N[1/3, 104]`. -/
theorem step_6_4_prog (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    LeL13 (fun N => (factorProgram pp).factorP.expTime [(N : ℤ)]) 104 := by
  obtain ⟨N₀, hrec⟩ := step_6_4_rec hC pp K hpp
  have h := runtime_constants_close
  exact LeL13_of_rec _ (step_6_4_base pp K hpp) 104 92 21.4 24 (by norm_num) (by norm_num)
    h.1 (by linarith [h.2]) N₀ hrec

/-- **Theorem 1.1 at program level**: a zero-error factoring program, halting on every coin
sequence, with expected time `L_N[1/3, 104]` and worst-case space `L_N[1/3, 38]`. -/
theorem factoring_program_exists (hC : ClassicalInputs) : ∃ p : Prog,
    (∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, p.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N) ∧
    LeL13 (fun N => p.expTime [(N : ℤ)]) 104 ∧
    LeL13 (fun N => (p.worstSpace [(N : ℤ)] : ℝ≥0∞)) 38 := by
  obtain ⟨pp, K, hpp⟩ := lemma_2_8_0
  exact ⟨(factorProgram pp).factorP, step_6_1_prog pp K hpp,
    step_6_4_prog hC pp K hpp, step_6_2_prog pp K hpp⟩

end IntegerFactorization
