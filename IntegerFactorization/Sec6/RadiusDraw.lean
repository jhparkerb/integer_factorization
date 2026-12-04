module

public import IntegerFactorization.Sec6.GboxDraw
public import IntegerFactorization.Sec4.FiberNumeric
public import IntegerFactorization.Sec4.Laplace
public import IntegerFactorization.Sec6.FlPolyComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Lemma 4.2(2), the radius draw (PDF p. 30)

The proof of Lemma 4.2(2) (PDF p. 30) first draws the radii of the layer-cake decomposition:

"Compute `ζ̂ ∈ 2^{−P}ℤ ∩ (0, 1)` with `P := ⌈8 ln̂(M)⌉` and `|ζ̂ − e^{−α_Lap}| ≤ 2^{−P} ≤ W^{−5}`
(as `8 ln 2 > 5.54 > 5`, truncating `∑_{i=0}^{P} (−α_Lap)^i/i!` in precision `2P`). Define
`π̂(R) := ζ̂^R − ζ̂^{R+1}` (`W_cut ≤ R < W`), `π̂(W) := ζ̂^W`,
`Ẑ₁ := ∑_{R=W_cut}^{W} (2R+1) π̂(R)`, and `q̂(R) := Ẑ₁^{−1} (2R+1) π̂(R)`. By telescoping,
`Ŝ(a) := ∑_{R=a}^{W} (2R+1) π̂(R) = (2a+1) ζ̂^a + 2(ζ̂^{a+1} − ζ̂^{W+1})/(1 − ζ̂)`
(`W_cut ≤ a ≤ W`).
Define nonincreasing `S̃(a) ∈ 2^{−4P}ℤ` by `S̃(W_cut) := 1`, `S̃(W+1) := 0`, and rounding `Ŝ(a)/Ẑ₁`
(evaluated to error `2^{−5P}`) to the nearest multiple of `2^{−4P}` for `W_cut < a ≤ W`. Draw
`U ∈ 2^{−4P}ℤ ∩ [0, 1)` from `4P` fair bits and locate `R_i ∈ {W_cut, …, W}` with
`S̃(R_i + 1) ≤ U < S̃(R_i)` by binary search in `⌈log₂ W⌉` steps (time `(ln N)^{O(1)}`, space
`O(P)`). Since `ζ̂^W = (1 + O(W^{−4})) e^{−Λ₀} ≥ L_N(1/3, −32.1) ≫ 2^{−P}`, every
`R ∈ {W_cut, …, W}` satisfies `q̂(R) ≥ W^{−2} e^{−2Λ₀} ≫ 2^{1−4P} W²`, so
`q̃(R) := S̃(R) − S̃(R+1) = (1 + O(W^{−2})) q̂(R)` pointwise. Given independent `R₀, …, R_d ∼ q̃` …"

## The computation

* `zetaNum`: `ζ̂ = zetaNum / 2^P`, the series `∑_{i=0}^{P} (−α_Lap)^i/i!` with every term truncated
  at `2^{−2P}` ("in precision `2P`"), rounded to the nearest multiple of `2^{−P}`. A deterministic
  step whose cost the paper does not state (pp. 29–30): it is the composition of §2.1 primitives
  (`mul`, `add`, `divmod`, PDF p. 7) that computes it, with the overwrite loop `Comp.iterate` over
  the terms (`zetaPass`, `zetaComp`; value `out_zetaComp`).
* `piHat`, `Shat`, `Z1hat`, `qHat`: the paper's `π̂`, `Ŝ`, `Ẑ₁`, `q̂` (as functions of the computed
  numerator `z` of `ζ̂`).
* `sTil`: `2^{4P} S̃`, the value the algorithm computes. `Ŝ(a)/Ẑ₁` is evaluated in fixed point at
  the scale `t = 2^{6P}` as `A/B`, `A ≈ t (1 − ζ̂) Ŝ(a)` and `B ≈ t (1 − ζ̂) Ẑ₁` (`fxNum`, `fxDen`:
  the paper's closed form for `Ŝ(a)` with the common factor `1 − ζ̂` cleared, `one_sub_mul_Shat`;
  the powers `t ζ̂ᵐ` by square-and-multiply truncated at each step, `fxPow`, each within `m` of
  `t ζ̂ᵐ`, `fxPow_err`), to error `≤ 2^{−5P}` (`RadiusParams.ratio_err`), and rounded to the
  nearest multiple of `2^{−4P}` (ties up): `|S̃(a) − Ŝ(a)/Ẑ₁| ≤ 2^{−4P−1} + 2^{−5P}`
  (`RadiusParams.sTil_err`).
* `bitsDraw n`: `n` fair bits read as an integer `u ∈ [0, 2ⁿ)`; `U = u / 2^{4P}`. An overwrite
  loop (`Comp.iterate`): the integer read so far is the state, each bit overwriting it by `2r + b`.
* `bsearch`: the binary search for `R` with `S̃(R+1) ≤ U < S̃(R)` on `[W_cut, W + 1)`, computed by
  §2.1 primitives (`radiusSearchC`): `t`, `2^{5P}`, `2^{4P}` (`powC`), `t ζ̂` (`mul`), `t ζ̂^{W+1}`
  (`fxPowC`) and `B` (`scaledShatC`) once, then an overwrite loop of search steps (`searchPass`),
  each probe `S̃(mid)` by `sTilC`; value `bsearch (P.sTil z) u W_cut (W + 1)`
  (`out_radiusSearchC`). Its cost, time `≤ 8 C (12P+8)² (P+4)²` and space
  `≤ 28(12P+9) + C(12P+8)` (the paper's "time `(ln N)^{O(1)}`, space `O(P)`"), is
  `detB_radiusSearchC` (`LapSamplerCost.lean`).
* Reading the `4P` bits costs one unit per coin (Def. 2.1, PDF p. 7); no loop counter is
  charged (the paper charges none).
* `radiusDraw` (one radius), `radiiDraw n` (`n` independent radii: an overwrite loop whose state
  is the vector of radii, pass `i` writing radius `i`), `radiusSampler` (compute `ζ̂`, then draw
  `R₀, …, R_d`).

## What is proved

* `meas_*`, `returns_*`: every piece is measurable and returns a value on every coin sequence (no
  caps are needed: `4P` fair bits are always enough).
* `bitsDraw_law`: the `4P` bits give `U` uniform on `2^{−4P}ℤ ∩ [0, 1)`.
* `radiiDraw_law`, `radiusSampler_law`: the radii are independent, each with law `radiusDraw`.
* `radiusDraw_law`: under `RadiusGood` (`S̃` strictly decreasing on `{W_cut, …, W+1}`), one radius
  takes `R ∈ {W_cut, …, W}` with probability `q̃(R) = S̃(R) − S̃(R+1)` and no other value.
* `sum_piHat_Icc` (telescoping `∑_{R=m}^{W} π̂(R) = ζ̂^m`), `Shat_closed_form` (the paper's closed
  form for `Ŝ(a)`).
* For every sufficiently large `N`: `ζ̂ ∈ (0, 1)`, `|ζ̂ − e^{−α_Lap}| ≤ 2^{−P} ≤
  W^{−5}`, `q̂(R) ≥ W^{−2} e^{−2Λ₀}`, `|q̃(R) − q̂(R)| ≤ 2^{−4P} + 2 · 2^{−5P}`
  (`RadiusParams.qTil_sub_qHat`) and so `|q̃(R) − q̂(R)| ≤ W^{−2} q̂(R)` for
  `R ∈ {W_cut, …, W}` (the paper's `q̃ = (1 + O(W^{−2})) q̂`, with constant `1`), and `RadiusGood`
  (so `radiusDraw_law` applies). These follow from `RadiusParams` (`radius_params`: Lemma 2.8(2),
  Definition 4.1).
* Of the paper's "`ζ̂^W = (1 + O(W^{−4})) e^{−Λ₀}`" only the lower half `ζ̂^W ≥ e^{−Λ₀}/2` is used
  (and proved, `RadiusParams.zetaW_ge`); "`≥ L_N(1/3, −32.1) ≫ 2^{−P}`" and
  "`≫ 2^{1−4P} W²`" enter only through the final bound `|q̃ − q̂| ≤ W^{−2} q̂`.
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### Fair bits -/

namespace Comp

/-- One fair coin is `b` with probability `1/2`. -/
theorem coinMeasure_head (b : Bool) : coinMeasure {ω | ω 0 = b} = 2⁻¹ := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) 0)
  have : {ω : ℕ → Bool | ω 0 = b} = (fun ω : ℕ → Bool => ω 0) ⁻¹' ({b} : Set Bool) := rfl
  unfold coinMeasure
  rw [this, h.measure_preimage (measurableSet_singleton b).nullMeasurableSet]
  classical
  rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton b)]
  have e : ENNReal.ofNNReal (⟨1 / 2, by norm_num⟩ : NNReal) = 2⁻¹ := by
    rw [show (⟨1 / 2, by norm_num⟩ : NNReal) = (2 : NNReal)⁻¹ from by ext; norm_num]
    simp
  cases b <;> simp [unitInterval.toNNReal, unitInterval.symm] <;> norm_num <;> exact e

/-- Integrating a function of the first coin. -/
theorem lintegral_head (g : Bool → ℝ≥0∞) :
    ∫⁻ ω, g (ω 0) ∂coinMeasure = 2⁻¹ * g true + 2⁻¹ * g false := by
  have hfun : (fun ω : ℕ → Bool => g (ω 0)) = fun ω =>
      {ω : ℕ → Bool | ω 0 = true}.indicator (fun _ => g true) ω +
        {ω : ℕ → Bool | ω 0 = false}.indicator (fun _ => g false) ω := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    cases ω 0 <;> simp
  have hm : ∀ b : Bool, MeasurableSet {ω : ℕ → Bool | ω 0 = b} := fun b =>
    show MeasurableSet ((fun ω : ℕ → Bool => ω 0) ⁻¹' {b}) from
      (measurable_pi_apply 0) (measurableSet_singleton b)
  rw [hfun, lintegral_add_left ((measurable_const.indicator (hm true))),
    lintegral_indicator (hm true), lintegral_indicator (hm false), setLIntegral_const,
    setLIntegral_const, coinMeasure_head, coinMeasure_head, mul_comm (g true), mul_comm (g false)]

theorem returns_coin : coin.Returns := fun _ => rfl

theorem returns_pure {α : Type} (a : α) : (pure a).Returns := fun _ => rfl

/-- `∫ x · 1[out = a] = x · Pr[out = a]`. -/
theorem lintegral_out_ite {α : Type} [DecidableEq α] {c : Comp α} (hc : c.Meas) (a : α)
    (x : ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 (fun v => if v = a then x else 0) ∂coinMeasure =
      x * c.outProb (· = a) := by
  have hfun : (fun ω => (c.out ω).elim 0 (fun v => if v = a then x else 0)) =
      {ω | c.out ω = some a}.indicator (fun _ => x) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rcases c.out ω with _ | v
    · simp
    · by_cases h : v = a <;> simp [h]
  rw [hfun, lintegral_indicator (measurableSet_out_eq hc a), setLIntegral_const]
  simp [outProb]

/-- An integral over a computation that returns a value on every coin sequence, whose output always
lies in the finite set `s` is a finite sum over `s`. -/
theorem lintegral_out_returns {α : Type} [DecidableEq α] {c : Comp α} (hc : c.Meas)
    (hh : c.Returns) (s : Finset α) (hs : ∀ ω v, c.out ω = some v → v ∈ s) (h : α → ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 h ∂coinMeasure = ∑ v ∈ s, h v * c.outProb (· = v) := by
  refine lintegral_out_eq_sum hc s ?_ h
  have : {ω | ∀ v ∈ s, c.out ω ≠ some v} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨⟨v, k⟩, hv⟩ := Option.isSome_iff_exists.1 (hh ω)
    have ho : c.out ω = some v := by simp [out, hv]
    exact ⟨v, hs ω v ho, ho⟩
  rw [this, measure_empty]

/-- `∫ x · 1[Q(out)] = x · Pr[Q(out)]`. -/
theorem lintegral_out_ite_prop {α : Type} {c : Comp α} (hc : c.Meas) (Q : α → Prop)
    [DecidablePred Q] (x : ℝ≥0∞) :
    ∫⁻ ω, (c.out ω).elim 0 (fun v => if Q v then x else 0) ∂coinMeasure = x * c.outProb Q := by
  have hfun : (fun ω => (c.out ω).elim 0 (fun v => if Q v then x else 0)) =
      {ω | ∃ v, c.out ω = some v ∧ Q v}.indicator (fun _ => x) := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rcases c.out ω with _ | v
    · simp
    · by_cases h : Q v <;> simp [h]
  rw [hfun, lintegral_indicator (hc.measurableSet_out Q), setLIntegral_const]
  rfl

/-- An event the output never satisfies has probability `0`. -/
theorem outProb_eq_zero_of_never {α : Type} {c : Comp α} {Q : α → Prop}
    (h : ∀ ω v, c.out ω = some v → ¬ Q v) : c.outProb Q = 0 := by
  unfold outProb
  have : {ω | ∃ v, c.out ω = some v ∧ Q v} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun v hv => h ω v hv
  rw [this, measure_empty]

/-- One fair coin satisfies `Q` with probability `(1[Q true] + 1[Q false]) / 2`. -/
theorem outProb_coin (Q : Bool → Prop) [DecidablePred Q] :
    coin.outProb Q = 2⁻¹ * (if Q true then 1 else 0) + 2⁻¹ * (if Q false then 1 else 0) := by
  rw [← one_mul (coin.outProb Q), ← lintegral_out_ite_prop meas_coin Q 1]
  exact lintegral_head (fun b => if Q b then 1 else 0)

/-- One pass of `bitsDraw` (PDF p. 30, "from `4P` fair bits"): read one coin `b` and overwrite the
integer `r` read so far by `2r + b`. The coin costs one unit (Def. 2.1, PDF p. 7: "at unit cost
per bit read"); nothing else is charged. -/
@[glue_allow HAdd.hAdd@Nat rMove, glue_allow HMul.hMul@Nat rMove]
noncomputable def bitPass (_ : Unit) (r : ℕ) : Comp ℕ :=
  coin >>=ᶜ fun b => pure (2 * r + if b then 1 else 0)

/-- `n` fair bits, read as an integer `u < 2ⁿ` (the first coin is the highest bit): `U = u / 2ⁿ`
(PDF p. 30, "Draw `U ∈ 2^{−4P}ℤ ∩ [0,1)` from `4P` fair bits"). An overwrite loop
(`Comp.iterate`): the integer read so far is the state, each pass overwriting it (`bitPass`).
Each bit costs one coin (Def. 2.1, PDF p. 7: "at unit cost per bit read"); nothing else is
charged (the paper charges no loop counter). -/
noncomputable def bitsDraw (n : ℕ) : Comp ℕ :=
  iterate bitPass (List.replicate n ()) 0

theorem meas_bitPass (x : Unit) (r : ℕ) : (bitPass x r).Meas :=
  meas_bind meas_coin fun _ => meas_pure _

theorem returns_bitPass (x : Unit) (r : ℕ) : (bitPass x r).Returns :=
  returns_bind returns_coin fun _ => returns_pure _

theorem meas_bitsDraw (n : ℕ) : (bitsDraw n).Meas :=
  meas_iterate _ meas_bitPass _ _

theorem returns_bitsDraw (n : ℕ) : (bitsDraw n).Returns :=
  returns_iterate _ returns_bitPass _ _

/-- `n` passes from `r` return `u` with `u / 2ⁿ = r`. -/
theorem iterate_bitPass_div (n : ℕ) :
    ∀ (r : ℕ) ω v, (iterate bitPass (List.replicate n ()) r).out ω = some v → v / 2 ^ n = r := by
  induction n with
  | zero =>
    intro r ω v h
    rw [List.replicate_zero, iterate_nil] at h
    simp only [out, pure, Option.map_some, Option.some.injEq] at h
    simp [← h]
  | succ n ih =>
    intro r ω v h
    rw [List.replicate_succ, out_iterate_cons] at h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [bitPass, out_bind] at hs
    simp only [out, coin, pure, Option.map_some, Option.bind_some, Option.some.injEq] at hs
    have := ih s _ v h
    rw [pow_succ, ← Nat.div_div_eq_div_mul, this, ← hs]
    split_ifs <;> omega

theorem bitsDraw_lt (n : ℕ) :
    ∀ ω v, (bitsDraw n).out ω = some v → v < 2 ^ n := fun ω v h =>
  (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).1
    (iterate_bitPass_div n 0 ω v h)

/-- **`n` passes from `r`** return `u` with probability `2⁻ⁿ` if `u / 2ⁿ = r`, else `0`. -/
theorem iterate_bitPass_law (n : ℕ) :
    ∀ r u : ℕ, (iterate bitPass (List.replicate n ()) r).outProb (· = u) =
      if u / 2 ^ n = r then 2⁻¹ ^ n else 0 := by
  induction n with
  | zero =>
    intro r u
    rw [List.replicate_zero, iterate_nil, outProb_pure]
    by_cases h : u = r
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro r u
    rw [List.replicate_succ, outProb_iterate_cons _ meas_bitPass]
    simp only [ih]
    have e : ∀ s : ℕ, (if u / 2 ^ n = s then (2⁻¹ : ℝ≥0∞) ^ n else 0) =
        if s = u / 2 ^ n then 2⁻¹ ^ n else 0 := fun s => by
      by_cases h : s = u / 2 ^ n
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [e]
    rw [lintegral_out_ite (meas_bitPass () r), bitPass,
      outProb_bind_pure meas_coin, outProb_coin]
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    set q := u / 2 ^ n
    simp only [ite_true, Bool.false_eq_true, ite_false]
    by_cases h1 : 2 * r + 1 = q
    · rw [ite_eq_left (show q / 2 = r by omega), ite_eq_left h1, ite_eq_right (by omega)]
      simp [pow_succ, mul_comm]
    · by_cases h0 : 2 * r + 0 = q
      · rw [ite_eq_left (show q / 2 = r by omega), ite_eq_right h1, ite_eq_left h0]
        simp [pow_succ, mul_comm]
      · rw [ite_eq_right (show q / 2 ≠ r by omega), ite_eq_right h1, ite_eq_right h0]
        simp

/-- **The `n` fair bits are uniform** on `{0, …, 2ⁿ − 1}`. -/
theorem bitsDraw_law (n u : ℕ) :
    (bitsDraw n).outProb (· = u) = if u < 2 ^ n then 2⁻¹ ^ n else 0 := by
  rw [bitsDraw, iterate_bitPass_law]
  exact if_congr (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)) rfl rfl

end Comp

/-! ### Binary search (PDF p. 30) -/

/-- Binary search on `[lo, hi)` for `r` with `s(r+1) ≤ u < s(r)`: keep `s(hi) ≤ u < s(lo)` and
halve `hi − lo` until `hi = lo + 1`. -/
def bsearch (s : ℕ → ℤ) (u : ℤ) (lo hi : ℕ) : ℕ :=
  if h : lo + 1 < hi then
    if s ((lo + hi) / 2) ≤ u then bsearch s u lo ((lo + hi) / 2)
    else bsearch s u ((lo + hi) / 2) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- The search stays in `[lo, max lo (hi − 1)]`: it never returns the excluded endpoint `hi`. -/
theorem bsearch_mem (s : ℕ → ℤ) (u : ℤ) (lo hi : ℕ) :
    lo ≤ bsearch s u lo hi ∧ bsearch s u lo hi ≤ max lo (hi - 1) := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    rw [bsearch]
    split_ifs with h1 h2
    · have := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
      omega
    · have := ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi rfl
      omega
    · omega

/-- **The search finds `r` with `s(r+1) ≤ u < s(r)`**, `lo ≤ r < hi`, when `s(hi) ≤ u < s(lo)`. -/
theorem bsearch_spec (s : ℕ → ℤ) (u : ℤ) (lo hi : ℕ) (hlh : lo < hi) (hhi : s hi ≤ u)
    (hlo : u < s lo) :
    lo ≤ bsearch s u lo hi ∧ bsearch s u lo hi < hi ∧ s (bsearch s u lo hi + 1) ≤ u ∧
      u < s (bsearch s u lo hi) := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    rw [bsearch]
    split_ifs with h1 h2
    · have := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) h2 hlo rfl
      omega
    · have := ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi (by omega) hhi
        (by push Not at h2; exact h2) rfl
      omega
    · have : hi = lo + 1 := by omega
      subst this
      exact ⟨le_rfl, by omega, hhi, hlo⟩

/-- On a stretch where `s` decreases strictly at every step, it is antitone. -/
theorem antitone_of_step {s : ℕ → ℤ} {lo hi : ℕ}
    (hs : ∀ a, lo ≤ a → a < hi → s (a + 1) < s a) {a b : ℕ} (ha : lo ≤ a) (hab : a ≤ b)
    (hb : b ≤ hi) : s b ≤ s a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (hs b (by omega) (by omega)).le.trans (ih (by omega))

/-- Where `s` decreases strictly on `[lo, hi]`, at most one `r ∈ [lo, hi)` has
`s(r+1) ≤ u < s(r)`. -/
theorem bracket_unique {s : ℕ → ℤ} {lo hi : ℕ} (hs : ∀ a, lo ≤ a → a < hi → s (a + 1) < s a)
    {u : ℤ} {r r' : ℕ} (hr : lo ≤ r) (hr' : lo ≤ r') (hrh : r < hi) (hrh' : r' < hi)
    (h1 : s (r + 1) ≤ u) (h2 : u < s r) (h1' : s (r' + 1) ≤ u) (h2' : u < s r') : r = r' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := antitone_of_step hs (by omega : lo ≤ r + 1) (by omega : r + 1 ≤ r') (by omega)
    omega
  · have := antitone_of_step hs (by omega : lo ≤ r' + 1) (by omega : r' + 1 ≤ r) (by omega)
    omega


/-- One step of `bsearch` as a state transition on `(lo, hi)`: halve while `lo + 1 < hi`, then keep
the state. -/
def searchStep (s : ℕ → ℤ) (u : ℤ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 + 1 < st.2 then
    if s ((st.1 + st.2) / 2) ≤ u then (st.1, (st.1 + st.2) / 2) else ((st.1 + st.2) / 2, st.2)
  else st

/-- **`n` search steps with `hi − lo ≤ n + 1` end at `bsearch`**: every step that halves shortens
`[lo, hi)` by at least one, and the steps after the search is down to one point keep it. -/
theorem searchStep_fold (s : ℕ → ℤ) (u : ℤ) : ∀ (n lo hi : ℕ), hi - lo ≤ n + 1 →
    ((List.replicate n ()).foldl (fun st _ => searchStep s u st) (lo, hi)).1 =
      bsearch s u lo hi
  | 0, lo, hi, h => by
    rw [List.replicate_zero, List.foldl_nil, bsearch, dite_eq_right (by omega)]
  | n + 1, lo, hi, h => by
    rw [List.replicate_succ, List.foldl_cons]
    by_cases h1 : lo + 1 < hi
    · rw [bsearch, dite_eq_left h1]
      simp only [searchStep, h1, ↓reduceIte]
      split_ifs with h2
      · exact searchStep_fold s u n lo ((lo + hi) / 2) (by omega)
      · exact searchStep_fold s u n ((lo + hi) / 2) hi (by omega)
    · have e : searchStep s u (lo, hi) = (lo, hi) := by simp [searchStep, h1]
      rw [e]
      exact searchStep_fold s u n lo hi (by omega)

/-! ### Powers of `ζ̂` in fixed point (PDF p. 30) -/

/-- One pass of the fixed-point power `x ≈ t ζᵐ` (`ζ = s/t`) by square-and-multiply, on the
exponent prefix `m`: from `x ≈ t ζ^{⌊m/2⌋}`, the square truncated to the scale `t`,
`⌊x²/t⌋ ≈ t ζ^{2⌊m/2⌋}`, and for odd `m` the product with `s` truncated, `⌊⌊x²/t⌋ s/t⌋`; the pass
for the empty prefix `m = 0` keeps `x`. -/
def fxPowStep (t s : ℤ) (m : ℕ) (x : ℤ) : ℤ :=
  if m = 0 then x else if m % 2 = 0 then x * x / t else x * x / t * s / t

/-- **`t ζⁿ` in fixed point** (`ζ = s/t`, `t = 2^{6P}` for `S̃`): square-and-multiply over the
prefixes of `n` (`Primitives.powExps`), every product truncated to the scale `t`, from `t ≈ t ζ⁰`.
A lower approximation, `0 ≤ t ζⁿ − fxPow t s n ≤ n` for `0 ≤ s ≤ t` (`fxPow_err`). -/
def fxPow (t s : ℤ) (n : ℕ) : ℤ :=
  (Primitives.powExps n (n + 1)).foldl (fun x m => fxPowStep t s m x) t

/-- **`t (1 − ζ) Ŝ(a)` in fixed point** (PDF p. 30, the closed form
`Ŝ(a) = (2a+1) ζ̂^a + 2(ζ̂^{a+1} − ζ̂^{W+1})/(1 − ζ̂)` times `1 − ζ̂`): with `x_n = fxPow t s n` and
`xW ≈ t ζ^{W+1}`, `(2a+1)(x_a − x_{a+1}) + 2(x_{a+1} − xW)` (`one_sub_mul_Shat`,
`RadiusParams.fxNum_err`). -/
def scaledShatFx (t s xW : ℤ) (a : ℕ) : ℤ :=
  (2 * (a : ℤ) + 1) * (fxPow t s a - fxPow t s (a + 1)) + 2 * (fxPow t s (a + 1) - xW)

/-- `x` is the stage `m` of `fxPow t s` as a lower approximation of `t ζᵐ` (`ζ = s/t`):
`0 ≤ x ≤ t ζᵐ`, `x = t` for `m = 0`, and `t ζᵐ − x ≤ m − 1` for `m ≥ 1`. -/
def FxPowLower (t : ℕ) (s : ℤ) (m : ℕ) (x : ℤ) : Prop :=
  0 ≤ x ∧ (x : ℝ) ≤ t * ((s : ℝ) / t) ^ m ∧ (m = 0 → x = t) ∧
    (1 ≤ m → (t : ℝ) * ((s : ℝ) / t) ^ m - x ≤ m - 1)

/-- One pass keeps the lower approximation: from stage `⌊m/2⌋` to stage `m`. -/
theorem fxPowStep_lower {t : ℕ} (ht : 0 < t) {s : ℤ} (hs0 : 0 ≤ s) (hst : s ≤ t) (m : ℕ)
    {x : ℤ} (h : FxPowLower t s (m / 2) x) : FxPowLower t s m (fxPowStep t s m x) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hζ0 : (0 : ℝ) ≤ (s : ℝ) / t := div_nonneg hsR htR.le
  have hζ1 : (s : ℝ) / t ≤ 1 := (div_le_one htR).2 (by exact_mod_cast hst)
  have hdiv : ∀ y : ℤ, ((y / (t : ℤ) : ℤ) : ℝ) ≤ (y : ℝ) / t ∧
      (y : ℝ) / t < ((y / (t : ℤ) : ℤ) : ℝ) + 1 := fun y => by
    have e : ⌊(y : ℝ) / (t : ℝ)⌋ = y / (t : ℤ) := by
      rw [Int.floor_div_natCast, Int.floor_intCast]
    rw [← e]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨hx0, hxX, hx00, hxe⟩ := h
  set ζ : ℝ := (s : ℝ) / t with hζdef
  unfold fxPowStep
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_left rfl]; exact ⟨hx0, hxX, hx00, hxe⟩
  have hm0 : m ≠ 0 := by omega
  rw [ite_eq_right hm0]
  by_cases hk : m / 2 = 0
  · have hm1 : m = 1 := by omega
    subst hm1
    have hx : x = t := hx00 hk
    subst hx
    have e1 : (t : ℤ) * t / t = t := Int.mul_ediv_cancel _ ht0
    have e2 : (t : ℤ) * s / t = s := Int.mul_ediv_cancel_left _ ht0
    rw [ite_eq_right (by norm_num), e1, e2]
    have e3 : (t : ℝ) * ζ ^ 1 = s := by rw [pow_one, hζdef]; field_simp
    refine ⟨hs0, by rw [e3], fun h => absurd h one_ne_zero, fun _ => by rw [e3]; simp⟩
  set k := m / 2 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hek := hxe hk1
  have hXk : (t : ℝ) * ζ ^ k ≤ t := mul_le_of_le_one_right htR.le (pow_le_one₀ hζ0 hζ1)
  have hxR0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  obtain ⟨hq1, hq2⟩ := hdiv (x * x)
  push_cast at hq1 hq2
  have hq0 : 0 ≤ x * x / (t : ℤ) := Int.ediv_nonneg (mul_self_nonneg x) (by positivity)
  set q : ℤ := x * x / (t : ℤ) with hqdef
  have hX2 : (t : ℝ) * ζ ^ (2 * k) = ((t : ℝ) * ζ ^ k) * ((t : ℝ) * ζ ^ k) / t := by
    field_simp; ring
  have hqup : (q : ℝ) ≤ t * ζ ^ (2 * k) := by
    rw [hX2]
    refine hq1.trans (div_le_div_of_nonneg_right ?_ htR.le)
    exact mul_le_mul hxX hxX hxR0 (hxR0.trans hxX)
  have hqerr : (t : ℝ) * ζ ^ (2 * k) - q ≤ 2 * k - 1 := by
    have h1 : ((t : ℝ) * ζ ^ k) * ((t : ℝ) * ζ ^ k) / t - (x : ℝ) * x / t ≤
        2 * ((t : ℝ) * ζ ^ k - x) := by
      rw [← sub_div, div_le_iff₀ htR]
      nlinarith
    rw [hX2]; linarith
  by_cases hpar : m % 2 = 0
  · rw [ite_eq_left hpar]
    have hm2 : m = 2 * k := by omega
    refine ⟨hq0, by rw [hm2]; exact hqup, fun h => absurd h hm0, fun _ => ?_⟩
    rw [hm2]; push_cast; linarith
  · rw [ite_eq_right hpar]
    have hm2 : m = 2 * k + 1 := by omega
    obtain ⟨hr1, hr2⟩ := hdiv (q * s)
    push_cast at hr1 hr2
    have hr0 : 0 ≤ q * s / (t : ℤ) := Int.ediv_nonneg (mul_nonneg hq0 hs0) (by positivity)
    have hqζ : (q : ℝ) * s / t = q * ζ := by rw [hζdef, mul_div_assoc]
    rw [hqζ] at hr1 hr2
    have hXm : (t : ℝ) * ζ ^ (2 * k + 1) = ((t : ℝ) * ζ ^ (2 * k)) * ζ := by ring
    have hq0R : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    refine ⟨hr0, ?_, fun h => absurd h hm0, fun _ => ?_⟩
    · rw [hm2, hXm]
      exact hr1.trans (mul_le_mul_of_nonneg_right hqup hζ0)
    · rw [hm2, hXm]
      have h1 : ((t : ℝ) * ζ ^ (2 * k) - q) * ζ ≤ (t : ℝ) * ζ ^ (2 * k) - q :=
        mul_le_of_le_one_right (by linarith) hζ1
      push_cast
      nlinarith

/-- **The error of the fixed-point power** (truncation in square-and-multiply, `0 ≤ s ≤ t`):
`0 ≤ fxPow t s n ≤ t ζⁿ` and `t ζⁿ − fxPow t s n ≤ n`, `ζ = s/t`. -/
theorem fxPow_err {t : ℕ} (ht : 0 < t) {s : ℤ} (hs0 : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    0 ≤ fxPow t s n ∧ (fxPow t s n : ℝ) ≤ t * ((s : ℝ) / t) ^ n ∧
      (t : ℝ) * ((s : ℝ) / t) ^ n - fxPow t s n ≤ n := by
  have hfold : ∀ (k : ℕ) (x : ℤ), FxPowLower t s (n / 2 ^ k) x →
      FxPowLower t s n ((Primitives.powExps n k).foldl (fun x m => fxPowStep t s m x) x) := by
    intro k
    induction k with
    | zero => intro x h; simpa [Primitives.powExps] using h
    | succ k ih =>
      intro x h
      rw [Primitives.powExps_succ, List.foldl_cons]
      apply ih
      have e : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [e] at h
      exact fxPowStep_lower ht hs0 hst _ h
  have h0 : n / 2 ^ (n + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_two_pow_self.trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hstart : FxPowLower t s (n / 2 ^ (n + 1)) t := by
    rw [h0]
    exact ⟨by positivity, by simp, fun _ => rfl, fun h => absurd h (by norm_num)⟩
  obtain ⟨e0, e1, e2, e3⟩ := hfold (n + 1) t hstart
  unfold fxPow
  refine ⟨e0, e1, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := e2 rfl
    simp [this]
  · have := e3 hn; linarith

/-- A fixed-point step keeps its state in `[0, t]` (for `0 ≤ s ≤ t`). -/
theorem fxPowStep_mem {t s : ℤ} (ht : 0 < t) (hs0 : 0 ≤ s) (hst : s ≤ t) (m : ℕ) {x : ℤ}
    (hx0 : 0 ≤ x) (hxt : x ≤ t) : 0 ≤ fxPowStep t s m x ∧ fxPowStep t s m x ≤ t := by
  have hq0 : 0 ≤ x * x / t := Int.ediv_nonneg (mul_nonneg hx0 hx0) ht.le
  have hqt : x * x / t ≤ t :=
    (Int.ediv_le_ediv ht (mul_le_mul hxt hxt hx0 ht.le)).trans_eq (Int.mul_ediv_cancel _ ht.ne')
  unfold fxPowStep
  split_ifs
  · exact ⟨hx0, hxt⟩
  · exact ⟨hq0, hqt⟩
  · exact ⟨Int.ediv_nonneg (mul_nonneg hq0 hs0) ht.le,
      (Int.ediv_le_ediv ht (mul_le_mul hqt hst hs0 ht.le)).trans_eq
        (Int.mul_ediv_cancel _ ht.ne')⟩

/-- `0 ≤ fxPow t s n ≤ t` (for `0 ≤ s ≤ t`). -/
theorem fxPow_mem {t s : ℤ} (ht : 0 < t) (hs0 : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    0 ≤ fxPow t s n ∧ fxPow t s n ≤ t := by
  unfold fxPow
  suffices h : ∀ (l : List ℕ) (x : ℤ), 0 ≤ x → x ≤ t →
      0 ≤ l.foldl (fun x m => fxPowStep t s m x) x ∧ l.foldl (fun x m => fxPowStep t s m x) x ≤ t
    from h _ t ht.le le_rfl
  intro l
  induction l with
  | nil => intro x h0 h1; exact ⟨h0, h1⟩
  | cons m l ih =>
    intro x h0 h1
    obtain ⟨a, b⟩ := fxPowStep_mem ht hs0 hst m h0 h1
    exact ih _ a b

/-- `|scaledShatFx t s xW a| ≤ (2a + 3) t` (for `0 ≤ s ≤ t` and `0 ≤ xW ≤ t`). -/
theorem scaledShatFx_abs {t s xW : ℤ} (ht : 0 < t) (hs0 : 0 ≤ s) (hst : s ≤ t) (hxW0 : 0 ≤ xW)
    (hxWt : xW ≤ t) (a : ℕ) : |scaledShatFx t s xW a| ≤ (2 * (a : ℤ) + 3) * t := by
  obtain ⟨h1, h2⟩ := fxPow_mem ht hs0 hst a
  obtain ⟨h3, h4⟩ := fxPow_mem ht hs0 hst (a + 1)
  have hc : (0 : ℤ) ≤ 2 * a + 1 := by positivity
  have p1 := mul_le_mul_of_nonneg_left (show fxPow t s a - fxPow t s (a + 1) ≤ t by linarith) hc
  have p2 := mul_le_mul_of_nonneg_left (show -t ≤ fxPow t s a - fxPow t s (a + 1) by linarith) hc
  unfold scaledShatFx
  rw [abs_le]; constructor <;> nlinarith

/-! ### Powers by `mul` (§2.1) -/

namespace Primitives

variable (prim : Primitives)

/-- One pass of `powC`: `p ↦ p a` by `mul` (§2.1). -/
noncomputable def powPass (a : ℤ) (_ : Unit) (p : ℤ) : Comp ℤ := (prim.mul p a).run

/-- `aᵏ` by `k` multiplications (§2.1), as an overwrite loop (`Comp.iterate`) whose state, the
power so far, is overwritten at each pass; the loop counter is not charged. -/
noncomputable def powC (a : ℤ) (k : ℕ) : Comp ℤ :=
  Comp.iterate (prim.powPass a) (List.replicate k ()) 1

theorem out_powPass (a : ℤ) (u : Unit) (p : ℤ) (ω : ℕ → Bool) :
    (prim.powPass a u p).out ω = some (p * a) := rfl

theorem foldl_mul_pow (a : ℤ) : ∀ (k : ℕ) (s : ℤ),
    (List.replicate k ()).foldl (fun s _ => s * a) s = s * a ^ k
  | 0, s => by simp
  | k + 1, s => by
    rw [List.replicate_succ, List.foldl_cons, foldl_mul_pow a k]; ring

theorem out_powC (a : ℤ) : ∀ (k : ℕ) (ω : ℕ → Bool), (prim.powC a k).out ω = some (a ^ k) := by
  intro k ω
  rw [powC, Comp.out_iterate_foldl _ (fun _ p => p * a) (prim.out_powPass a), foldl_mul_pow,
    one_mul]

theorem meas_powC (a : ℤ) : ∀ k : ℕ, (prim.powC a k).Meas :=
  fun _ => Comp.meas_iterate _ (fun _ _ => DetCost.meas_run _) _ _

theorem returns_powC (a : ℤ) (k : ℕ) : (prim.powC a k).Returns :=
  Comp.returns_of_out (prim.out_powC a k)

/-- **One pass of the fixed-point power** (`fxPowStep`) by §2.1 primitives (PDF p. 7): the square
`x²` (`mul`) truncated to the scale `t` (`divmod`, `divC`), and for odd `m` its product with `s`
(`mul`) truncated (`divmod`); the empty prefix `m = 0` and the parity of `m` are loop control
(exponent halving and parity test in square-and-multiply, `docs/costs.md` §A), not charged. -/
@[glue_allow HMod.hMod@Nat rHalve]
noncomputable def fxPowPass (t s : ℤ) (m : ℕ) (x : ℤ) : Comp ℤ :=
  if m = 0 then Comp.pure x else
    (prim.mul x x).run >>=ᶜ fun q => prim.divC q t >>=ᶜ fun qr =>
    if m % 2 = 0 then Comp.pure qr.1 else
      (prim.mul qr.1 s).run >>=ᶜ fun q' => prim.divC q' t >>=ᶜ fun qr' => Comp.pure qr'.1

/-- **`t ζⁿ` in fixed point by square-and-multiply** (value `fxPow`): an overwrite loop
(`Comp.iterate`) over the prefixes of `n` (`Primitives.powExps`; the bound `n + 1` on the number of
prefixes is termination fuel, the passes on the empty prefix are `pure`). -/
@[glue_allow HAdd.hAdd@Nat rFuel, glue_allow Primitives.powExps rHalve]
noncomputable def fxPowC (t s : ℤ) (n : ℕ) : Comp ℤ :=
  Comp.iterate (prim.fxPowPass t s) (powExps n (n + 1)) t

/-- **`t (1 − ζ̂) Ŝ(a)` in fixed point** (value `scaledShatFx`), by §2.1 primitives: `x_a`, `a + 1`
(`add`), `x_{a+1}` (`fxPowC`), `2a + 1` (`mul`, `add`), `x_a − x_{a+1}` (`subC`), the product
(`mul`), `x_{a+1} − xW` (`subC`), its double (`mul`) and the sum (`add`). -/
noncomputable def scaledShatC (t s xW : ℤ) (a : ℕ) : Comp ℤ :=
  prim.fxPowC t s a >>=ᶜ fun xa =>
  (prim.add a 1).run >>=ᶜ fun a1 =>
  prim.fxPowC t s a1.toNat >>=ᶜ fun xa1 =>
  (prim.mul 2 a).run >>=ᶜ fun a2 =>
  (prim.add a2 1).run >>=ᶜ fun c =>
  prim.subC xa xa1 >>=ᶜ fun d1 =>
  (prim.mul c d1).run >>=ᶜ fun p1 =>
  prim.subC xa1 xW >>=ᶜ fun d2 =>
  (prim.mul 2 d2).run >>=ᶜ fun p2 =>
  (prim.add p1 p2).run

theorem out_fxPowPass (t s : ℤ) (m : ℕ) (x : ℤ) (ω : ℕ → Bool) :
    (prim.fxPowPass t s m x).out ω = some (fxPowStep t s m x) := by
  unfold fxPowPass fxPowStep
  by_cases h0 : m = 0
  · simp only [h0, ↓reduceIte]; rfl
  · by_cases h2 : m % 2 = 0
    · simp only [h0, h2, ↓reduceIte, Comp.out_bind, DetCost.out_run, Option.bind_some,
        prim.out_divC]
      rfl
    · simp only [h0, h2, ↓reduceIte, Comp.out_bind, DetCost.out_run, Option.bind_some,
        prim.out_divC]
      rfl

theorem ok_fxPowPass (t s : ℤ) (m : ℕ) (x : ℤ) : (prim.fxPowPass t s m x).Ok := by
  unfold fxPowPass
  split_ifs
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
      Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
        Comp.ok_pure _

theorem out_fxPowC (t s : ℤ) (n : ℕ) (ω : ℕ → Bool) :
    (prim.fxPowC t s n).out ω = some (fxPow t s n) :=
  Comp.out_iterate_foldl _ (fun m x => fxPowStep t s m x) (prim.out_fxPowPass t s) _ _ _

theorem ok_fxPowC (t s : ℤ) (n : ℕ) : (prim.fxPowC t s n).Ok :=
  ⟨Comp.meas_iterate _ (fun m x => (prim.ok_fxPowPass t s m x).1) _ _,
    Comp.returns_iterate _ (fun m x => (prim.ok_fxPowPass t s m x).2) _ _⟩

theorem out_scaledShatC (t s xW : ℤ) (a : ℕ) (ω : ℕ → Bool) :
    (prim.scaledShatC t s xW a).out ω = some (scaledShatFx t s xW a) := by
  have e : ((a : ℤ) + 1).toNat = a + 1 := by omega
  simp only [scaledShatC, Comp.out_bind, prim.out_fxPowC, DetCost.out_run, Option.bind_some,
    prim.out_subC, e]
  rfl

theorem ok_scaledShatC (t s xW : ℤ) (a : ℕ) : (prim.scaledShatC t s xW a).Ok := by
  unfold scaledShatC
  refine Comp.ok_bind (prim.ok_fxPowC _ _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_fxPowC _ _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => DetCost.ok_run _

end Primitives

/-! ### The tables (PDF p. 30) -/

namespace Params

variable (P : Params)

/-- `α_Lap = Λ₀/W` (Definition 4.1(3), PDF p. 29; the same number as `PolyCtx.αLap`). -/
noncomputable def αL : ℝ := (P.Λ0 : ℝ) / P.W

/-- The precision `P := ⌈8 ln̂(M)⌉` (PDF p. 30). -/
noncomputable def prec : ℕ := ⌈8 * P.lnh (P.M : ℚ)⌉₊

/-- `2^{2P} ∑_{i=0}^{P} (−α_Lap)^i/i!` "truncating … in precision `2P`" (PDF p. 30): every term
truncated to a multiple of `2^{−2P}`. -/
noncomputable def zetaSeries : ℤ :=
  ∑ i ∈ Finset.range (P.prec + 1), ⌊(2 : ℝ) ^ (2 * P.prec) * ((-P.αL) ^ i / i.factorial)⌋

/-- `ζ̂ = zetaNum / 2^P ∈ 2^{−P}ℤ` (PDF p. 30): the truncated series rounded to the nearest multiple
of `2^{−P}`. -/
noncomputable def zetaNum : ℤ := ⌊(P.zetaSeries : ℝ) / 2 ^ P.prec + 1 / 2⌋

/-- The dyadic number `z / 2^P` (`ζ̂` when `z = zetaNum`). -/
noncomputable def zq (z : ℤ) : ℝ := z / 2 ^ P.prec

/-- `π̂(R) := ζ̂^R − ζ̂^{R+1}` (`W_cut ≤ R < W`), `π̂(W) := ζ̂^W` (PDF p. 30). -/
noncomputable def piHat (z : ℤ) (R : ℕ) : ℝ :=
  if R < P.W then P.zq z ^ R - P.zq z ^ (R + 1) else P.zq z ^ P.W

/-- `Ŝ(a) := ∑_{R=a}^{W} (2R+1) π̂(R)` (PDF p. 30). -/
noncomputable def Shat (z : ℤ) (a : ℕ) : ℝ :=
  ∑ R ∈ Finset.Icc a P.W, (2 * (R : ℝ) + 1) * P.piHat z R

/-- `Ẑ₁ := ∑_{R=W_cut}^{W} (2R+1) π̂(R) = Ŝ(W_cut)` (PDF p. 30). -/
noncomputable def Z1hat (z : ℤ) : ℝ := P.Shat z P.Wcut

/-- `q̂(R) := Ẑ₁^{−1} (2R+1) π̂(R)` (PDF p. 30). -/
noncomputable def qHat (z : ℤ) (R : ℕ) : ℝ := (2 * (R : ℝ) + 1) * P.piHat z R / P.Z1hat z

/-- The scale `t = 2^{6P}` of the fixed-point powers of `ζ̂` (PDF p. 30: `S̃` is evaluated to error
`2^{−5P}`; one more `P` bits absorb the error of the powers, `RadiusParams.ratio_err`). -/
noncomputable abbrev fxScale : ℤ := 2 ^ (6 * P.prec)

/-- `ζ̂ = z/2^P` at the scale `t = 2^{6P}`: `z 2^{5P}`. -/
noncomputable abbrev fxZeta (z : ℤ) : ℤ := z * 2 ^ (5 * P.prec)

/-- `t ζ̂^{W+1}` in fixed point. -/
noncomputable abbrev fxPowW (z : ℤ) : ℤ := fxPow P.fxScale (P.fxZeta z) (P.W + 1)

/-- `A ≈ t (1 − ζ̂) Ŝ(a)`, the fixed-point numerator of `Ŝ(a)/Ẑ₁`. -/
noncomputable abbrev fxNum (z : ℤ) (a : ℕ) : ℤ := scaledShatFx P.fxScale (P.fxZeta z) (P.fxPowW z) a

/-- `B ≈ t (1 − ζ̂) Ẑ₁`, the fixed-point denominator of `Ŝ(a)/Ẑ₁` (`Ẑ₁ = Ŝ(W_cut)`). -/
noncomputable abbrev fxDen (z : ℤ) : ℤ := P.fxNum z P.Wcut

/-- `2^{4P} S̃(a)` (PDF p. 30): "`S̃(W_cut) := 1`, `S̃(W+1) := 0`, and rounding `Ŝ(a)/Ẑ₁`
(evaluated to error `2^{−5P}`) to the nearest multiple of `2^{−4P}` for `W_cut < a ≤ W`". With
`t = 2^{6P}` and `ζ̂ = z/2^P`, `Ŝ(a)/Ẑ₁` is evaluated as `A/B`, `A = fxNum z a` and `B = fxDen z`
the fixed-point values of `t (1 − ζ̂) Ŝ(a)` and `t (1 − ζ̂) Ẑ₁` (the paper's closed form with the
common factor `1 − ζ̂` cleared), to error `≤ 2^{−5P}` (`RadiusParams.ratio_err`); `A/B` is then
rounded to the nearest multiple of `2^{−4P}` exactly:
`⌊2^{4P} A/B + 1/2⌋ = ⌊(2 · 2^{4P} A + B)/(2B)⌋`
(`RadiusParams.sTil_err`). -/
noncomputable def sTil (z : ℤ) (a : ℕ) : ℤ :=
  if a ≤ P.Wcut then 2 ^ (4 * P.prec)
  else if P.W < a then 0
  else (2 * 2 ^ (4 * P.prec) * P.fxNum z a + P.fxDen z) / (2 * P.fxDen z)

/-- `q̃(R) := S̃(R) − S̃(R+1)` (PDF p. 30). -/
noncomputable def qTil (z : ℤ) (R : ℕ) : ℝ := ((P.sTil z R - P.sTil z (R + 1) : ℤ) : ℝ) /
  2 ^ (4 * P.prec)

/-! ### The draws -/

variable (prim : Primitives)

/-- The value of one pass of the series loop (`zetaPass`): from `(S, a, b)`, with
`a' = a · (−Λ₀)`, `b' = b · W · i`, the new state `(S + ⌊a'/b'⌋, a', b')`. -/
def zetaStep (i : ℕ) (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (s.1 + s.2.1 * -(P.Λ0 : ℤ) / (s.2.2 * (P.W : ℤ) * (i : ℤ)), s.2.1 * -(P.Λ0 : ℤ),
    s.2.2 * (P.W : ℤ) * (i : ℤ))

/-- **One pass `i` (`1 ≤ i ≤ P`) of the series for `ζ̂`** (PDF p. 30: "truncating
`∑_{i=0}^{P} (−α_Lap)^i/i!` in precision `2P`"). The paper states no cost for computing `ζ̂`
(pp. 29–30), so it is the composition of §2.1 primitives (PDF p. 7) that computes it. With
`α_Lap = Λ₀/W`, the term `i` truncated to a multiple of `2^{−2P}` is
`2^{−2P} ⌊2^{2P} (−Λ₀)^i / (W^i i!)⌋`. The state `(S, a, b)` holds the partial sum `S` of the
numerators `⌊a_j/b_j⌋` (`j < i`) and `a = a_{i−1} = 2^{2P} (−Λ₀)^{i−1}`,
`b = b_{i−1} = W^{i−1} (i−1)!`; the pass forms `a_i = a · (−Λ₀)` (`mul`; the negation is free),
`b_i = (b · W) · i` (two `mul`), `⌊a_i/b_i⌋` (`divmod`; when `b_i = 0`, i.e. `W = 0`, the term is
`0`, and the zero test is not charged) and `S + ⌊a_i/b_i⌋` (`add`), overwriting the state. -/
noncomputable def zetaPass (i : ℕ) (s : ℤ × ℤ × ℤ) : Comp (ℤ × ℤ × ℤ) :=
  (prim.mul s.2.1 (-(P.Λ0 : ℤ))).run >>=ᶜ fun a =>
  (prim.mul s.2.2 (P.W : ℤ)).run >>=ᶜ fun w =>
  (prim.mul w (i : ℤ)).run >>=ᶜ fun b =>
  (if h : b = 0 then Comp.pure 0 else (prim.divmod a b h).run >>=ᶜ fun qr => Comp.pure qr.1) >>=ᶜ
    fun t => (prim.add s.1 t).run >>=ᶜ fun S => Comp.pure (S, a, b)

/-- **Computing `ζ̂`** (PDF p. 30): "Compute `ζ̂ ∈ 2^{−P}ℤ ∩ (0, 1)` with `P := ⌈8 ln̂(M)⌉` and
`|ζ̂ − e^{−α_Lap}| ≤ 2^{−P} ≤ W^{−5}` (as `8 ln 2 > 5.54 > 5`, truncating `∑_{i=0}^{P}
(−α_Lap)^i/i!` in precision `2P`)". The paper states no cost for this step (pp. 29–30: only the
lemma's total and the binary search's cost are stated), so it is the composition of §2.1
primitives (PDF p. 7: `add`, `mul`, `divmod`) that computes it, the loop an overwrite loop
(`Comp.iterate`; p. 8 "by overwriting `u`"):
`2^P` by `P` `mul` (`powC`); `2^{2P} = 2^P · 2^P` (`mul`), which is also the term `i = 0`; the
terms `i = 1, …, P` and their sum (`zetaPass`); then the rounding to the nearest multiple of
`2^{−P}`, `⌊S/2^P + 1/2⌋ = ⌊(2S + 2^P)/2^{P+1}⌋`: `2^{P+1} = 2 · 2^P`, `2S` (two `mul`),
`2S + 2^P` (`add`), the quotient (`divmod`; the zero test of `2^{P+1}` is not charged). Its value
is `zetaNum` (`out_zetaComp`). -/
noncomputable def zetaComp : Comp ℤ :=
  prim.powC 2 P.prec >>=ᶜ fun p =>
  (prim.mul p p).run >>=ᶜ fun A =>
  Comp.iterate (P.zetaPass prim) (List.range' 1 P.prec) (A, A, 1) >>=ᶜ fun s =>
  (prim.mul 2 p).run >>=ᶜ fun q =>
  (prim.mul 2 s.1).run >>=ᶜ fun s2 =>
  (prim.add s2 p).run >>=ᶜ fun r =>
  if h : q = 0 then Comp.pure 0 else (prim.divmod r q h).run >>=ᶜ fun qr => Comp.pure qr.1

/-- **One probe `S̃(a)`** (value `sTil`; PDF p. 30): `2^{4P}` for `a ≤ W_cut`, `0` for `a > W`
(comparisons, uncharged), and otherwise, from `t = 2^{6P}`, `s = z 2^{5P}`, `K = 2^{4P}`,
`xW ≈ t ζ̂^{W+1}` and `B = scaledShatFx … W_cut` computed once per radius (`radiusSearchC`):
`A ≈ t (1 − ζ̂) Ŝ(a)` (`scaledShatC`), `2K` (`mul`), `2K A + B` (`mul`, `add`), `2B` (`mul`) and the
quotient `⌊(2K A + B)/(2B)⌋ = ⌊K A/B + 1/2⌋` (`divmod`, `divC`; the zero test uncharged). -/
noncomputable def sTilC (t s K xW B : ℤ) (a : ℕ) : Comp ℤ :=
  if a ≤ P.Wcut then Comp.pure K else if P.W < a then Comp.pure 0 else
  prim.scaledShatC t s xW a >>=ᶜ fun A =>
  (prim.mul 2 K).run >>=ᶜ fun K2 =>
  (prim.mul K2 A).run >>=ᶜ fun KA =>
  (prim.add KA B).run >>=ᶜ fun num =>
  (prim.mul 2 B).run >>=ᶜ fun B2 =>
  prim.divC num B2 >>=ᶜ fun qr => Comp.pure qr.1

/-- **One step of the binary search** (PDF p. 30): on `[lo, hi)` with `lo + 1 < hi` (a comparison,
uncharged), the midpoint `⌊(lo + hi)/2⌋` (`add`, `divmod`), the probe `S̃(mid)` (`sTilC`) and the
comparison with `u` (uncharged) choose the half; a search already down to one point is kept. -/
@[glue_allow HAdd.hAdd@Nat rLin]
noncomputable def searchPass (t s K xW B : ℤ) (u : ℕ) (_ : Unit) (st : ℕ × ℕ) : Comp (ℕ × ℕ) :=
  if st.1 + 1 < st.2 then
    (prim.add st.1 st.2).run >>=ᶜ fun l => prim.divC l 2 >>=ᶜ fun qr =>
    P.sTilC prim t s K xW B qr.1.toNat >>=ᶜ fun v =>
    Comp.pure (if v ≤ (u : ℤ) then (st.1, qr.1.toNat) else (qr.1.toNat, st.2))
  else Comp.pure st

/-- **The binary search for one radius** (PDF p. 30: "locate `R_i ∈ {W_cut, …, W}` with
`S̃(R_i + 1) ≤ U < S̃(R_i)` by binary search in `⌈log₂ W⌉` steps"), with `U = u/2^{4P}`, by §2.1
primitives: `t = 2^{6P}`, `2^{5P}` and `K = 2^{4P}` (`powC`), `s = z 2^{5P}` (`mul`), `W + 1`
(`add`), `xW = fxPow t s (W+1)` (`fxPowC`) and `B = scaledShatFx t s xW W_cut` (`scaledShatC`),
then the overwrite loop (`Comp.iterate`) of search steps (`searchPass`) on `[W_cut, W + 1)`. The
loop runs `W + 1` passes, a termination fuel: a step on a search already down to one point is
`pure`, and at most `⌈log₂ W⌉` steps are not. Value `bsearch (P.sTil z) u W_cut (W + 1)`
(`out_radiusSearchC`). -/
@[glue_allow HMul.hMul@Nat rCount]
noncomputable def radiusSearchC (z : ℤ) (u : ℕ) : Comp ℕ :=
  prim.powC 2 (6 * P.prec) >>=ᶜ fun t =>
  prim.powC 2 (5 * P.prec) >>=ᶜ fun v =>
  (prim.mul z v).run >>=ᶜ fun s =>
  prim.powC 2 (4 * P.prec) >>=ᶜ fun K =>
  (prim.add P.W 1).run >>=ᶜ fun w1 =>
  prim.fxPowC t s w1.toNat >>=ᶜ fun xW =>
  prim.scaledShatC t s xW P.Wcut >>=ᶜ fun B =>
  Comp.iterate (P.searchPass prim t s K xW B u) (List.replicate w1.toNat ())
    (P.Wcut, w1.toNat) >>=ᶜ fun st => Comp.pure st.1

/-- **One radius** (PDF p. 30): "Draw `U ∈ 2^{−4P}ℤ ∩ [0,1)` from `4P` fair bits and locate
`R_i ∈ {W_cut, …, W}` with `S̃(R_i+1) ≤ U < S̃(R_i)` by binary search in `⌈log₂ W⌉` steps (time
`(ln N)^{O(1)}`, space `O(P)`)." The `4P` bits (`Comp.bitsDraw`), then the binary search computed
by §2.1 primitives (`radiusSearchC`). `z` is the numerator of `ζ̂`. -/
@[glue_allow HMul.hMul@Nat rCount]
noncomputable def radiusDraw (z : ℤ) : Comp ℕ :=
  Comp.bitsDraw (4 * P.prec) >>=ᶜ fun u => P.radiusSearchC prim z u

/-- One pass of `radiiDraw`: draw one radius `r` (`radiusDraw`) and overwrite entry `i` of the
vector of radii by `r`; nothing else is charged. -/
@[glue_allow Function.update rMove, glue_allow instDecidableEqFin rTest]
noncomputable def radiusPass (z : ℤ) {n : ℕ} (i : Fin n)
    (rs : Fin n → ℕ) : Comp (Fin n → ℕ) :=
  P.radiusDraw prim z >>=ᶜ fun r => Comp.pure (Function.update rs i r)

/-- `n` independent radii (PDF p. 30: "independent `R₀, …, R_d ∼ q̃`"). An overwrite loop
(`Comp.iterate`) over `i = 0, …, n − 1`: the state is the vector of radii, pass `i` overwriting
it with radius `i` drawn (`radiusPass`; entries not yet drawn are `0`). The loop counter is not
charged (the paper charges none). -/
noncomputable def radiiDraw (z : ℤ) (n : ℕ) : Comp (Fin n → ℕ) :=
  Comp.iterate (P.radiusPass prim z) (List.finRange n) fun _ => 0

/-- **The radius sampler** (PDF p. 30): compute `ζ̂`, then draw `R₀, …, R_d`. -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def radiusSampler : Comp (Fin (P.d + 1) → ℕ) :=
  P.zetaComp prim >>=ᶜ fun z => P.radiiDraw prim z (P.d + 1)

/-! ### Measurability and returning a value -/

theorem out_zetaPass (i : ℕ) (s : ℤ × ℤ × ℤ) (ω : ℕ → Bool) :
    (P.zetaPass prim i s).out ω = some (P.zetaStep i s) := by
  unfold zetaPass zetaStep
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]
  split_ifs with h
  · simp only [h, Int.ediv_zero]; rfl
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]; rfl

theorem meas_zetaPass (i : ℕ) (s : ℤ × ℤ × ℤ) : (P.zetaPass prim i s).Meas := by
  unfold zetaPass
  refine Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun b => Comp.meas_bind ?_ fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

/-- `2^{2P} ∑_{i=0}^{k} (−α_Lap)^i/i!` truncated termwise, as integers: the numerators
`⌊2^{2P} (−Λ₀)^i / (W^i i!)⌋` (`A = 2^{2P}`). -/
def zetaVal (A : ℤ) (k : ℕ) : ℤ × ℤ × ℤ :=
  (∑ i ∈ Finset.range (k + 1), A * (-(P.Λ0 : ℤ)) ^ i / ((P.W ^ i * i.factorial : ℕ) : ℤ),
    A * (-(P.Λ0 : ℤ)) ^ k, ((P.W ^ k * k.factorial : ℕ) : ℤ))

theorem zetaStep_val (A : ℤ) (k : ℕ) :
    P.zetaStep (k + 1) (P.zetaVal A k) = P.zetaVal A (k + 1) := by
  have hb : ((P.W ^ k * k.factorial : ℕ) : ℤ) * (P.W : ℤ) * ((k + 1 : ℕ) : ℤ) =
      ((P.W ^ (k + 1) * (k + 1).factorial : ℕ) : ℤ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  simp only [zetaStep, zetaVal]
  rw [hb, Finset.sum_range_succ (n := k + 1), pow_succ (-(P.Λ0 : ℤ)) k, mul_assoc]

theorem zeta_fold (A : ℤ) : ∀ k : ℕ,
    (List.range' 1 k).foldl (fun s i => P.zetaStep i s) (A, A, 1) = P.zetaVal A k
  | 0 => by simp [zetaVal]
  | k + 1 => by
    rw [List.range'_concat, List.foldl_append, zeta_fold A k, List.foldl_cons, List.foldl_nil,
      show 1 + 1 * k = k + 1 by ring, zetaStep_val]

/-- `⌊n/d⌋` of an integer by a natural number, in `ℝ`, is the integer quotient. -/
theorem floor_int_div_nat (n : ℤ) (d : ℕ) : ⌊(n : ℝ) / (d : ℝ)⌋ = n / (d : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

/-- The truncated term `i` (PDF p. 30, "in precision `2P`") is the integer quotient
`⌊2^{2P} (−Λ₀)^i / (W^i i!)⌋` (`α_Lap = Λ₀/W`; for `W = 0` both sides vanish when `i ≥ 1`). -/
theorem zetaTerm_eq (i : ℕ) :
    ⌊(2 : ℝ) ^ (2 * P.prec) * ((-P.αL) ^ i / i.factorial)⌋ =
      (2 : ℤ) ^ (2 * P.prec) * (-(P.Λ0 : ℤ)) ^ i / ((P.W ^ i * i.factorial : ℕ) : ℤ) := by
  rw [← floor_int_div_nat]
  congr 1
  unfold αL
  push_cast
  rw [← neg_div, div_pow]
  ring

theorem zetaSeries_eq :
    P.zetaSeries = (P.zetaVal ((2 : ℤ) ^ (2 * P.prec)) P.prec).1 := by
  simp only [zetaSeries, zetaVal, zetaTerm_eq]

/-- The rounding `⌊S/2^P + 1/2⌋ = ⌊(2S + 2^P)/2^{P+1}⌋`. -/
theorem round_eq (S : ℤ) (p : ℕ) :
    ⌊(S : ℝ) / 2 ^ p + 1 / 2⌋ = (2 * S + 2 ^ p) / ((2 ^ (p + 1) : ℕ) : ℤ) := by
  rw [← floor_int_div_nat]
  congr 1
  push_cast
  field_simp
  ring

/-- **The computed `ζ̂`**: `zetaComp` returns `zetaNum` on every coin sequence. -/
theorem out_zetaComp (ω : ℕ → Bool) : (P.zetaComp prim).out ω = some P.zetaNum := by
  unfold zetaComp
  have hq : (2 : ℤ) * 2 ^ P.prec ≠ 0 := by positivity
  simp only [Comp.out_bind, prim.out_powC, DetCost.out_run, Option.bind_some,
    Comp.out_iterate_foldl _ (fun i s => P.zetaStep i s) (P.out_zetaPass prim), zeta_fold, hq,
    ↓reduceDIte]
  simp only [Comp.out, Comp.pure, Option.map_some]
  rw [zetaNum, zetaSeries_eq, round_eq, ← pow_add, show P.prec + P.prec = 2 * P.prec by ring]
  congr 2
  push_cast; ring

theorem meas_zetaComp : (P.zetaComp prim).Meas := by
  unfold zetaComp
  refine Comp.meas_bind (prim.meas_powC _ _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (Comp.meas_iterate _ (P.meas_zetaPass prim) _ _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun q => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => ?_
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem returns_zetaComp : (P.zetaComp prim).Returns := Comp.returns_of_out (P.out_zetaComp prim)

/-- The probe `sTilC` with the constants of `radiusSearchC` returns `S̃(a)`. -/
theorem out_sTilC (z : ℤ) (a : ℕ) (ω : ℕ → Bool) :
    (P.sTilC prim P.fxScale (P.fxZeta z) (2 ^ (4 * P.prec)) (P.fxPowW z) (P.fxDen z) a).out ω =
      some (P.sTil z a) := by
  unfold sTilC sTil
  split_ifs
  · rfl
  · rfl
  · simp only [Comp.out_bind, prim.out_scaledShatC, DetCost.out_run, Option.bind_some,
      prim.out_divC]
    rfl

theorem ok_sTilC (t s K xW B : ℤ) (a : ℕ) : (P.sTilC prim t s K xW B a).Ok := by
  unfold sTilC
  split_ifs
  · exact Comp.ok_pure _
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (prim.ok_scaledShatC _ _ _ _) fun _ => Comp.ok_bind (DetCost.ok_run _)
      fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
      Comp.ok_pure _

theorem out_searchPass (z : ℤ) (u : ℕ) (x : Unit) (st : ℕ × ℕ) (ω : ℕ → Bool) :
    (P.searchPass prim P.fxScale (P.fxZeta z) (2 ^ (4 * P.prec)) (P.fxPowW z) (P.fxDen z) u x
      st).out ω = some (searchStep (P.sTil z) u st) := by
  unfold searchPass searchStep
  by_cases h : st.1 + 1 < st.2
  · simp only [h, ↓reduceIte]
    have e : (((st.1 : ℤ) + st.2) / 2).toNat = (st.1 + st.2) / 2 := by omega
    simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_divC, e,
      P.out_sTilC prim]
    rfl
  · simp only [h, ↓reduceIte]; rfl

theorem ok_searchPass (t s K xW B : ℤ) (u : ℕ) (x : Unit) (st : ℕ × ℕ) :
    (P.searchPass prim t s K xW B u x st).Ok := by
  unfold searchPass
  split_ifs
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
      Comp.ok_bind (P.ok_sTilC prim _ _ _ _ _ _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

/-- **The binary search computed by §2.1 primitives returns `bsearch` on `S̃`**, on every coin
sequence. -/
theorem out_radiusSearchC (z : ℤ) (u : ℕ) (ω : ℕ → Bool) :
    (P.radiusSearchC prim z u).out ω = some (bsearch (P.sTil z) u P.Wcut (P.W + 1)) := by
  have e : ((P.W : ℤ) + 1).toNat = P.W + 1 := by omega
  simp only [radiusSearchC, Comp.out_bind, prim.out_powC, DetCost.out_run, Option.bind_some, e,
    prim.out_fxPowC, prim.out_scaledShatC]
  have hit := Comp.out_iterate_foldl _ (fun _ st => searchStep (P.sTil z) u st)
    (P.out_searchPass prim z u) (List.replicate (P.W + 1) ()) (P.Wcut, P.W + 1)
  simp only [fxScale, fxZeta, fxPowW, fxDen, fxNum] at hit
  rw [hit, Option.bind_some]
  simp only [Comp.out, Comp.pure, Option.map_some]
  rw [searchStep_fold _ _ (P.W + 1) P.Wcut (P.W + 1) (by omega)]

theorem ok_radiusSearchC (z : ℤ) (u : ℕ) : (P.radiusSearchC prim z u).Ok := by
  unfold radiusSearchC
  exact Comp.ok_bind ⟨prim.meas_powC _ _, prim.returns_powC _ _⟩ fun _ =>
    Comp.ok_bind ⟨prim.meas_powC _ _, prim.returns_powC _ _⟩ fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind ⟨prim.meas_powC _ _, prim.returns_powC _ _⟩ fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_fxPowC _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_scaledShatC _ _ _ _) fun _ =>
    Comp.ok_bind ⟨Comp.meas_iterate _ (fun x st => (P.ok_searchPass prim _ _ _ _ _ _ x st).1) _ _,
      Comp.returns_iterate _ (fun x st => (P.ok_searchPass prim _ _ _ _ _ _ x st).2) _ _⟩
      fun _ => Comp.ok_pure _

theorem meas_radiusSearchC (z : ℤ) (u : ℕ) : (P.radiusSearchC prim z u).Meas :=
  (P.ok_radiusSearchC prim z u).1

theorem meas_radiusDraw (z : ℤ) : (P.radiusDraw prim z).Meas :=
  Comp.meas_bind (Comp.meas_bitsDraw _) fun _ => P.meas_radiusSearchC prim z _

theorem returns_radiusDraw (z : ℤ) : (P.radiusDraw prim z).Returns :=
  Comp.returns_bind (Comp.returns_bitsDraw _) fun _ =>
    Comp.returns_of_out (P.out_radiusSearchC prim z _)

theorem meas_radiusPass (z : ℤ) {n : ℕ} (i : Fin n) (rs : Fin n → ℕ) :
    (P.radiusPass prim z i rs).Meas :=
  Comp.meas_bind (P.meas_radiusDraw prim z) fun _ => Comp.meas_pure _

theorem returns_radiusPass (z : ℤ) {n : ℕ} (i : Fin n) (rs : Fin n → ℕ) :
    (P.radiusPass prim z i rs).Returns :=
  Comp.returns_bind (P.returns_radiusDraw prim z) fun _ => Comp.returns_pure _

theorem meas_radiiDraw (z : ℤ) (n : ℕ) : (P.radiiDraw prim z n).Meas :=
  Comp.meas_iterate _ (P.meas_radiusPass prim z) _ _

theorem returns_radiiDraw (z : ℤ)
    (n : ℕ) : (P.radiiDraw prim z n).Returns :=
  Comp.returns_iterate _ (P.returns_radiusPass prim z) _ _

theorem meas_radiusSampler : (P.radiusSampler prim).Meas :=
  Comp.meas_bind (P.meas_zetaComp prim) fun z => P.meas_radiiDraw prim z _

/-- The radius sampler returns a value on every coin sequence. -/
theorem returns_radiusSampler : (P.radiusSampler prim).Returns :=
  Comp.returns_bind (P.returns_zetaComp prim) fun z => P.returns_radiiDraw prim z _

/-! ### The laws -/

/-- **One radius lies in `[W_cut, max W_cut W]`**, on every coin sequence (PDF p. 30: "locate
`R_i ∈ {W_cut, …, W}`"; the binary search on `[W_cut, W + 1)` never returns `W + 1`). -/
theorem radiusDraw_mem
    (z : ℤ) : ∀ ω v, (P.radiusDraw prim z).out ω = some v →
    v ∈ Finset.Icc P.Wcut (max P.Wcut P.W) := by
  intro ω v h
  simp only [radiusDraw, Comp.out_bind, P.out_radiusSearchC prim] at h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Option.some.injEq] at h
  rw [← h, Finset.mem_Icc]
  have := bsearch_mem (P.sTil z) u P.Wcut (P.W + 1)
  rw [Nat.add_sub_cancel] at this
  exact this

/-- One radius: the probability of `R` is `2^{−4P}` times the number of `u < 2^{4P}` the
search sends to `R`. -/
theorem radiusDraw_outProb (z : ℤ) (R : ℕ) :
    (P.radiusDraw prim z).outProb (· = R) =
      ∑ u ∈ Finset.range (2 ^ (4 * P.prec)),
        (if bsearch (P.sTil z) u P.Wcut (P.W + 1) = R then 1 else 0) * 2⁻¹ ^ (4 * P.prec) := by
  rw [radiusDraw, Comp.outProb_bind_out (Comp.meas_bitsDraw _) fun _ =>
    P.meas_radiusSearchC prim z _]
  simp only [Comp.outProb_of_out (P.out_radiusSearchC prim z _)]
  rw [Comp.lintegral_out_returns (Comp.meas_bitsDraw _) (Comp.returns_bitsDraw _) _
    (fun ω v h => Finset.mem_range.2 (Comp.bitsDraw_lt _ ω v h))]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Comp.bitsDraw_law, ite_eq_left (Finset.mem_range.1 hu)]

/-- **The passes over distinct indices `l`**, from the vector `rs`: the result is `R` with
probability `∏_{i ∈ l} Pr[one radius = Rᵢ]` if `rs` agrees with `R` off `l`, else `0`. -/
theorem iterate_radiusPass_law (z : ℤ) {n : ℕ} (R : Fin n → ℕ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ rs : Fin n → ℕ,
      (Comp.iterate (P.radiusPass prim z) l rs).outProb (· = R) =
        if ∀ j, j ∉ l → rs j = R j then
          (l.map fun i => (P.radiusDraw prim z).outProb (· = R i)).prod else 0
  | [], _, rs => by
    classical
    rw [Comp.iterate_nil, Comp.outProb_pure]
    have : rs = R ↔ ∀ j, j ∉ ([] : List (Fin n)) → rs j = R j := by
      simp only [List.not_mem_nil, not_false_eq_true, forall_const]
      exact funext_iff
    by_cases h : rs = R
    · rw [ite_eq_left h, ite_eq_left (this.1 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]
  | i :: l, hl, rs => by
    classical
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rw [Comp.outProb_iterate_cons _ (P.meas_radiusPass prim z)]
    simp only [iterate_radiusPass_law z R l hl]
    rw [Comp.lintegral_out_ite_prop (P.meas_radiusPass prim z i rs), radiusPass,
      Comp.outProb_bind_pure (P.meas_radiusDraw prim z), List.map_cons, List.prod_cons]
    -- the event on the drawn radius `r`
    have hev : (fun r => ∀ j, j ∉ l → Function.update rs i r j = R j) =
        fun r => r = R i ∧ ∀ j, j ∉ i :: l → rs j = R j := by
      funext r
      apply propext
      constructor
      · intro h
        refine ⟨by simpa using h i hi, fun j hj => ?_⟩
        rw [List.mem_cons, not_or] at hj
        have := h j hj.2
        rwa [Function.update_of_ne hj.1] at this
      · rintro ⟨rfl, h⟩ j hj
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact h j (by simp [hji, hj])
    rw [hev]
    by_cases hC : ∀ j, j ∉ i :: l → rs j = R j
    · rw [ite_eq_left hC, show (fun r => r = R i ∧ ∀ j, j ∉ i :: l → rs j = R j) = (· = R i)
        from funext fun r => propext (and_iff_left hC)]
      exact mul_comm _ _
    · simp only [hC, and_false, ite_false]
      rw [Comp.outProb_eq_zero_of_never (fun _ _ _ h => h), mul_zero]

/-- **The radii are independent**: `Pr[(R₀, …, R_{n−1}) = R] = ∏ᵢ Pr[one radius = Rᵢ]`. -/
theorem radiiDraw_law (z : ℤ) (n : ℕ) (R : Fin n → ℕ) :
    (P.radiiDraw prim z n).outProb (· = R) =
      ∏ i, (P.radiusDraw prim z).outProb (· = R i) := by
  rw [radiiDraw, P.iterate_radiusPass_law prim z R _ (List.nodup_finRange n),
    ite_eq_left (fun j hj => absurd (List.mem_finRange j) hj), Fin.prod_univ_def]

/-- **The radius sampler's law**: `Pr[(R₀, …, R_d) = R] = ∏ᵢ Pr[radiusDraw(ζ̂) = Rᵢ]`. -/
theorem radiusSampler_law (R : Fin (P.d + 1) → ℕ) :
    (P.radiusSampler prim).outProb (· = R) =
      ∏ i, (P.radiusDraw prim P.zetaNum).outProb (· = R i) := by
  refine Comp.outProb_bind_const (P.meas_zetaComp prim) (fun z => P.meas_radiiDraw prim z _) _
    (· = P.zetaNum) (fun ω => ⟨P.zetaNum, P.out_zetaComp prim ω, rfl⟩) ?_
  rintro z rfl
  exact P.radiiDraw_law prim _ _ R

/-- `S̃` strictly decreasing on `{W_cut, …, W + 1}` (the paper's "nonincreasing `S̃`", with every
`q̃(R) > 0`; it holds for every sufficiently large `N`). -/
def RadiusGood (z : ℤ) : Prop :=
  P.Wcut ≤ P.W ∧ ∀ a, P.Wcut ≤ a → a ≤ P.W → P.sTil z (a + 1) < P.sTil z a

theorem sTil_Wcut (z : ℤ) : P.sTil z P.Wcut = 2 ^ (4 * P.prec) := by
  simp [sTil]

theorem sTil_W_succ (z : ℤ) (h : P.Wcut ≤ P.W) : P.sTil z (P.W + 1) = 0 := by
  simp only [sTil]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- **One radius has law `q̃`** (PDF p. 30: "locate `R_i ∈ {W_cut, …, W}` with
`S̃(R_i + 1) ≤ U < S̃(R_i)`"; `U` uniform on `2^{−4P}ℤ ∩ [0,1)`): when `S̃` decreases strictly,
`Pr[R] = q̃(R) = S̃(R) − S̃(R+1)` for `R ∈ {W_cut, …, W}`, and `0` otherwise. -/
theorem radiusDraw_law {z : ℤ} (hg : P.RadiusGood z) (R : ℕ) :
    (P.radiusDraw prim z).outProb (· = R) =
      if P.Wcut ≤ R ∧ R ≤ P.W then ENNReal.ofReal (P.qTil z R) else 0 := by
  classical
  obtain ⟨hWW, hdec⟩ := hg
  set s := P.sTil z
  set K := 2 ^ (4 * P.prec)
  have hs : ∀ a, P.Wcut ≤ a → a < P.W + 1 → s (a + 1) < s a := fun a h1 h2 =>
    hdec a h1 (by omega)
  have hs0 : s P.Wcut = (K : ℤ) := by simp [s, K, P.sTil_Wcut z]
  have hs1 : s (P.W + 1) = 0 := P.sTil_W_succ z hWW
  -- the search's result on every `u < K`
  have hsp : ∀ u ∈ Finset.range K, P.Wcut ≤ bsearch s u P.Wcut (P.W + 1) ∧
      bsearch s u P.Wcut (P.W + 1) < P.W + 1 ∧ s (bsearch s u P.Wcut (P.W + 1) + 1) ≤ u ∧
        (u : ℤ) < s (bsearch s u P.Wcut (P.W + 1)) := by
    intro u hu
    rw [Finset.mem_range] at hu
    exact bsearch_spec s u _ _ (by omega) (by rw [hs1]; positivity)
      (by rw [hs0]; exact_mod_cast hu)
  rw [radiusDraw_outProb, ← Finset.sum_mul, Finset.sum_boole]
  by_cases hR : P.Wcut ≤ R ∧ R ≤ P.W
  · rw [ite_eq_left hR]
    have hfil : (Finset.range K).filter (fun u : ℕ => bsearch s u P.Wcut (P.W + 1) = R) =
        (Finset.range K).filter (fun u : ℕ => s (R + 1) ≤ (u : ℤ) ∧ (u : ℤ) < s R) := by
      refine Finset.filter_congr fun u hu => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hsp u hu
      constructor
      · rintro rfl; exact ⟨h3, h4⟩
      · rintro ⟨h3', h4'⟩
        exact bracket_unique hs h1 hR.1 h2 (by omega) h3 h4 h3' h4'
    have hlo : 0 ≤ s (R + 1) := hs1 ▸ antitone_of_step hs (by omega) (by omega) le_rfl
    have hhi : s R ≤ K := hs0 ▸ antitone_of_step hs le_rfl hR.1 (by omega)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hlo
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hlo.trans (hs R hR.1 (by omega)).le)
    have hfil2 : (Finset.range K).filter (fun u : ℕ => s (R + 1) ≤ (u : ℤ) ∧ (u : ℤ) < s R) =
        Finset.Ico a b := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, ha, hb]
      rw [hb] at hhi
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by have : (b : ℤ) ≤ K := hhi; omega, by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hfil, hfil2, Nat.card_Ico, qTil]
    show _ = ENNReal.ofReal (((s R - s (R + 1) : ℤ) : ℝ) / 2 ^ (4 * P.prec))
    rw [ha, hb]
    have hab : a ≤ b := by have := hs R hR.1 (by omega); rw [ha, hb] at this; omega
    rw [show ((b : ℤ) - a : ℤ) = ((b - a : ℕ) : ℤ) by push_cast [hab]; ring, Int.cast_natCast,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  · rw [ite_eq_right hR]
    have : (Finset.range K).filter (fun u : ℕ => bsearch s u P.Wcut (P.W + 1) = R) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun u hu h => hR ?_
      obtain ⟨h1, h2, -, -⟩ := hsp u hu
      omega
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]

/-! ### The algebra of the tables (PDF p. 30) -/

theorem Icc_eq_insert {a b : ℕ} (h : a ≤ b) : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- **Telescoping** (PDF p. 30, "telescoping `∑_{R=m}^{W} π̂(R) = ζ̂^m`"). -/
theorem sum_piHat_Icc (z : ℤ) {m : ℕ} (hm : m ≤ P.W) :
    ∑ R ∈ Finset.Icc m P.W, P.piHat z R = P.zq z ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = P.W - k := ⟨P.W - m, by omega⟩
  induction k with
  | zero => simp [piHat]
  | succ k ih =>
    by_cases hk : k < P.W
    · rw [Icc_eq_insert (by omega), Finset.sum_insert (by simp), show P.W - (k + 1) + 1 = P.W - k
        by omega, ih (by omega), piHat, ite_eq_left (by omega), show P.W - k = P.W - (k + 1) + 1 by
        omega]
      ring
    · rw [show P.W - (k + 1) = P.W - k by omega]; exact ih (by omega)

/-- `Ŝ(a) = (2a+1) π̂(a) + Ŝ(a+1)` for `a ≤ W`. -/
theorem Shat_succ (z : ℤ) {a : ℕ} (ha : a ≤ P.W) :
    P.Shat z a = (2 * (a : ℝ) + 1) * P.piHat z a + P.Shat z (a + 1) := by
  rw [Shat, Icc_eq_insert ha, Finset.sum_insert (by simp)]
  rfl

/-- `Ŝ(W + 1) = 0` (the empty sum). -/
theorem Shat_W_succ (z : ℤ) : P.Shat z (P.W + 1) = 0 := by
  simp [Shat]

section Bounds

variable {P}

theorem piHat_ge (z : ℤ) (h0 : 0 ≤ P.zq z) (h1 : P.zq z ≤ 1) {R : ℕ} (hR : R ≤ P.W) :
    P.zq z ^ P.W * (1 - P.zq z) ≤ P.piHat z R := by
  unfold piHat
  split_ifs with h
  · rw [show P.zq z ^ R - P.zq z ^ (R + 1) = P.zq z ^ R * (1 - P.zq z) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hR) (by linarith)
  · exact mul_le_of_le_one_right (pow_nonneg h0 _) (by linarith)

theorem piHat_nonneg (z : ℤ) (h0 : 0 ≤ P.zq z) (h1 : P.zq z ≤ 1) {R : ℕ} (hR : R ≤ P.W) :
    0 ≤ P.piHat z R :=
  (mul_nonneg (pow_nonneg h0 _) (by linarith)).trans (piHat_ge z h0 h1 hR)

/-- `0 < Ẑ₁ ≤ 2W + 1` when `0 < ζ̂ < 1`. -/
theorem Z1hat_pos_le (z : ℤ) (h0 : 0 < P.zq z) (h1 : P.zq z < 1) (hW : P.Wcut ≤ P.W) :
    0 < P.Z1hat z ∧ P.Z1hat z ≤ 2 * P.W + 1 := by
  have hpi := fun R (hR : R ∈ Finset.Icc P.Wcut P.W) =>
    piHat_nonneg z h0.le h1.le (Finset.mem_Icc.1 hR).2
  constructor
  · unfold Z1hat Shat
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun R : ℕ =>
      (2 * (R : ℝ) + 1) * P.piHat z R) (fun R hR => mul_nonneg (by positivity) (hpi R hR))
      (Finset.mem_Icc.2 ⟨le_rfl, hW⟩))
    exact mul_pos (by positivity) (lt_of_lt_of_le (mul_pos (pow_pos h0 _) (by linarith))
      (piHat_ge z h0.le h1.le hW))
  · unfold Z1hat Shat
    calc ∑ R ∈ Finset.Icc P.Wcut P.W, (2 * (R : ℝ) + 1) * P.piHat z R
        ≤ ∑ R ∈ Finset.Icc P.Wcut P.W, (2 * (P.W : ℝ) + 1) * P.piHat z R :=
          Finset.sum_le_sum fun R hR => mul_le_mul_of_nonneg_right (by
            have := (Finset.mem_Icc.1 hR).2
            have : (R : ℝ) ≤ P.W := by exact_mod_cast this
            linarith) (hpi R hR)
      _ = (2 * (P.W : ℝ) + 1) * P.zq z ^ P.Wcut := by rw [← Finset.mul_sum, sum_piHat_Icc P z hW]
      _ ≤ (2 * (P.W : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0.le h1.le)
          (by positivity)
      _ = 2 * P.W + 1 := mul_one _

/-- `q̂(R) ≥ ζ̂^W (1 − ζ̂)/(2W + 1)` for `R ∈ {W_cut, …, W}`. -/
theorem qHat_ge (z : ℤ) (h0 : 0 < P.zq z) (h1 : P.zq z < 1) (hW : P.Wcut ≤ P.W) {R : ℕ}
    (hR : R ≤ P.W) : P.zq z ^ P.W * (1 - P.zq z) / (2 * P.W + 1) ≤ P.qHat z R := by
  obtain ⟨hZ0, hZ1⟩ := Z1hat_pos_le z h0 h1 hW
  have hp := piHat_ge z h0.le h1.le hR
  have hp0 : 0 ≤ P.zq z ^ P.W * (1 - P.zq z) := mul_nonneg (pow_nonneg h0.le _) (by linarith)
  unfold qHat
  calc P.zq z ^ P.W * (1 - P.zq z) / (2 * P.W + 1) ≤ P.zq z ^ P.W * (1 - P.zq z) / P.Z1hat z :=
        div_le_div_of_nonneg_left hp0 hZ0 hZ1
    _ ≤ P.piHat z R / P.Z1hat z := div_le_div_of_nonneg_right hp hZ0.le
    _ ≤ (2 * (R : ℝ) + 1) * P.piHat z R / P.Z1hat z := by
        apply div_le_div_of_nonneg_right _ hZ0.le
        have : 0 ≤ P.piHat z R := hp0.trans hp
        nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

/-- **The closed form of `Ŝ`, times `1 − ζ̂`** (PDF p. 30, "By telescoping"):
`(1 − ζ̂) Ŝ(a) = (2a+1)(ζ̂^a − ζ̂^{a+1}) + 2(ζ̂^{a+1} − ζ̂^{W+1})` for `a ≤ W`. -/
theorem one_sub_mul_Shat (z : ℤ) {a : ℕ} (ha : a ≤ P.W) :
    (1 - P.zq z) * P.Shat z a = (2 * (a : ℝ) + 1) * (P.zq z ^ a - P.zq z ^ (a + 1)) +
      2 * (P.zq z ^ (a + 1) - P.zq z ^ (P.W + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = P.W - k := ⟨P.W - a, by omega⟩
  induction k with
  | zero =>
    rw [Nat.sub_zero, Shat_succ P z le_rfl, Shat_W_succ, piHat, ite_eq_right (lt_irrefl _)]
    ring
  | succ k ih =>
    by_cases hk : k < P.W
    · set b := P.W - (k + 1) with hb
      have e : P.W - k = b + 1 := by omega
      rw [e] at ih
      have ih' := ih (by omega)
      rw [Shat_succ P z (show b ≤ P.W by omega), piHat, ite_eq_left (show b < P.W by omega),
        mul_add,
        ih']
      push_cast
      ring
    · rw [show P.W - (k + 1) = P.W - k by omega]; exact ih (by omega)

/-- **The paper's closed form** (PDF p. 30): "By telescoping,
`Ŝ(a) := ∑_{R=a}^{W} (2R+1) π̂(R) = (2a+1) ζ̂^a + 2(ζ̂^{a+1} − ζ̂^{W+1})/(1 − ζ̂)`
(`W_cut ≤ a ≤ W`)". -/
theorem Shat_closed_form (z : ℤ) (hζ : P.zq z ≠ 1) {a : ℕ} (ha : a ≤ P.W) :
    P.Shat z a = (2 * (a : ℝ) + 1) * P.zq z ^ a +
      2 * (P.zq z ^ (a + 1) - P.zq z ^ (P.W + 1)) / (1 - P.zq z) := by
  have h := P.one_sub_mul_Shat z ha
  have hne : (1 : ℝ) - P.zq z ≠ 0 := sub_ne_zero.2 (Ne.symm hζ)
  field_simp
  linear_combination h

/-- `0 ≤ Ŝ(a) ≤ Ẑ₁` for `W_cut ≤ a` when `0 ≤ ζ̂ ≤ 1`. -/
theorem Shat_nonneg_le_Z1hat (z : ℤ) (h0 : 0 ≤ P.zq z) (h1 : P.zq z ≤ 1) {a : ℕ}
    (ha : P.Wcut ≤ a) : 0 ≤ P.Shat z a ∧ P.Shat z a ≤ P.Z1hat z := by
  have hf : ∀ R ∈ Finset.Icc P.Wcut P.W, 0 ≤ (2 * (R : ℝ) + 1) * P.piHat z R := fun R hR =>
    mul_nonneg (by positivity) (piHat_nonneg z h0 h1 (Finset.mem_Icc.1 hR).2)
  have hsub : Finset.Icc a P.W ⊆ Finset.Icc P.Wcut P.W := Finset.Icc_subset_Icc ha le_rfl
  exact ⟨Finset.sum_nonneg fun R hR => hf R (hsub hR),
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun R hR _ => hf R hR⟩

/-! ### `ζ̂` (PDF p. 30) -/

/-- `(n+1)/(n! n) ≤ 1` for `n ≥ 2` (the remainder factor of `Real.exp_bound`). -/
theorem exp_bound_factor_le {n : ℕ} (hn : 2 ≤ n) :
    ((n.succ : ℕ) : ℝ) / (n.factorial * n) ≤ 1 := by
  have hf : n ≤ n.factorial := Nat.self_le_factorial n
  have h : n.succ ≤ n.factorial * n := by
    calc n.succ ≤ n * n := by rw [Nat.succ_eq_add_one]; nlinarith
      _ ≤ n.factorial * n := Nat.mul_le_mul_right n hf
  rw [div_le_one (by positivity)]
  exact_mod_cast h

/-- **The error of `ζ̂`** (PDF p. 30, "`|ζ̂ − e^{−α_Lap}| ≤ 2^{−P}` … truncating
`∑_{i=0}^{P} (−α_Lap)^i/i!` in precision `2P`"): for `0 ≤ α_Lap ≤ 1/4` and `4(P+1) ≤ 2^P`. -/
theorem zetaNum_err (hα0 : 0 ≤ P.αL) (hα : P.αL ≤ 1 / 4) (hp : 4 * (P.prec + 1) ≤ 2 ^ P.prec) :
    |P.zq P.zetaNum - exp (-P.αL)| ≤ 1 / 2 ^ P.prec := by
  set p := P.prec
  set α := P.αL
  set x : ℝ := 2 ^ p with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hpx : 4 * ((p : ℝ) + 1) ≤ x := by rw [hxdef]; exact_mod_cast hp
  have hp1 : 1 ≤ p := by
    by_contra h
    have : p = 0 := by omega
    rw [this] at hp; norm_num at hp
  set T := ∑ i ∈ Finset.range (p + 1), (-α) ^ i / (i.factorial : ℝ)
  set S : ℤ := P.zetaSeries
  have hK2 : (2 : ℝ) ^ (2 * p) = x ^ 2 := by rw [hxdef, ← pow_mul, mul_comm]
  -- the truncation in precision `2P`
  have hSsum : (S : ℝ) = ∑ i ∈ Finset.range (p + 1),
      (⌊(2 : ℝ) ^ (2 * p) * ((-α) ^ i / (i.factorial : ℝ))⌋ : ℝ) := by
    simp only [S, zetaSeries, Int.cast_sum]; rfl
  have hKT : x ^ 2 * T = ∑ i ∈ Finset.range (p + 1),
      (2 : ℝ) ^ (2 * p) * ((-α) ^ i / (i.factorial : ℝ)) := by
    rw [← hK2, Finset.mul_sum]
  have hS1 : (S : ℝ) ≤ x ^ 2 * T := by
    rw [hSsum, hKT]
    exact Finset.sum_le_sum fun i _ => Int.floor_le _
  have hS2 : x ^ 2 * T - (p + 1) ≤ (S : ℝ) := by
    rw [hSsum, hKT]
    have : ∑ i ∈ Finset.range (p + 1), ((2 : ℝ) ^ (2 * p) * ((-α) ^ i / (i.factorial : ℝ)) - 1) ≤
        ∑ i ∈ Finset.range (p + 1),
          (⌊(2 : ℝ) ^ (2 * p) * ((-α) ^ i / (i.factorial : ℝ))⌋ : ℝ) :=
      Finset.sum_le_sum fun i _ => by
        have := Int.lt_floor_add_one ((2 : ℝ) ^ (2 * p) * ((-α) ^ i / (i.factorial : ℝ)))
        linarith
    rw [Finset.sum_sub_distrib] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  -- the rounding to `2^{−P}`
  have hz1 := Int.floor_le ((S : ℝ) / x + 1 / 2)
  have hz2 := Int.lt_floor_add_one ((S : ℝ) / x + 1 / 2)
  have hzq : P.zq P.zetaNum = (P.zetaNum : ℝ) / x := rfl
  have hzn : (P.zetaNum : ℝ) = (⌊(S : ℝ) / x + 1 / 2⌋ : ℤ) := rfl
  -- the series
  have hT : |exp (-α) - T| ≤ α ^ (p + 1) := by
    have h := Real.exp_bound (x := -α) (by rw [abs_neg, abs_of_nonneg hα0]; linarith)
      (n := p + 1) (by omega)
    rw [abs_neg, abs_of_nonneg hα0] at h
    refine h.trans ?_
    have := exp_bound_factor_le (n := p + 1) (by omega)
    calc α ^ (p + 1) * (((p + 1).succ : ℕ) / ((p + 1).factorial * ((p + 1 : ℕ) : ℝ)))
        ≤ α ^ (p + 1) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hα0 _)
          simpa using this
      _ = α ^ (p + 1) := mul_one _
  have hα4 : α ^ (p + 1) ≤ 1 / (4 * x) := by
    calc α ^ (p + 1) ≤ (1 / 4) ^ (p + 1) := pow_le_pow_left₀ hα0 hα _
      _ = 1 / (4 * (2 ^ p) ^ 2) := by
          rw [← pow_mul, one_div_pow, pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1; ring_nf
      _ ≤ 1 / (4 * x) := by
          rw [← hxdef]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
  rw [hzq, hzn, abs_le]
  have hTb := abs_le.1 hT
  constructor
  · -- lower
    rw [le_sub_iff_add_le, le_div_iff₀ hx0]
    have : (-(1 / x) + exp (-α)) * x = -1 + exp (-α) * x := by field_simp
    rw [this]
    have h3 : (S : ℝ) / x ≥ x * T - (p + 1) / x := by
      have h := div_le_div_of_nonneg_right hS2 hx0.le
      have e : (x ^ 2 * T - (p + 1)) / x = x * T - (p + 1) / x := by field_simp
      rw [e] at h; exact h
    have h4 : ((p : ℝ) + 1) / x ≤ 1 / 4 := by rw [div_le_iff₀ hx0]; linarith
    have h5 : x * α ^ (p + 1) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hα4 hx0.le
      rw [show x * (1 / (4 * x)) = 1 / 4 by field_simp] at this; exact this
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hx0]
    have : (1 / x + exp (-α)) * x = 1 + exp (-α) * x := by field_simp
    rw [this]
    have h3 : (S : ℝ) / x ≤ x * T := by
      rw [div_le_iff₀ hx0]; nlinarith
    have h5 : x * α ^ (p + 1) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hα4 hx0.le
      rw [show x * (1 / (4 * x)) = 1 / 4 by field_simp] at this; exact this
    nlinarith

end Bounds

/-! ### The parameter facts (Lemma 2.8(2), Definition 4.1) -/

theorem four_mul_succ_le_two_pow {n : ℕ} (hn : 5 ≤ n) : 4 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 4 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    rw [pow_succ]; omega

/-- The parameter facts the radius draw uses: `W ≥ 2`, `W_cut ≤ W`, `Λ₀ ≥ 4`, `α_Lap ≤ 1/4`,
`24 e^{Λ₀} ≤ W`, `2^P ≥ W⁵` (PDF p. 30, "`2^{−P} ≤ W^{−5}` (as `8 ln 2 > 5.54 > 5`)") and
`4(P+1) ≤ 2^P`. -/
def RadiusParams (P : Params) : Prop :=
  2 ≤ (P.W : ℝ) ∧ P.Wcut ≤ P.W ∧ 4 ≤ (P.Λ0 : ℝ) ∧ P.αL ≤ 1 / 4 ∧
    24 * exp (P.Λ0 : ℝ) ≤ P.W ∧ (P.W : ℝ) ^ 5 ≤ 2 ^ P.prec ∧ 4 * (P.prec + 1) ≤ 2 ^ P.prec

/-- `RadiusParams` holds for every sufficiently large `N` (from Lemma 2.8(2) and
Definition 4.1). -/
theorem radius_params : EvParams RadiusParams := by
  refine (tail_params.and Params.evLargeN).mono fun P hP ⟨⟨hW0, hΛlo, h10, _, hl⟩, hL⟩ => ?_
  obtain ⟨hm, -, eN, hU4⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hW := Params.W_ge hP hL
  have hΛ0 := Lam0_le hP hL
  obtain ⟨hM1, hM2, -⟩ := Params.M_log hP hL
  set X := Lambda23 (P.N : ℝ)
  have hΛ4 : (4 : ℝ) ≤ P.Λ0 := by nlinarith
  have hexp : 24 * exp (P.Λ0 : ℝ) ≤ P.W := by
    have h1 : 24 * exp (P.Λ0 : ℝ) ≤ 24 * exp X := by gcongr
    have h2 : 24 * exp X ≤ exp (7.995 * X) := by
      have : exp (7.995 * X) = exp X * exp (6.995 * X) := by rw [← exp_add]; ring_nf
      rw [this]
      have : (24 : ℝ) ≤ exp (6.995 * X) := by
        have := add_one_le_exp (6.995 * X); nlinarith
      nlinarith [exp_pos X]
    linarith
  have hW2 : (2 : ℝ) ≤ P.W := by nlinarith [one_le_exp (show (0 : ℝ) ≤ P.Λ0 by positivity)]
  -- `2^P ≥ W⁵`
  have hlogM : 1 ≤ log (P.M : ℝ) := by nlinarith
  have hM2' : 2 ≤ P.M := by
    have : (2 : ℝ) ≤ P.M := by
      have h := exp_log (show (0 : ℝ) < P.M by
        rcases Nat.eq_zero_or_pos P.M with h | h
        · rw [h] at hlogM; norm_num at hlogM
        · exact_mod_cast h)
      rw [← h]
      have := add_one_le_exp (log (P.M : ℝ)); linarith
    exact_mod_cast this
  have hMN : P.M ≤ P.N := by
    have hlN : log (P.M : ℝ) ≤ log (P.N : ℝ) := by rw [eN]; nlinarith
    have hM0 : (0 : ℝ) < P.M := by exact_mod_cast (show 0 < P.M by omega)
    have : (P.M : ℝ) ≤ P.N := by
      rw [← exp_log hM0, ← exp_log hL.N_pos]; exact exp_le_exp.2 hlN
    exact_mod_cast this
  have hlnh := abs_le.1 (hP.lnh_nat_err_le_hundredth hM2' hMN)
  have hprec : 8 * (log (P.M : ℝ) - 1 / 100) ≤ P.prec := by
    have h1 : ((8 * P.lnh (P.M : ℚ) : ℚ) : ℝ) ≤ (P.prec : ℝ) := by
      have := Nat.le_ceil (8 * P.lnh (P.M : ℚ))
      exact_mod_cast this
    push_cast at h1
    linarith [hlnh.1]
  have hWM : (P.W : ℝ) ≤ P.M := by exact_mod_cast Nat.div_le_self P.M (6 * P.Kξ)
  have h2P : (P.W : ℝ) ^ 5 ≤ 2 ^ P.prec := by
    have hM0 : (0 : ℝ) < P.M := by linarith
    have hl2 := Real.log_two_gt_d9
    calc (P.W : ℝ) ^ 5 ≤ (P.M : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hWM 5
      _ = exp (((5 : ℕ) : ℝ) * log (P.M : ℝ)) := by rw [Real.exp_nat_mul, exp_log hM0]
      _ ≤ exp (P.prec * log 2) := by
          apply exp_le_exp.2
          have : 8 * (log (P.M : ℝ) - 1 / 100) * 0.6931471803 ≤ P.prec * log 2 :=
            mul_le_mul hprec hl2.le (by norm_num) (by positivity)
          push_cast
          nlinarith
      _ = 2 ^ P.prec := by rw [Real.exp_nat_mul, exp_log (by norm_num)]
  have hp5 : 5 ≤ P.prec := by
    by_contra h
    have h1 : (2 : ℝ) ^ P.prec ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 5 ≤ (P.W : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hW2 5
    linarith
  refine ⟨hW2, by have := (Params.Wcut_bounds hP hL).2; omega, hΛ4, ?_, hexp, h2P,
    four_mul_succ_le_two_pow hp5⟩
  rw [αL, div_le_iff₀ (by linarith)]; linarith

section Facts

variable {P : Params} (hR : RadiusParams P)
include hR

theorem RadiusParams.αL_facts : 0 ≤ P.αL ∧ P.αL * P.W = P.Λ0 ∧ 1 / (P.W : ℝ) ≤ P.αL := by
  obtain ⟨hW2, -, hΛ4, -⟩ := id hR
  have hw0 : (0 : ℝ) < P.W := by linarith
  refine ⟨by unfold αL; positivity, div_mul_cancel₀ _ hw0.ne', ?_⟩
  unfold αL; rw [div_le_div_iff_of_pos_right hw0]; linarith

/-- `2^{−P} ≤ W^{−5}`, `2^{−P} ≤ α_Lap/4`, `2^{−P} W ≤ 1/16`. -/
theorem RadiusParams.rho_facts : 1 / (2 : ℝ) ^ P.prec ≤ 1 / (P.W : ℝ) ^ 5 ∧
    1 / (2 : ℝ) ^ P.prec ≤ P.αL / 4 ∧ 1 / (2 : ℝ) ^ P.prec * P.W ≤ 1 / 16 := by
  obtain ⟨hW2, -, -, -, -, h2P, -⟩ := id hR
  obtain ⟨-, -, hα1⟩ := hR.αL_facts
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  have hρ : 1 / (2 : ℝ) ^ P.prec ≤ 1 / w ^ 5 := one_div_le_one_div_of_le (by positivity) h2P
  have hw4 : 16 ≤ w ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hW2 4]
  refine ⟨hρ, ?_, ?_⟩
  · refine hρ.trans ?_
    have : 1 / w ^ 5 ≤ 1 / (4 * w) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hα1 (show (0 : ℝ) ≤ 4 * w by positivity)
    rw [show 4 * w * (1 / w) = 4 by field_simp] at this
    linarith
  · have : 1 / (2 : ℝ) ^ P.prec * w ≤ 1 / w ^ 5 * w := mul_le_mul_of_nonneg_right hρ hw0.le
    rw [show 1 / w ^ 5 * w = 1 / w ^ 4 by field_simp] at this
    exact this.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)

/-- `ζ̂ ∈ (0, 1)`, `|ζ̂ − e^{−α_Lap}| ≤ 2^{−P}`, `1 − ζ̂ ≥ α_Lap/4`. -/
theorem RadiusParams.zeta_facts : 0 < P.zq P.zetaNum ∧ P.zq P.zetaNum < 1 ∧
    |P.zq P.zetaNum - exp (-P.αL)| ≤ 1 / 2 ^ P.prec ∧ P.αL / 4 ≤ 1 - P.zq P.zetaNum := by
  obtain ⟨hW2, -, -, hα4, -, -, hp⟩ := id hR
  obtain ⟨hα0, -, -⟩ := hR.αL_facts
  obtain ⟨-, hρα, hρw⟩ := hR.rho_facts
  have herr := zetaNum_err hα0 hα4 hp
  obtain ⟨he1, he2⟩ := abs_le.1 herr
  have hexpα : exp (-P.αL) ≤ 1 - P.αL / 2 := by
    have h1 := add_one_le_exp P.αL
    have h2 : exp (-P.αL) * exp P.αL = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-P.αL)]
  have hexpα' : 1 - P.αL ≤ exp (-P.αL) := by have := add_one_le_exp (-P.αL); linarith
  have hρ0 : (0 : ℝ) < 1 / 2 ^ P.prec := by positivity
  have hρ32 : 1 / (2 : ℝ) ^ P.prec ≤ 1 / 32 := by nlinarith
  exact ⟨by linarith, by linarith, herr, by linarith⟩

/-- `ζ̂^W ≥ e^{−Λ₀}/2` (PDF p. 30: "`ζ̂^W = (1 + O(W^{−4})) e^{−Λ₀}`", the lower half, which is
what the bound on `q̂` uses). -/
theorem RadiusParams.zetaW_ge : exp (-(P.Λ0 : ℝ)) / 2 ≤ P.zq P.zetaNum ^ P.W := by
  obtain ⟨-, -, -, hα4, -⟩ := id hR
  obtain ⟨hα0, hαw, -⟩ := hR.αL_facts
  obtain ⟨-, -, hρw⟩ := hR.rho_facts
  obtain ⟨-, -, herr, -⟩ := hR.zeta_facts
  set ρ : ℝ := 1 / 2 ^ P.prec
  have hρ0 : 0 < ρ := by positivity
  have he1 := (abs_le.1 herr).1
  have hexpα' : 1 - P.αL ≤ exp (-P.αL) := by have := add_one_le_exp (-P.αL); linarith
  have h1 : exp (-P.αL) * (1 - 2 * ρ) ≤ P.zq P.zetaNum := by
    have : 1 / 2 ≤ exp (-P.αL) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hρ0.le]
  have hW1 : (1 : ℝ) ≤ P.W := by
    have := hR.1; linarith
  have h2ρ : 2 * ρ ≤ 1 := by nlinarith
  have h2 : (exp (-P.αL) * (1 - 2 * ρ)) ^ P.W ≤ P.zq P.zetaNum ^ P.W :=
    pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (by linarith)) h1 _
  have h3 : exp (-P.αL) ^ P.W = exp (-(P.Λ0 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← hαw]; ring_nf
  have h4 : 1 + (P.W : ℝ) * (-2 * ρ) ≤ (1 + -2 * ρ) ^ P.W := one_add_mul_le_pow (by linarith) _
  rw [mul_pow, h3] at h2
  have h5 : (1 : ℝ) / 2 ≤ (1 - 2 * ρ) ^ P.W := by
    rw [show (1 : ℝ) + -2 * ρ = 1 - 2 * ρ by ring] at h4
    nlinarith
  nlinarith [exp_pos (-(P.Λ0 : ℝ))]

omit hR in
theorem qHat_aux {E w : ℝ} (hE : 0 < E) (h24 : E * 24 ≤ 1) (hw : 0 < w) :
    E * E / w ^ 2 ≤ E / 2 * (1 / (4 * w)) / (3 * w) := by
  rw [show E / 2 * (1 / (4 * w)) / (3 * w) = E / (24 * w ^ 2) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h24 (show 0 ≤ E * w ^ 2 by positivity)
  nlinarith

/-- **`q̂(R) ≥ W^{−2} e^{−2Λ₀}`** for `R ∈ {W_cut, …, W}` (PDF p. 30). -/
theorem RadiusParams.qHat_ge {R : ℕ} (hR2 : R ≤ P.W) :
    exp (-(2 * (P.Λ0 : ℝ))) / (P.W : ℝ) ^ 2 ≤ P.qHat P.zetaNum R := by
  obtain ⟨hW2, hWc, hΛ4, -⟩ := id hR
  obtain ⟨-, -, hα1⟩ := hR.αL_facts
  obtain ⟨hζ0, hζ1, -, h1ζ⟩ := hR.zeta_facts
  have hζW := hR.zetaW_ge
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  refine le_trans ?_ (Params.qHat_ge P.zetaNum hζ0 hζ1 hWc hR2)
  have he24 : (24 : ℝ) ≤ exp (P.Λ0 : ℝ) := by
    have h1 : exp 4 ≤ exp (P.Λ0 : ℝ) := exp_le_exp.2 hΛ4
    have h2 : exp (1 : ℝ) ^ 4 = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_gt_d9
    have : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  have hE : exp (-(2 * (P.Λ0 : ℝ))) = exp (-(P.Λ0 : ℝ)) * exp (-(P.Λ0 : ℝ)) := by
    rw [← exp_add]; ring_nf
  have hEinv : exp (-(P.Λ0 : ℝ)) * exp (P.Λ0 : ℝ) = 1 := by rw [← exp_add]; simp
  have hnum : exp (-(P.Λ0 : ℝ)) / 2 * (1 / (4 * w)) ≤
      P.zq P.zetaNum ^ P.W * (1 - P.zq P.zetaNum) := by
    apply mul_le_mul hζW _ (by positivity) (pow_nonneg hζ0.le _)
    calc 1 / (4 * w) = (1 / w) / 4 := by field_simp
      _ ≤ P.αL / 4 := by linarith
      _ ≤ 1 - P.zq P.zetaNum := h1ζ
  have hden : (2 : ℝ) * w + 1 ≤ 3 * w := by linarith
  calc exp (-(2 * (P.Λ0 : ℝ))) / w ^ 2
      ≤ exp (-(P.Λ0 : ℝ)) / 2 * (1 / (4 * w)) / (3 * w) := by
        rw [hE]
        refine qHat_aux (exp_pos _) ?_ hw0
        calc exp (-(P.Λ0 : ℝ)) * 24 ≤ exp (-(P.Λ0 : ℝ)) * exp (P.Λ0 : ℝ) :=
              mul_le_mul_of_nonneg_left he24 (exp_pos _).le
          _ = 1 := hEinv
    _ ≤ P.zq P.zetaNum ^ P.W * (1 - P.zq P.zetaNum) / (2 * w + 1) :=
        div_le_div₀ (mul_nonneg (pow_nonneg hζ0.le _) (by linarith)) hnum (by positivity) hden

omit hR in
/-- A quotient of approximations: if `|A − a|, |B − b| ≤ δ`, `0 ≤ a ≤ b` and `2δ ≤ b`, then
`B > 0` and `|A/B − a/b| ≤ 4δ/b`. -/
theorem ratio_aux {A B a b δ : ℝ} (hA : |A - a| ≤ δ) (hB : |B - b| ≤ δ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hδ : 2 * δ ≤ b) (hb : 0 < b) : 0 < B ∧ |A / B - a / b| ≤ 4 * δ / b := by
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  obtain ⟨hB1, hB2⟩ := abs_le.1 hB
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hA
  have hBpos : 0 < B := by linarith
  refine ⟨hBpos, ?_⟩
  rw [div_sub_div _ _ hBpos.ne' hb.ne', abs_div, abs_of_pos (mul_pos hBpos hb),
    div_le_div_iff₀ (mul_pos hBpos hb) hb]
  have q1 := mul_le_mul_of_nonneg_right hA2 hb.le
  have q2 := mul_le_mul_of_nonneg_right hA1 hb.le
  have q3 := mul_le_mul_of_nonneg_right hB2 ha
  have q4 := mul_le_mul_of_nonneg_right hB1 ha
  have q5 := mul_le_mul_of_nonneg_left hab hδ0
  have h1 : |A * b - B * a| ≤ 2 * δ * b := by
    rw [abs_le]; constructor <;> nlinarith
  calc |A * b - B * a| * b ≤ 2 * δ * b * b := mul_le_mul_of_nonneg_right h1 hb.le
    _ ≤ 4 * δ * (B * b) := by
        nlinarith [mul_nonneg (mul_nonneg hδ0 hb.le) (show 0 ≤ 2 * B - b by linarith)]

omit hR in
/-- Rounding `A/B` to the nearest multiple of `1/K` as `⌊(2KA + B)/(2B)⌋` (`B > 0`) errs by at
most `1/(2K)`. -/
theorem round_aux {K A B : ℤ} (hB : 0 < B) (hK : 0 < K) :
    |(((2 * K * A + B) / (2 * B) : ℤ) : ℝ) / K - (A : ℝ) / B| ≤ 1 / (2 * K) := by
  have h2B : 0 < 2 * B := by omega
  have h1 := Int.mul_ediv_add_emod (2 * K * A + B) (2 * B)
  have h2 := Int.emod_nonneg (2 * K * A + B) h2B.ne'
  have h3 := Int.emod_lt_of_pos (2 * K * A + B) h2B
  set q := (2 * K * A + B) / (2 * B)
  set r := (2 * K * A + B) % (2 * B)
  have hlo : ((2 * B * q : ℤ) : ℝ) ≤ ((2 * K * A + B : ℤ) : ℝ) := by
    exact_mod_cast (by linarith : 2 * B * q ≤ 2 * K * A + B)
  have hhi : ((2 * K * A + B : ℤ) : ℝ) < ((2 * B * q + 2 * B : ℤ) : ℝ) := by
    exact_mod_cast (by linarith : 2 * K * A + B < 2 * B * q + 2 * B)
  push_cast at hlo hhi
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have e : (q : ℝ) - K * A / B = (2 * B * q - 2 * K * A - B) / (2 * B) + 1 / 2 := by
    field_simp; ring
  have hx1 : (2 * B * q - 2 * K * A - B : ℝ) / (2 * B) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hx2 : -1 ≤ (2 * B * q - 2 * K * A - B : ℝ) / (2 * B) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have key : |(q : ℝ) - K * A / B| ≤ 1 / 2 := by
    rw [e, abs_le]; constructor <;> linarith
  have e2 : (q : ℝ) / K - A / B = ((q : ℝ) - K * A / B) / K := by field_simp
  rw [e2, abs_div, abs_of_pos hKR]
  calc |(q : ℝ) - K * A / B| / K ≤ (1 / 2) / K := div_le_div_of_nonneg_right key hKR.le
    _ = 1 / (2 * K) := by ring

/-- `0 < z < 2^P` for the numerator `z` of `ζ̂` (from `0 < ζ̂ < 1`). -/
theorem RadiusParams.zetaNum_pos_lt : 0 < P.zetaNum ∧ P.zetaNum < 2 ^ P.prec := by
  obtain ⟨h0, h1, -⟩ := hR.zeta_facts
  unfold zq at h0 h1
  have hp : (0 : ℝ) < 2 ^ P.prec := by positivity
  rw [div_pos_iff_of_pos_right hp] at h0
  rw [div_lt_one hp] at h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- `(1 − ζ̂) Ẑ₁ ≥ 6/W`: `Ẑ₁ ≥ (2W+1) ζ̂^W ≥ (2W+1) e^{−Λ₀}/2 ≥ 24` and
`1 − ζ̂ ≥ α_Lap/4 ≥ 1/(4W)`. -/
theorem RadiusParams.one_sub_mul_Z1hat_ge :
    6 / (P.W : ℝ) ≤ (1 - P.zq P.zetaNum) * P.Z1hat P.zetaNum := by
  obtain ⟨hW2, hWc, -, -, hexp, -⟩ := id hR
  obtain ⟨-, -, hα1⟩ := hR.αL_facts
  obtain ⟨hζ0, hζ1, -, h1ζ⟩ := hR.zeta_facts
  have hζW := hR.zetaW_ge
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  have hZ : (2 * w + 1) * P.zq P.zetaNum ^ P.W ≤ P.Z1hat P.zetaNum := by
    have h := (Shat_nonneg_le_Z1hat P.zetaNum hζ0.le hζ1.le hWc).2
    rwa [Shat_succ P _ le_rfl, Shat_W_succ, piHat, ite_eq_right (lt_irrefl _), add_zero] at h
  have he : 24 ≤ w * exp (-(P.Λ0 : ℝ)) := by
    have hEinv : exp (P.Λ0 : ℝ) * exp (-(P.Λ0 : ℝ)) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right hexp (exp_pos (-(P.Λ0 : ℝ))).le]
  have h2 := mul_le_mul_of_nonneg_left hζW (show (0 : ℝ) ≤ 2 * w by linarith)
  have hZ24 : 24 ≤ P.Z1hat P.zetaNum := by nlinarith [pow_nonneg hζ0.le P.W]
  have h1 : 1 / (4 * w) ≤ 1 - P.zq P.zetaNum := by
    calc 1 / (4 * w) = (1 / w) / 4 := by ring
      _ ≤ P.αL / 4 := by linarith
      _ ≤ _ := h1ζ
  calc 6 / w = 24 * (1 / (4 * w)) := by ring
    _ ≤ P.Z1hat P.zetaNum * (1 - P.zq P.zetaNum) :=
        mul_le_mul hZ24 h1 (by positivity) (by linarith)
    _ = _ := mul_comm _ _

/-- `Ẑ₁ > 0`. -/
theorem RadiusParams.Z1hat_pos : 0 < P.Z1hat P.zetaNum := by
  obtain ⟨hW2, -⟩ := id hR
  obtain ⟨-, hζ1, -, -⟩ := hR.zeta_facts
  have h := hR.one_sub_mul_Z1hat_ge
  have h6 : (0 : ℝ) < 6 / (P.W : ℝ) := div_pos (by norm_num) (by linarith)
  by_contra hc
  have hc := not_lt.1 hc
  nlinarith

/-- **The fixed-point numerator** `A = fxNum z a` is within `4W²` of `2^{6P}(1 − ζ̂) Ŝ(a)`, for
`a ≤ W`: each of the three powers is a lower approximation within `W + 1` (`fxPow_err`). -/
theorem RadiusParams.fxNum_err {a : ℕ} (ha : a ≤ P.W) :
    |(P.fxNum P.zetaNum a : ℝ) - 2 ^ (6 * P.prec) * ((1 - P.zq P.zetaNum) * P.Shat P.zetaNum a)| ≤
      4 * (P.W : ℝ) ^ 2 := by
  obtain ⟨hW2, -, hΛ4, -, hexp, -⟩ := id hR
  obtain ⟨hz0, hz1⟩ := hR.zetaNum_pos_lt
  have ht : 0 < (2 : ℕ) ^ (6 * P.prec) := by positivity
  have hs0 : 0 ≤ P.zetaNum * 2 ^ (5 * P.prec) := by positivity
  have hst : P.zetaNum * 2 ^ (5 * P.prec) ≤ ((2 ^ (6 * P.prec) : ℕ) : ℤ) := by
    push_cast
    calc P.zetaNum * 2 ^ (5 * P.prec) ≤ 2 ^ P.prec * 2 ^ (5 * P.prec) :=
          mul_le_mul_of_nonneg_right hz1.le (by positivity)
      _ = 2 ^ (6 * P.prec) := by rw [← pow_add]; ring_nf
  have hζ : ((P.zetaNum * 2 ^ (5 * P.prec) : ℤ) : ℝ) / ((2 ^ (6 * P.prec) : ℕ) : ℝ) =
      P.zq P.zetaNum := by
    unfold zq; push_cast
    rw [show 6 * P.prec = P.prec + 5 * P.prec by ring, pow_add]
    field_simp
  have key : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (6 * P.prec) * P.zq P.zetaNum ^ n -
        (fxPow (2 ^ (6 * P.prec)) (P.zetaNum * 2 ^ (5 * P.prec)) n : ℝ) ∧
      (2 : ℝ) ^ (6 * P.prec) * P.zq P.zetaNum ^ n -
        (fxPow (2 ^ (6 * P.prec)) (P.zetaNum * 2 ^ (5 * P.prec)) n : ℝ) ≤ n := by
    intro n
    obtain ⟨-, h1, h2⟩ := fxPow_err ht hs0 hst n
    rw [hζ] at h1 h2
    push_cast at h1 h2
    exact ⟨by linarith, h2⟩
  set w : ℝ := (P.W : ℝ)
  have hw24 : (24 : ℝ) ≤ w := by
    have := one_le_exp (show (0 : ℝ) ≤ P.Λ0 by linarith); linarith
  simp only [fxNum, scaledShatFx, fxPowW, fxScale, fxZeta]
  -- the paper's closed form for `Ŝ(a)`, times `1 − ζ̂ ≠ 0`
  have hne : (1 : ℝ) - P.zq P.zetaNum ≠ 0 := sub_ne_zero.2 (ne_of_gt hR.zeta_facts.2.1)
  have hS : (1 - P.zq P.zetaNum) * P.Shat P.zetaNum a =
      (2 * (a : ℝ) + 1) * (P.zq P.zetaNum ^ a - P.zq P.zetaNum ^ (a + 1)) +
        2 * (P.zq P.zetaNum ^ (a + 1) - P.zq P.zetaNum ^ (P.W + 1)) := by
    rw [P.Shat_closed_form P.zetaNum (ne_of_lt hR.zeta_facts.2.1) ha]
    field_simp
    ring
  rw [hS]
  obtain ⟨da0, da1⟩ := key a
  obtain ⟨db0, db1⟩ := key (a + 1)
  obtain ⟨dc0, dc1⟩ := key (P.W + 1)
  push_cast at da0 da1 db0 db1 dc0 dc1 ⊢
  have haR : (a : ℝ) ≤ w := Nat.cast_le.2 ha
  have hc : (0 : ℝ) ≤ 2 * a + 1 := by positivity
  have p1 := mul_le_mul_of_nonneg_left da1 hc
  have p2 := mul_le_mul_of_nonneg_left db1 hc
  have p3 := mul_nonneg hc da0
  have p4 := mul_nonneg hc db0
  have p5 : (a : ℝ) * a ≤ w * w := mul_self_le_mul_self (by positivity) haR
  rw [abs_le]; constructor <;> nlinarith

/-- **`Ŝ(a)/Ẑ₁` "evaluated to error `2^{−5P}`"** (PDF p. 30): the fixed-point quotient
`A/B = fxNum z a / fxDen z` is within `2^{−5P}` of `Ŝ(a)/Ẑ₁` for `W_cut ≤ a ≤ W`, and `B > 0`. -/
theorem RadiusParams.ratio_err {a : ℕ} (ha1 : P.Wcut ≤ a) (ha2 : a ≤ P.W) :
    0 < P.fxDen P.zetaNum ∧
      |(P.fxNum P.zetaNum a : ℝ) / P.fxDen P.zetaNum - P.Shat P.zetaNum a / P.Z1hat P.zetaNum| ≤
        1 / 2 ^ (5 * P.prec) := by
  obtain ⟨hW2, hWc, hΛ4, -, hexp, h2P, -⟩ := id hR
  obtain ⟨hζ0, hζ1, -, -⟩ := hR.zeta_facts
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  have hw24 : (24 : ℝ) ≤ w := by
    have := one_le_exp (show (0 : ℝ) ≤ P.Λ0 by linarith); linarith
  have hK5 : (1 : ℝ) ≤ 2 ^ (5 * P.prec) := one_le_pow₀ (by norm_num)
  set K5 : ℝ := (2 : ℝ) ^ (5 * P.prec)
  set T : ℝ := (2 : ℝ) ^ (6 * P.prec)
  have hT : w ^ 5 * K5 ≤ T := by
    have e : T = 2 ^ P.prec * K5 := by
      show (2 : ℝ) ^ (6 * P.prec) = 2 ^ P.prec * 2 ^ (5 * P.prec); rw [← pow_add]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right h2P (by positivity)
  have hT0 : 0 < T := by positivity
  set u : ℝ := 1 - P.zq P.zetaNum
  have hu : 0 < u := by linarith
  have hZ : P.Z1hat P.zetaNum = P.Shat P.zetaNum P.Wcut := rfl
  have h6 : 6 ≤ w * (u * P.Z1hat P.zetaNum) := by
    have := hR.one_sub_mul_Z1hat_ge
    rwa [div_le_iff₀' hw0] at this
  have hS := Shat_nonneg_le_Z1hat P.zetaNum hζ0.le hζ1.le ha1
  set b : ℝ := T * (u * P.Z1hat P.zetaNum)
  have hbig : 16 * w ^ 2 * K5 ≤ b := by
    have hbw : b * w = T * (w * (u * P.Z1hat P.zetaNum)) := by ring
    have q1 : T * 6 ≤ T * (w * (u * P.Z1hat P.zetaNum)) := mul_le_mul_of_nonneg_left h6 hT0.le
    have hw2 : (16 : ℝ) ≤ 6 * w ^ 2 := by nlinarith
    have q2 := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ w ^ 3 * K5 by positivity)
    have : 16 * w ^ 2 * K5 * w ≤ b * w := by nlinarith
    exact le_of_mul_le_mul_right this hw0
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hbig
  have hA := hR.fxNum_err ha2
  have hB := hR.fxNum_err hWc
  rw [← hZ] at hB
  obtain ⟨hBpos, hrat⟩ := ratio_aux hA hB (mul_nonneg hT0.le (mul_nonneg hu.le hS.1))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS.2 hu.le) hT0.le)
    (by nlinarith) hb0
  refine ⟨Int.cast_pos.1 hBpos, ?_⟩
  rw [mul_div_mul_left _ _ hT0.ne', mul_div_mul_left _ _ hu.ne'] at hrat
  refine hrat.trans ?_
  rw [div_le_div_iff₀ hb0 (by positivity)]
  nlinarith

/-- **The error of `S̃`** (PDF p. 30: `Ŝ(a)/Ẑ₁` evaluated to error `2^{−5P}`, then rounded to the
nearest multiple of `2^{−4P}`): `|S̃(a) − Ŝ(a)/Ẑ₁| ≤ 2^{−4P−1} + 2^{−5P}` for
`a ∈ {W_cut, …, W+1}`. -/
theorem RadiusParams.sTil_err {a : ℕ} (ha1 : P.Wcut ≤ a) (ha2 : a ≤ P.W + 1) :
    |(P.sTil P.zetaNum a : ℝ) / 2 ^ (4 * P.prec) - P.Shat P.zetaNum a / P.Z1hat P.zetaNum| ≤
      1 / (2 * 2 ^ (4 * P.prec)) + 1 / 2 ^ (5 * P.prec) := by
  obtain ⟨hW2, hWc, -⟩ := id hR
  have hK : (0 : ℝ) < 2 ^ (4 * P.prec) := by positivity
  have hrhs : 0 ≤ 1 / (2 * (2 : ℝ) ^ (4 * P.prec)) + 1 / 2 ^ (5 * P.prec) := by positivity
  have hZ := hR.Z1hat_pos
  rcases eq_or_lt_of_le ha1 with rfl | hlt
  · rw [sTil_Wcut]
    push_cast
    rw [div_self hK.ne', show P.Shat P.zetaNum P.Wcut = P.Z1hat P.zetaNum from rfl,
      div_self hZ.ne', sub_self, abs_zero]
    exact hrhs
  rcases eq_or_lt_of_le ha2 with rfl | hlt2
  · rw [sTil_W_succ P _ hWc, Shat_W_succ]
    simpa using hrhs
  have ha2' : a ≤ P.W := by omega
  obtain ⟨hB, hrat⟩ := hR.ratio_err ha1 ha2'
  have hK0 : (0 : ℤ) < 2 ^ (4 * P.prec) := by positivity
  have hr := round_aux (A := P.fxNum P.zetaNum a) hB hK0
  have hKc : ((2 ^ (4 * P.prec) : ℤ) : ℝ) = (2 : ℝ) ^ (4 * P.prec) := by push_cast; ring
  rw [hKc] at hr
  unfold sTil
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨s1, s2⟩ := abs_le.1 hrat
  rw [abs_le]; constructor <;> linarith

/-- `|q̃(R) − q̂(R)| ≤ 2^{−4P} + 2 · 2^{−5P}` for `R ∈ {W_cut, …, W}`. -/
theorem RadiusParams.qTil_sub_qHat {R : ℕ} (hR1 : P.Wcut ≤ R) (hR2 : R ≤ P.W) :
    |P.qTil P.zetaNum R - P.qHat P.zetaNum R| ≤ 1 / 2 ^ (4 * P.prec) + 2 / 2 ^ (5 * P.prec) := by
  have h1 := abs_le.1 (hR.sTil_err hR1 (by omega : R ≤ P.W + 1))
  have h2 := abs_le.1 (hR.sTil_err (by omega : P.Wcut ≤ R + 1) (by omega))
  have e1 : P.qTil P.zetaNum R = (P.sTil P.zetaNum R : ℝ) / 2 ^ (4 * P.prec) -
      (P.sTil P.zetaNum (R + 1) : ℝ) / 2 ^ (4 * P.prec) := by
    unfold qTil; push_cast; ring
  have e2 : P.qHat P.zetaNum R = P.Shat P.zetaNum R / P.Z1hat P.zetaNum -
      P.Shat P.zetaNum (R + 1) / P.Z1hat P.zetaNum := by
    rw [qHat, Shat_succ P _ hR2]; ring
  have hh : 2 * (1 / (2 * (2 : ℝ) ^ (4 * P.prec)) + 1 / 2 ^ (5 * P.prec)) =
      1 / 2 ^ (4 * P.prec) + 2 / 2 ^ (5 * P.prec) := by ring
  rw [e1, e2, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`q̃(R) = (1 + O(W^{−2})) q̂(R)` pointwise** (PDF p. 30), with constant `1`:
`|q̃(R) − q̂(R)| ≤ W^{−2} q̂(R)` for `R ∈ {W_cut, …, W}`. -/
theorem RadiusParams.qTil_near {R : ℕ} (hR1 : P.Wcut ≤ R) (hR2 : R ≤ P.W) :
    |P.qTil P.zetaNum R - P.qHat P.zetaNum R| ≤ P.qHat P.zetaNum R / (P.W : ℝ) ^ 2 := by
  obtain ⟨hW2, hWc, -, -, hexp, h2P, -⟩ := id hR
  obtain ⟨hρ, -, -⟩ := hR.rho_facts
  have hq := hR.qHat_ge hR2
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  refine (hR.qTil_sub_qHat hR1 hR2).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hq (by positivity))
  set ρ : ℝ := 1 / 2 ^ P.prec with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 2 ^ P.prec := by
      have h32 : (2 : ℝ) ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ (by norm_num) hW2 5
      linarith
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4 : (1 : ℝ) / 2 ^ (4 * P.prec) = ρ ^ 4 := by
    rw [hρdef, div_pow, one_pow, ← pow_mul, mul_comm]
  have h5 : (2 : ℝ) / 2 ^ (5 * P.prec) = 2 * ρ ^ 5 := by
    rw [hρdef, div_pow, one_pow, ← pow_mul, mul_comm 5]; ring
  have hρ4 : ρ ^ 4 ≤ (1 / w ^ 5) ^ 4 := pow_le_pow_left₀ hρ0.le hρ 4
  have hEw : 2 * exp (2 * (P.Λ0 : ℝ)) ≤ w ^ 16 := by
    have h1 : exp (P.Λ0 : ℝ) ≤ w := by linarith [exp_pos (P.Λ0 : ℝ)]
    have h2 : exp (2 * (P.Λ0 : ℝ)) = exp (P.Λ0 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : exp (P.Λ0 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (exp_pos _).le h1 2
    have h4 : 2 * w ^ 2 ≤ w ^ 16 := by
      have : (2 : ℝ) ≤ w ^ 14 := le_trans hW2 (le_self_pow₀ (by linarith) (by norm_num))
      calc 2 * w ^ 2 ≤ w ^ 14 * w ^ 2 := by gcongr
        _ = w ^ 16 := by ring
    rw [h2]; linarith
  have hE : exp (-(2 * (P.Λ0 : ℝ))) = 1 / exp (2 * (P.Λ0 : ℝ)) := by rw [exp_neg, one_div]
  have hEp := exp_pos (2 * (P.Λ0 : ℝ))
  calc 1 / (2 : ℝ) ^ (4 * P.prec) + 2 / 2 ^ (5 * P.prec) = ρ ^ 4 * (1 + 2 * ρ) := by
        rw [h4, h5]; ring
    _ ≤ (1 / w ^ 5) ^ 4 * 2 := by
        apply mul_le_mul hρ4 (by linarith) (by positivity) (by positivity)
    _ ≤ exp (-(2 * (P.Λ0 : ℝ))) / w ^ 2 / w ^ 2 := by
        rw [hE, div_pow, one_pow, ← pow_mul, div_div, div_div,
          div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc 2 * (exp (2 * (P.Λ0 : ℝ)) * (w ^ 2 * w ^ 2)) ≤ w ^ 16 * (w ^ 2 * w ^ 2) := by
              rw [← mul_assoc]; gcongr
          _ = w ^ (5 * 4) := by ring

/-- `S̃` decreases strictly on `{W_cut, …, W + 1}`. -/
theorem RadiusParams.radiusGood : P.RadiusGood P.zetaNum := by
  refine ⟨hR.2.1, fun a ha1 ha2 => ?_⟩
  have hW2 := hR.1
  have hq0 : 0 < P.qHat P.zetaNum a := lt_of_lt_of_le (by positivity) (hR.qHat_ge ha2)
  have hpos : 0 < P.qTil P.zetaNum a := by
    have := abs_le.1 (hR.qTil_near ha1 ha2)
    have : P.qHat P.zetaNum a / (P.W : ℝ) ^ 2 < P.qHat P.zetaNum a := by
      have hw : (1 : ℝ) < (P.W : ℝ) ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hw hq0]
    linarith
  unfold qTil at hpos
  have : (0 : ℝ) < ((P.sTil P.zetaNum a - P.sTil P.zetaNum (a + 1) : ℤ) : ℝ) :=
    (div_pos_iff_of_pos_right (by positivity)).1 hpos
  have := Int.cast_pos.1 this
  omega

end Facts

end Params

end IntegerFactorization
