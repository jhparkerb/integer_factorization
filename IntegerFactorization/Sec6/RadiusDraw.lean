import IntegerFactorization.Sec6.GboxDraw
import IntegerFactorization.Sec4.FiberNumeric
import IntegerFactorization.Sec4.Laplace
import IntegerFactorization.StatedStepCosts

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
* `sTil`: `2^{4P} S̃`. `Ŝ(a)/Ẑ₁` is evaluated exactly (error `0 ≤ 2^{−5P}`) and rounded to the
  nearest multiple of `2^{−4P}` (ties up).
* `bitsDraw n`: `n` fair bits read as an integer `u ∈ [0, 2ⁿ)`; `U = u / 2^{4P}`. An overwrite
  loop (`Comp.iterate`): the integer read so far is the state, each bit overwriting it by `2r + b`.
* `bsearch`: the binary search for `R` with `S̃(R+1) ≤ U < S̃(R)` on `[W_cut, W + 1)`. Its cost is
  stated, not derived ("time `(ln N)^{O(1)}`, space `O(P)`"): it is charged
  `C · (lg N)^C` time and `C · P` space (`radiusDraw`).
* Reading the `4P` bits costs one unit per coin (Def. 2.1, PDF p. 7); no loop counter is
  charged (the paper charges none). `(ln N)^{O(1)}` is read with the one
  constant `C` of `Primitives` in both places of the `O`.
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
* `sum_piHat_Icc` (telescoping `∑_{R=m}^{W} π̂(R) = ζ̂^m`) and `Shat_closed` (the closed form of
  `Ŝ(a)`).
* `radius_facts` (for every sufficiently large `N`): `ζ̂ ∈ (0, 1)`, `|ζ̂ − e^{−α_Lap}| ≤ 2^{−P} ≤
  W^{−5}`, `q̂(R) ≥ W^{−2} e^{−2Λ₀}`, `|q̃(R) − q̂(R)| ≤ W^{−2} q̂(R)` for `R ∈ {W_cut, …, W}` (the
  paper's `q̃ = (1 + O(W^{−2})) q̂`, with constant `1`), and `RadiusGood` (so `radiusDraw_law`
  applies). These follow from `RadiusParams` (`radius_params`: Lemma 2.8(2), Definition 4.1).
* `radiusSampler_law_q` (for every sufficiently large `N`): `Pr[(R₀, …, R_d) = R] = ∏ᵢ q̃(Rᵢ)` on
  `{W_cut, …, W}^{d+1}`, `0` elsewhere.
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

theorem returns_charge {α : Type} (t s : ℕ∞) (a : α) : (charge t s a).Returns := fun _ => rfl

theorem returns_pure {α : Type} (a : α) : (pure a).Returns := fun _ => rfl

theorem out_charge {α : Type} (t s : ℕ∞) (a : α) (ω : ℕ → Bool) :
    (charge t s a).out ω = some a := rfl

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

/-- The search stays in `[lo, max lo hi]`. -/
theorem bsearch_mem (s : ℕ → ℤ) (u : ℤ) (lo hi : ℕ) :
    lo ≤ bsearch s u lo hi ∧ bsearch s u lo hi ≤ max lo hi := by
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

/-- `2^{4P} S̃(a)` (PDF p. 30): `S̃(W_cut) := 1`, `S̃(W+1) := 0`, and for `W_cut < a ≤ W`, `Ŝ(a)/Ẑ₁`
rounded to the nearest multiple of `2^{−4P}`. -/
noncomputable def sTil (z : ℤ) (a : ℕ) : ℤ :=
  if a ≤ P.Wcut then 2 ^ (4 * P.prec)
  else if P.W < a then 0
  else ⌊P.Shat z a / P.Z1hat z * 2 ^ (4 * P.prec) + 1 / 2⌋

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

/-- **One radius** (PDF p. 30): "Draw `U ∈ 2^{−4P}ℤ ∩ [0,1)` from `4P` fair bits and locate
`R_i ∈ {W_cut, …, W}` with `S̃(R_i+1) ≤ U < S̃(R_i)` by binary search in `⌈log₂ W⌉` steps (time
`(ln N)^{O(1)}`, space `O(P)`)." The binary search is charged within its stated cost, the field
`radiusSearch` of `StatedStepCosts`: within `C · (lg N)^C` time and `C · P` space. `z` is the
numerator of `ζ̂`. -/
noncomputable def radiusDraw [sc : StatedStepCosts prim.C] (z : ℤ) : Comp ℕ :=
  Comp.bitsDraw (4 * P.prec) >>=ᶜ fun u =>
    Comp.charge (sc.radiusSearch P.N P.prec).time (sc.radiusSearch P.N P.prec).space
      (bsearch (P.sTil z) u P.Wcut (P.W + 1))

/-- One pass of `radiiDraw`: draw one radius `r` (`radiusDraw`) and overwrite entry `i` of the
vector of radii by `r`; nothing else is charged. -/
noncomputable def radiusPass [StatedStepCosts prim.C] (z : ℤ) {n : ℕ} (i : Fin n)
    (rs : Fin n → ℕ) : Comp (Fin n → ℕ) :=
  P.radiusDraw prim z >>=ᶜ fun r => Comp.pure (Function.update rs i r)

/-- `n` independent radii (PDF p. 30: "independent `R₀, …, R_d ∼ q̃`"). An overwrite loop
(`Comp.iterate`) over `i = 0, …, n − 1`: the state is the vector of radii, pass `i` overwriting
it with radius `i` drawn (`radiusPass`; entries not yet drawn are `0`). The loop counter is not
charged (the paper charges none). -/
noncomputable def radiiDraw [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) : Comp (Fin n → ℕ) :=
  Comp.iterate (P.radiusPass prim z) (List.finRange n) fun _ => 0

/-- **The radius sampler** (PDF p. 30): compute `ζ̂`, then draw `R₀, …, R_d`. -/
noncomputable def radiusSampler [StatedStepCosts prim.C] : Comp (Fin (P.d + 1) → ℕ) :=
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

theorem meas_radiusDraw [StatedStepCosts prim.C] (z : ℤ) : (P.radiusDraw prim z).Meas :=
  Comp.meas_bind (Comp.meas_bitsDraw _) fun _ => Comp.meas_charge _ _ _

theorem returns_radiusDraw [StatedStepCosts prim.C] (z : ℤ) : (P.radiusDraw prim z).Returns :=
  Comp.returns_bind (Comp.returns_bitsDraw _) fun _ => Comp.returns_charge _ _ _

theorem meas_radiusPass [StatedStepCosts prim.C] (z : ℤ) {n : ℕ} (i : Fin n) (rs : Fin n → ℕ) :
    (P.radiusPass prim z i rs).Meas :=
  Comp.meas_bind (P.meas_radiusDraw prim z) fun _ => Comp.meas_pure _

theorem returns_radiusPass [StatedStepCosts prim.C] (z : ℤ) {n : ℕ} (i : Fin n) (rs : Fin n → ℕ) :
    (P.radiusPass prim z i rs).Returns :=
  Comp.returns_bind (P.returns_radiusDraw prim z) fun _ => Comp.returns_pure _

theorem meas_radiiDraw [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) : (P.radiiDraw prim z n).Meas :=
  Comp.meas_iterate _ (P.meas_radiusPass prim z) _ _

theorem returns_radiiDraw [StatedStepCosts prim.C] (z : ℤ)
    (n : ℕ) : (P.radiiDraw prim z n).Returns :=
  Comp.returns_iterate _ (P.returns_radiusPass prim z) _ _

theorem meas_radiusSampler [StatedStepCosts prim.C] : (P.radiusSampler prim).Meas :=
  Comp.meas_bind (P.meas_zetaComp prim) fun z => P.meas_radiiDraw prim z _

/-- The radius sampler returns a value on every coin sequence. -/
theorem returns_radiusSampler [StatedStepCosts prim.C] : (P.radiusSampler prim).Returns :=
  Comp.returns_bind (P.returns_zetaComp prim) fun z => P.returns_radiiDraw prim z _

/-! ### The laws -/

/-- One radius lies in `[W_cut, max W_cut (W+1)]`. -/
theorem radiusDraw_mem [StatedStepCosts prim.C]
    (z : ℤ) : ∀ ω v, (P.radiusDraw prim z).out ω = some v →
    v ∈ Finset.Icc P.Wcut (max P.Wcut (P.W + 1)) := by
  intro ω v h
  simp only [radiusDraw, Comp.out_bind, Comp.out_charge] at h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Option.some.injEq] at h
  rw [← h, Finset.mem_Icc]
  exact bsearch_mem _ _ _ _

/-- One radius: the probability of `R` is `2^{−4P}` times the number of `u < 2^{4P}` the
search sends to `R`. -/
theorem radiusDraw_outProb [StatedStepCosts prim.C] (z : ℤ) (R : ℕ) :
    (P.radiusDraw prim z).outProb (· = R) =
      ∑ u ∈ Finset.range (2 ^ (4 * P.prec)),
        (if bsearch (P.sTil z) u P.Wcut (P.W + 1) = R then 1 else 0) * 2⁻¹ ^ (4 * P.prec) := by
  rw [radiusDraw, Comp.outProb_bind_out (Comp.meas_bitsDraw _) fun _ => Comp.meas_charge _ _ _]
  simp only [Comp.outProb_of_out (Comp.out_charge _ _ _)]
  rw [Comp.lintegral_out_returns (Comp.meas_bitsDraw _) (Comp.returns_bitsDraw _) _
    (fun ω v h => Finset.mem_range.2 (Comp.bitsDraw_lt _ ω v h))]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Comp.bitsDraw_law, ite_eq_left (Finset.mem_range.1 hu)]

/-- **The passes over distinct indices `l`**, from the vector `rs`: the result is `R` with
probability `∏_{i ∈ l} Pr[one radius = Rᵢ]` if `rs` agrees with `R` off `l`, else `0`. -/
theorem iterate_radiusPass_law [StatedStepCosts prim.C] (z : ℤ) {n : ℕ} (R : Fin n → ℕ) :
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
theorem radiiDraw_law [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) (R : Fin n → ℕ) :
    (P.radiiDraw prim z n).outProb (· = R) =
      ∏ i, (P.radiusDraw prim z).outProb (· = R i) := by
  rw [radiiDraw, P.iterate_radiusPass_law prim z R _ (List.nodup_finRange n),
    ite_eq_left (fun j hj => absurd (List.mem_finRange j) hj), Fin.prod_univ_def]

/-- **The radius sampler's law**: `Pr[(R₀, …, R_d) = R] = ∏ᵢ Pr[radiusDraw(ζ̂) = Rᵢ]`. -/
theorem radiusSampler_law [StatedStepCosts prim.C] (R : Fin (P.d + 1) → ℕ) :
    (P.radiusSampler prim).outProb (· = R) =
      ∏ i, (P.radiusDraw prim P.zetaNum).outProb (· = R i) := by
  refine Comp.outProb_bind_const (P.meas_zetaComp prim) (fun z => P.meas_radiiDraw prim z _) _
    (· = P.zetaNum) (fun ω => ⟨P.zetaNum, P.out_zetaComp prim ω, rfl⟩) ?_
  rintro z rfl
  exact P.radiiDraw_law prim _ _ R

/-- `S̃` strictly decreasing on `{W_cut, …, W + 1}` (the paper's "nonincreasing `S̃`", with every
`q̃(R) > 0`; it holds for every sufficiently large `N`, `radius_facts`). -/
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
theorem radiusDraw_law [StatedStepCosts prim.C] {z : ℤ} (hg : P.RadiusGood z) (R : ℕ) :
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

/-- **The closed form** (PDF p. 30): `Ŝ(a) = (2a+1) ζ̂^a + 2(ζ̂^{a+1} − ζ̂^{W+1})/(1 − ζ̂)` for
`a ≤ W`, `ζ̂ ≠ 1`. -/
theorem Shat_closed (z : ℤ) (hz : P.zq z ≠ 1) {a : ℕ} (ha : a ≤ P.W) :
    P.Shat z a = (2 * (a : ℝ) + 1) * P.zq z ^ a +
      2 * (P.zq z ^ (a + 1) - P.zq z ^ (P.W + 1)) / (1 - P.zq z) := by
  have h1 : (1 : ℝ) - P.zq z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  obtain ⟨k, rfl⟩ : ∃ k, a = P.W - k := ⟨P.W - a, by omega⟩
  induction k with
  | zero =>
    rw [Nat.sub_zero, Shat_succ P z le_rfl, Shat_W_succ, piHat, ite_eq_right (lt_irrefl _)]
    simp
  | succ k ih =>
    by_cases hk : k < P.W
    · rw [Shat_succ P z (by omega), show P.W - (k + 1) + 1 = P.W - k by omega, ih (by omega),
        piHat, ite_eq_left (by omega), show P.W - k = P.W - (k + 1) + 1 by omega]
      field_simp
      push_cast
      ring
    · rw [show P.W - (k + 1) = P.W - k by omega]; exact ih (by omega)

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

/-- The rounding error of `S̃`: `|S̃(a) − Ŝ(a)/Ẑ₁| ≤ 2^{−4P−1}` for `a ∈ {W_cut, …, W+1}`. -/
theorem sTil_err (z : ℤ) (hZ : P.Z1hat z ≠ 0) {a : ℕ} (ha : P.Wcut ≤ a)
    (ha' : a ≤ P.W + 1) :
    |(P.sTil z a : ℝ) / 2 ^ (4 * P.prec) - P.Shat z a / P.Z1hat z| ≤
      1 / (2 * 2 ^ (4 * P.prec)) := by
  have hK : (0 : ℝ) < 2 ^ (4 * P.prec) := by positivity
  unfold sTil
  split_ifs with h1 h2
  · have : a = P.Wcut := le_antisymm h1 ha
    subst this
    rw [show P.Shat z P.Wcut = P.Z1hat z from rfl, div_self hZ]
    push_cast
    rw [div_self hK.ne', sub_self, abs_zero]; positivity
  · rw [show a = P.W + 1 by omega, Shat_W_succ]; simp
  · set y := P.Shat z a / P.Z1hat z
    have hf1 := Int.floor_le (y * 2 ^ (4 * P.prec) + 1 / 2)
    have hf2 := Int.lt_floor_add_one (y * 2 ^ (4 * P.prec) + 1 / 2)
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hK]
      have : 1 / (2 * (2 : ℝ) ^ (4 * P.prec)) * 2 ^ (4 * P.prec) = 1 / 2 := by field_simp
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hK]
      have : (1 / (2 * (2 : ℝ) ^ (4 * P.prec)) + y) * 2 ^ (4 * P.prec) =
          1 / 2 + y * 2 ^ (4 * P.prec) := by field_simp
      linarith

/-- `|q̃(R) − q̂(R)| ≤ 2^{−4P}` for `R ∈ {W_cut, …, W}`. -/
theorem qTil_sub_qHat (z : ℤ) (hZ : P.Z1hat z ≠ 0) {R : ℕ}
    (hR : P.Wcut ≤ R) (hR' : R ≤ P.W) :
    |P.qTil z R - P.qHat z R| ≤ 1 / 2 ^ (4 * P.prec) := by
  have e1 := sTil_err z hZ hR (by omega)
  have e2 := sTil_err z hZ (a := R + 1) (by omega) (by omega)
  have hq : P.qHat z R = P.Shat z R / P.Z1hat z - P.Shat z (R + 1) / P.Z1hat z := by
    rw [Shat_succ P z hR', qHat]; field_simp; ring
  have ht : P.qTil z R = (P.sTil z R : ℝ) / 2 ^ (4 * P.prec) -
      (P.sTil z (R + 1) : ℝ) / 2 ^ (4 * P.prec) := by
    rw [qTil]; push_cast; ring
  rw [ht, hq]
  have : (1 : ℝ) / 2 ^ (4 * P.prec) = 1 / (2 * 2 ^ (4 * P.prec)) + 1 / (2 * 2 ^ (4 * P.prec)) := by
    field_simp; ring
  rw [this]
  calc _ = |((P.sTil z R : ℝ) / 2 ^ (4 * P.prec) - P.Shat z R / P.Z1hat z) -
        ((P.sTil z (R + 1) : ℝ) / 2 ^ (4 * P.prec) - P.Shat z (R + 1) / P.Z1hat z)| := by
          congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add e1 e2)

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

/-- **`q̃(R) = (1 + O(W^{−2})) q̂(R)` pointwise** (PDF p. 30), with constant `1`:
`|q̃(R) − q̂(R)| ≤ W^{−2} q̂(R)` for `R ∈ {W_cut, …, W}`. -/
theorem RadiusParams.qTil_near {R : ℕ} (hR1 : P.Wcut ≤ R) (hR2 : R ≤ P.W) :
    |P.qTil P.zetaNum R - P.qHat P.zetaNum R| ≤ P.qHat P.zetaNum R / (P.W : ℝ) ^ 2 := by
  obtain ⟨hW2, hWc, -, -, hexp, -, -⟩ := id hR
  obtain ⟨hρ, -, -⟩ := hR.rho_facts
  obtain ⟨hζ0, hζ1, -, -⟩ := hR.zeta_facts
  have hq := hR.qHat_ge hR2
  set w : ℝ := (P.W : ℝ)
  have hw0 : 0 < w := by linarith
  have hZ := (Z1hat_pos_le P.zetaNum hζ0 hζ1 hWc).1.ne'
  refine (qTil_sub_qHat P.zetaNum hZ hR1 hR2).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hq (by positivity))
  have h4P : (1 : ℝ) / 2 ^ (4 * P.prec) = (1 / 2 ^ P.prec) ^ 4 := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm]
  have hρ4 : (1 / (2 : ℝ) ^ P.prec) ^ 4 ≤ (1 / w ^ 5) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hρ 4
  have hEw : exp (2 * (P.Λ0 : ℝ)) ≤ w ^ 16 := by
    have h1 : exp (P.Λ0 : ℝ) ≤ w := by linarith [exp_pos (P.Λ0 : ℝ)]
    have h2 : exp (2 * (P.Λ0 : ℝ)) = exp (P.Λ0 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc exp (P.Λ0 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (exp_pos _).le h1 2
      _ ≤ w ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [h4P]
  refine hρ4.trans ?_
  have hE : exp (-(2 * (P.Λ0 : ℝ))) = 1 / exp (2 * (P.Λ0 : ℝ)) := by rw [exp_neg, one_div]
  rw [hE, div_pow, one_pow, ← pow_mul, div_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  calc exp (2 * (P.Λ0 : ℝ)) * (w ^ 2 * w ^ 2) ≤ w ^ 16 * (w ^ 2 * w ^ 2) := by gcongr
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

/-- **The facts of PDF p. 30 about the radius draw**, for every sufficiently large `N`:
* `ζ̂ ∈ (0, 1)` and `|ζ̂ − e^{−α_Lap}| ≤ 2^{−P} ≤ W^{−5}`;
* every `R ∈ {W_cut, …, W}` satisfies `q̂(R) ≥ W^{−2} e^{−2Λ₀}`, and
  `|q̃(R) − q̂(R)| ≤ W^{−2} q̂(R)` ("`q̃(R) = (1 + O(W^{−2})) q̂(R)` pointwise");
* `S̃` decreases strictly on `{W_cut, …, W + 1}` (`RadiusGood`, so `radiusDraw_law` applies). -/
theorem radius_facts : EvParams fun P =>
    0 < P.zq P.zetaNum ∧ P.zq P.zetaNum < 1 ∧
    |P.zq P.zetaNum - exp (-P.αL)| ≤ 1 / 2 ^ P.prec ∧ 1 / (2 : ℝ) ^ P.prec ≤ 1 / (P.W : ℝ) ^ 5 ∧
    (∀ R, P.Wcut ≤ R → R ≤ P.W →
      exp (-(2 * (P.Λ0 : ℝ))) / (P.W : ℝ) ^ 2 ≤ P.qHat P.zetaNum R ∧
      |P.qTil P.zetaNum R - P.qHat P.zetaNum R| ≤ P.qHat P.zetaNum R / (P.W : ℝ) ^ 2) ∧
    P.RadiusGood P.zetaNum :=
  radius_params.mono fun _ _ hR =>
    ⟨hR.zeta_facts.1, hR.zeta_facts.2.1, hR.zeta_facts.2.2.1, hR.rho_facts.1,
      fun _ _ h2 => ⟨hR.qHat_ge h2, hR.qTil_near ‹_› h2⟩, hR.radiusGood⟩

/-- **The radius sampler's law, for part (c)** (PDF p. 30, "independent `R₀, …, R_d ∼ q̃`"): for
every sufficiently large `N`, `Pr[(R₀, …, R_d) = R] = ∏ᵢ q̃(Rᵢ)` when every `Rᵢ ∈ {W_cut, …, W}`,
and `0` otherwise. -/
theorem radiusSampler_law_q : EvParams fun P => ∀ (prim : Primitives) [StatedStepCosts prim.C]
  (R : Fin (P.d + 1) → ℕ),
    (P.radiusSampler prim).outProb (· = R) =
      ∏ i, if P.Wcut ≤ R i ∧ R i ≤ P.W then ENNReal.ofReal (P.qTil P.zetaNum (R i)) else 0 :=
  radius_params.mono fun P _ hR prim _ R => by
    rw [radiusSampler_law]
    exact Finset.prod_congr rfl fun i _ => P.radiusDraw_law prim hR.radiusGood (R i)

end Params

end IntegerFactorization
