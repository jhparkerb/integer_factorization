module

public import IntegerFactorization.Sec6.LapSamplerCost
public import IntegerFactorization.Sec6.CharDrawCost
public import IntegerFactorization.Sec6.TreeLocalCBase

@[expose] public section

/-!
# Witnesses for the samplers `uniformCapped`, `uniformUncapped` and `bernoulli` of `Primitives`

`Witness.uniformC K T` is the paper's capped uniform draw (§2.1, PDF p. 8): draw
`m = ⌈log₂ K⌉` fair bits as `u < 2ᵐ` (`Comp.bitsDraw`), accept `u` if `u < K`, and repeat up to
`T` times (`Comp.capLoop`). `Witness.bernoulliC` is one such draw on `{0, …, Q−1}` read as
`u < P` (PDF p. 8). Both are built from `coin` (inside `bitsDraw`), `capLoop`, `bind` and `pure`
only; neither reads the coin sequence directly. `Witness.uniformUncappedC` is the uncapped draw
(§2.1, no cap). `uniformWitness C hC`, `uniformUncappedWitness C hC` and `bernoulliWitness C hC`
meet the fields `Primitives.uniformCapped`, `Primitives.uniformUncapped` and
`Primitives.bernoulli` as declared, for every `C ≥ 7`.

* `Comp.capLoop_law`: a proposal that never times out, accepts each `a ∈ S` with the same
  probability `p` and rejects with probability `r`, `r + |S| p = 1`, gives a capped loop that
  fails with probability `r^T` and whose law given success is uniform on `S`.
* `uniformC`: each attempt accepts with probability `K 2⁻ᵐ > 1/2`, so it fails with probability
  `rᵀ < 2⁻ᵀ`; the expected number of attempts is `≤ 2`, so the expected time is `≤ 2m`; the space
  is `≤ 2m + 5` (the state, one result of `≤ m + 3` bits, plus one attempt, `≤ m + 2`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-! ### Geometric sums in `ℝ≥0∞` -/

/-- `r + a = 1` gives `rᵀ + a ∑_{k<T} rᵏ = 1`. -/
theorem pow_add_mul_geom {r a : ℝ≥0∞} (h : r + a = 1) (T : ℕ) :
    r ^ T + a * ∑ k ∈ Finset.range T, r ^ k = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ', pow_zero, geom_shift]
    calc r ^ (T + 1) + a * (r * ∑ k ∈ Finset.range T, r ^ k + 1)
        = r * (r ^ T + a * ∑ k ∈ Finset.range T, r ^ k) + a := by ring
      _ = 1 := by rw [ih, mul_one, h]

/-- `r + a = 1` and `y ≤ a` give `∑_{k<T} rᵏ ≤ y⁻¹` (the expected number of attempts). -/
theorem geom_le_inv {r a y : ℝ≥0∞} (h : r + a = 1) (hy : y ≤ a) (T : ℕ) :
    ∑ k ∈ Finset.range T, r ^ k ≤ y⁻¹ := by
  have h1 : y * ∑ k ∈ Finset.range T, r ^ k ≤ 1 :=
    calc y * ∑ k ∈ Finset.range T, r ^ k ≤ a * ∑ k ∈ Finset.range T, r ^ k := by gcongr
      _ ≤ r ^ T + a * ∑ k ∈ Finset.range T, r ^ k := le_add_self
      _ = 1 := pow_add_mul_geom h T
  exact ENNReal.le_inv_iff_mul_le.2 (by rw [mul_comm]; exact h1)

/-! ### The law of a capped loop over a uniform proposal -/

/-- A computation whose output always lies in `{some none} ∪ {some (some a) | a ∈ S}`: the
probabilities of these values sum to `1`. -/
theorem outProb_reject_add_sum [DecidableEq α] {prop : Comp (Option (Option α))}
    (hp : prop.Meas) (S : Finset α)
    (hsupp : ∀ ω, ∃ v, prop.out ω = some v ∧ (v = some none ∨ ∃ a ∈ S, v = some (some a))) :
    prop.outProb (· = some none) + ∑ a ∈ S, prop.outProb (· = some (some a)) = 1 := by
  have hdisj : ∀ v ∈ insert (some none) (S.image fun a => some (some a)),
      ∀ w ∈ insert (some none) (S.image fun a => some (some a)), v ≠ w →
      Disjoint {ω | prop.out ω = some v} {ω | prop.out ω = some w} := by
    intro v _ w _ hvw
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; exact hvw (Option.some.inj h2)
  have hU : (⋃ v ∈ insert (some none) (S.image fun a => some (some a)),
      {ω | prop.out ω = some v}) = Set.univ := by
    ext ω
    obtain ⟨v, hv, h⟩ := hsupp ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, exists_prop]
    refine ⟨v, ?_, hv⟩
    rcases h with rfl | ⟨a, ha, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
  have := measure_biUnion_finset (μ := coinMeasure) (fun v hv w hw hvw => hdisj v hv w hw hvw)
    (fun v _ => measurableSet_out_eq hp v)
  rw [hU, measure_univ, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj (Option.some.inj h))] at this
  simpa [outProb] using this.symm

/-- **The capped loop over a uniform proposal.** If `prop` never times out, accepts each
`a ∈ S` with probability `p` and rejects with probability `r`, and `r + |S| p = 1`, then
`capLoop T prop` fails with probability `rᵀ`, and given success its law is uniform on `S`. -/
theorem capLoop_law [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} (hp : prop.Meas)
    (S : Finset α) {p r : ℝ≥0∞} (h0 : prop.outProb (· = none) = 0)
    (hacc : ∀ a ∈ S, prop.outProb (· = some (some a)) = p)
    (hrej : prop.outProb (· = some none) = r) (hsum : r + S.card * p = 1) :
    failProb (capLoop T prop) = r ^ T ∧
      ∀ a ∈ S, sampleProb (capLoop T prop) a = (1 - failProb (capLoop T prop)) / S.card := by
  have hf : failProb (capLoop T prop) = r ^ T := by
    rw [← outProb_eq_failProb, capLoop_none T hp, h0, hrej, zero_mul, zero_add]
  refine ⟨hf, fun a ha => ?_⟩
  have hc : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨a, ha⟩).ne'
  rw [← outProb_eq_sampleProb, capLoop_some T hp, hacc a ha, hrej, hf,
    ENNReal.eq_div_iff hc (ENNReal.natCast_ne_top _)]
  have hr : r ≤ 1 := le_self_add.trans hsum.le
  have := pow_add_mul_geom hsum T
  rw [← mul_assoc]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hr))
    (by rw [add_comm]; exact this)

end Comp

namespace Witness

open _root_.IntegerFactorization.Comp

/-- One attempt of the uniform draw on `{0, …, K−1}`: `m = ⌈log₂ K⌉` fair bits as `u < 2ᵐ`,
accepted if `u < K`, else rejected (PDF p. 8). -/
noncomputable def uniformProp (K : ℕ) : Comp (Option (Option ℕ)) :=
  bitsDraw (Nat.clog 2 K) >>=ᶜ fun u => pure (if u < K then some (some u) else some none)

/-- The capped uniform draw on `{0, …, K−1}`: up to `T` attempts (PDF p. 8). -/
noncomputable def uniformC (K T : ℕ) : Comp (Option ℕ) := capLoop T (uniformProp K)

theorem meas_uniformProp (K : ℕ) : (uniformProp K).Meas :=
  meas_bind (meas_bitsDraw _) fun _ => meas_pure _

theorem uniformProp_supp (K : ℕ) (ω : ℕ → Bool) :
    ∃ v, (uniformProp K).out ω = some v ∧
      (v = some none ∨ ∃ a ∈ Finset.range K, v = some (some a)) := by
  obtain ⟨⟨u, k⟩, hu⟩ := Option.isSome_iff_exists.1 (returns_bitsDraw (Nat.clog 2 K) (evens ω))
  refine ⟨if u < K then some (some u) else some none, ?_, ?_⟩
  · simp [uniformProp, out, Comp.bind, hu, Comp.pure]
  · split_ifs with h
    · exact Or.inr ⟨u, Finset.mem_range.2 h, rfl⟩
    · exact Or.inl rfl

theorem uniformProp_none (K : ℕ) : (uniformProp K).outProb (· = none) = 0 := by
  rw [uniformProp, outProb_bind_pure (meas_bitsDraw _)]
  have : (fun u : ℕ => (if u < K then some (some u) else some none) = none) = fun _ => False := by
    funext u; split_ifs <;> simp
  rw [this]; simp [outProb]

theorem uniformProp_acc {K k : ℕ} (hk : k < K) :
    (uniformProp K).outProb (· = some (some k)) = 2⁻¹ ^ Nat.clog 2 K := by
  rw [uniformProp, outProb_bind_pure (meas_bitsDraw _)]
  have : (fun u : ℕ => (if u < K then some (some u) else some none) = some (some k)) =
      (· = k) := by
    funext u; split_ifs with h
    · simp
    · exact propext (iff_of_false (by simp) (by omega))
  rw [this, bitsDraw_law, ite_eq_left (hk.trans_le (Nat.le_pow_clog (by norm_num) K))]

/-- One attempt rejects with probability `r`, `r + K 2⁻ᵐ = 1`. -/
theorem uniformProp_sum (K : ℕ) :
    (uniformProp K).outProb (· = some none) + K * 2⁻¹ ^ Nat.clog 2 K = 1 := by
  have := outProb_reject_add_sum (meas_uniformProp K) (Finset.range K) (uniformProp_supp K)
  rwa [Finset.sum_congr rfl fun k hk => uniformProp_acc (Finset.mem_range.1 hk),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

/-- Each attempt accepts with probability `K 2⁻ᵐ > 1/2` (`m = ⌈log₂ K⌉`, so `2ᵐ⁻¹ < K`). -/
theorem half_lt_acc {K : ℕ} (hK : 1 ≤ K) : 2⁻¹ < (K : ℝ≥0∞) * 2⁻¹ ^ Nat.clog 2 K := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 K) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    calc (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.2 (by norm_num)
      _ ≤ K := by exact_mod_cast hK
  · obtain ⟨n, hn⟩ : ∃ n, Nat.clog 2 K = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hlt : 2 ^ n < K := by
      have := Nat.pow_pred_clog_lt_self 2 (x := K) (by
        by_contra h; have : K = 1 := by omega
        subst this; simp at hn)
      rwa [hn, Nat.pred_succ] at this
    have e : (2⁻¹ : ℝ≥0∞) = (2 ^ n : ℕ) * 2⁻¹ ^ (n + 1) := by
      push_cast
      rw [pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_pow, one_mul]
    rw [hn]
    calc (2⁻¹ : ℝ≥0∞) = (2 ^ n : ℕ) * 2⁻¹ ^ (n + 1) := e
      _ < K * 2⁻¹ ^ (n + 1) := ENNReal.mul_lt_mul_left (by simp) (by simp) (Nat.cast_lt.2 hlt)

/-- One attempt rejects with probability `< 1/2`. -/
theorem uniformProp_rej_lt {K : ℕ} (hK : 1 ≤ K) :
    (uniformProp K).outProb (· = some none) < 2⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have := uniformProp_sum K
  have : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ < (uniformProp K).outProb (· = some none) + K * 2⁻¹ ^ Nat.clog 2 K :=
          ENNReal.add_lt_add_of_le_of_lt (by norm_num) h (half_lt_acc hK)
      _ = 1 := this
  exact lt_irrefl _ this

theorem clog_le_lg (K : ℕ) : Nat.clog 2 K ≤ lg K :=
  (Nat.clog_le_of_le_pow (Nat.lt_size_self K).le).trans (le_max_right _ _)

/-- One attempt: expected time `≤ m`, space `≤ m + 2`, result in `≤ m + 3` bits. -/
theorem ebnd_uniformProp (K : ℕ) :
    (uniformProp K).EBnd (Nat.clog 2 K : ℝ≥0∞) (Nat.clog 2 K + 2)
      (fun o => Sized.bits o ≤ Nat.clog 2 K + 3) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 K = m := ⟨_, rfl⟩
  have hb : (bitsDraw m).EBnd (m : ℝ≥0∞) (m + 2) (fun u => u < 2 ^ m) := by
    refine ⟨meas_bitsDraw m, by simpa using expTime_le_of_time_le (time_bitsDraw_le m), fun ω => ?_⟩
    obtain ⟨⟨u, k⟩, hu⟩ := Option.isSome_iff_exists.1 (returns_bitsDraw m ω)
    refine ⟨u, k, hu, bitsDraw_lt m ω u (by simp [out, hu]), ?_⟩
    have := space_bitsDraw_le m ω
    simpa [space, hu] using this
  have := hb.bind (f := fun u => pure (if u < K then some (some u) else some none))
    (fun _ => meas_pure _) (b := m + 1) (e₂ := 0) (s₂ := 0)
    (R := fun o : Option (Option ℕ) => Sized.bits o ≤ m + 3) fun u hu => ⟨LapCost.bits_nat_le hu,
      ebnd_pure (by
        split_ifs
        · show 1 + (1 + Sized.bits u) ≤ m + 3
          have := LapCost.bits_nat_le hu; omega
        · show 1 + (1 + 0) ≤ m + 3; omega)⟩
  rw [uniformProp, hm]
  exact this.mono (by simp) (by omega) fun _ h => h

/-- One attempt accepts only some `u < K`, on every coin sequence. -/
theorem uniformProp_support (K : ℕ) :
    (uniformProp K).AllOut fun o => ∀ a, o = some (some a) → a < K := by
  refine allOut_bind_any fun u => allOut_pure fun a ha => ?_
  split_ifs at ha with h
  · cases ha; exact h
  · cases ha

/-- **The capped uniform draw returns only values `< K`**, on every coin sequence (the support
clause of the field `Primitives.uniformCapped`). -/
theorem uniformC_support (K T : ℕ) :
    ∀ ω k, (uniformC K T).out ω = some (some k) → k < K :=
  fun ω k hk => allOut_capLoop (uniformProp_support K) T ω _ hk k rfl

/-- One attempt reads `⌈log₂ K⌉` coins and takes time `≤ ⌈log₂ K⌉`. -/
theorem time_uniformProp_le (K : ℕ) (ω : ℕ → Bool) :
    (uniformProp K).time ω ≤ (Nat.clog 2 K : ℕ∞) := by
  have := Comp.time_bind_le (t₂ := 0) (f := fun u => (Comp.pure (if u < K then some (some u)
    else some none) : Comp (Option (Option ℕ)))) (fun ω => time_bitsDraw_le (Nat.clog 2 K) ω)
    (fun _ _ _ ω' => by simp [time, Comp.pure]) ω
  simpa [uniformProp] using this

/-- **The capped uniform draw takes time `≤ T ⌈log₂ K⌉` on every coin sequence** (§2.1, PDF p. 8:
at most `T` attempts). -/
theorem time_uniformC_le (K T : ℕ) (ω : ℕ → Bool) :
    (uniformC K T).time ω ≤ ((T * Nat.clog 2 K : ℕ) : ℕ∞) := by
  have := time_capLoop_le T (time_uniformProp_le K) ω
  rw [uniformC]; push_cast; exact this

/-- **The capped uniform draw meets the field `Primitives.uniformCapped`** for every `C ≥ 7`. -/
theorem uniformC_spec (C : ℕ) (hC : 7 ≤ C) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    SamplerSpec (uniformC K T) ((C * lg K : ℕ) : ℝ≥0∞) (C * lg K) ∧
      failProb (uniformC K T) < 2⁻¹ ^ T ∧
      (∀ k < K, sampleProb (uniformC K T) k = (1 - failProb (uniformC K T)) / K) ∧
      (∀ ω k, (uniformC K T).out ω = some (some k) → k < K) ∧
      ∀ ω, (uniformC K T).time ω ≤ ((T * (C * lg K) : ℕ) : ℕ∞) := by
  unfold uniformC
  set r := (uniformProp K).outProb (· = some none)
  have hlaw := capLoop_law T (meas_uniformProp K) (Finset.range K) (uniformProp_none K)
    (fun k hk => uniformProp_acc (Finset.mem_range.1 hk)) rfl
    (by rw [Finset.card_range]; exact uniformProp_sum K)
  have hm := clog_le_lg K
  have hL := one_le_lg K
  refine ⟨?_, ?_, fun k hk => by simpa using hlaw.2 k (Finset.mem_range.2 hk),
    uniformC_support K T, fun ω => (time_uniformC_le K T ω).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (by nlinarith)))⟩
  · have hS : ∑ k ∈ Finset.range T, r ^ k ≤ 2 := by
      have := geom_le_inv (uniformProp_sum K) (half_lt_acc hK).le T
      rwa [inv_inv] at this
    have he := ebnd_capLoop T (ebnd_uniformProp K) (by omega : 2 ≤ Nat.clog 2 K + 3)
    refine ⟨he.1, he.2.1.trans ?_, fun ω => ?_⟩
    · calc (Nat.clog 2 K : ℝ≥0∞) * ∑ k ∈ Finset.range T, r ^ k ≤ Nat.clog 2 K * 2 := by
            gcongr
        _ ≤ ((C * lg K : ℕ) : ℝ≥0∞) := by
          rw [mul_comm]; exact_mod_cast (by nlinarith : 2 * Nat.clog 2 K ≤ C * lg K)
    · obtain ⟨x, k, h1, h2, h3⟩ := he.2.2 ω
      refine ⟨x, by simp [out, h1], h2.trans (by nlinarith), ?_⟩
      simp only [space, h1, Option.elim_some]
      exact h3.trans (Nat.cast_le.2 (by nlinarith))
  · rw [hlaw.1]
    exact ENNReal.pow_lt_pow_left (by omega) (uniformProp_rej_lt hK)

/-- The field `Primitives.uniformCapped` for the constant `C ≥ 7`. -/
noncomputable def uniformWitness (C : ℕ) (hC : 7 ≤ C) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    {c : Comp (Option ℕ) //
      SamplerSpec c ((C * lg K : ℕ) : ℝ≥0∞) (C * lg K) ∧
      failProb c < 2⁻¹ ^ T ∧
      (∀ k < K, sampleProb c k = (1 - failProb c) / K) ∧
      (∀ ω k, c.out ω = some (some k) → k < K) ∧
      ∀ ω, c.time ω ≤ ((T * (C * lg K) : ℕ) : ℕ∞)} :=
  ⟨uniformC K T, uniformC_spec C hC K T hK hT⟩

/-- The spec of the field `Primitives.uniformCapped` at the constant `C`, for `K` and `T`. -/
def UniformSpec (C K T : ℕ) (c : Comp (Option ℕ)) : Prop :=
  SamplerSpec c ((C * lg K : ℕ) : ℝ≥0∞) (C * lg K) ∧
    failProb c < 2⁻¹ ^ T ∧
    (∀ k < K, sampleProb c k = (1 - failProb c) / K) ∧
    (∀ ω k, c.out ω = some (some k) → k < K) ∧
    ∀ ω, c.time ω ≤ ((T * (C * lg K) : ℕ) : ℕ∞)

/-- A draw meeting `UniformSpec` returns `none` or some `k < K` almost surely: these
probabilities sum to `1` (as `Primitives.uniformCapped_sum`). -/
theorem UniformSpec.sum_eq_one {C K T : ℕ} {c : Comp (Option ℕ)} (hK : 1 ≤ K)
    (h : UniformSpec C K T c) :
    ∑ v ∈ insert none ((Finset.range K).image some), c.outProb (· = v) = 1 := by
  obtain ⟨-, -, hs, -, -⟩ := h
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
    outProb_eq_failProb]
  have : ∀ k ∈ Finset.range K, c.outProb (· = some k) = (1 - failProb c) / K := by
    intro k hk
    rw [outProb_eq_sampleProb]; exact hs k (Finset.mem_range.1 hk)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hf1 : failProb c ≤ 1 := prob_le_one
  rw [ENNReal.mul_div_cancel hK0 (ENNReal.natCast_ne_top K), add_tsub_cancel_of_le hf1]

/-- Bernoulli(`P/Q`) from one draw `c` on `{0, …, Q−1}`: `true` iff `u < P` (PDF p. 8). -/
noncomputable def bernoulliOf (P : ℕ) (c : Comp (Option ℕ)) : Comp (Option Bool) :=
  c >>=ᶜ fun o => pure (o.map (· < P))

/-- `Pr[bernoulliOf P c = some b]` for a draw meeting `UniformSpec` on `{0, …, Q−1}`: the
number of `k < Q` with `(k < P) = b`, each with probability `(1 − f)/Q`. -/
theorem outProb_bernoulliOf {C Q T P : ℕ} {c : Comp (Option ℕ)} (hQ : 1 ≤ Q)
    (h : UniformSpec C Q T c) (b : Bool) :
    (bernoulliOf P c).outProb (· = some b) =
      (((Finset.range Q).filter fun k => decide (k < P) = b).card : ℝ≥0∞) *
        ((1 - failProb c) / Q) := by
  classical
  have hm := h.1.1
  rw [bernoulliOf, outProb_bind_out hm (fun _ => meas_pure _),
    lintegral_out_eq_sum hm _ (ae_mem_of_sum hm _ (h.sum_eq_one hQ)),
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [show c.outProb (· = some k) = (1 - failProb c) / Q from
      (outProb_eq_sampleProb c k).trans (h.2.2.1 k (Finset.mem_range.1 hk))]]
  simp only [outProb_pure, Option.map_none, reduceCtorEq, ite_false, zero_mul, zero_add,
    Option.map_some, Option.some.injEq, ite_mul, one_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Bernoulli from a uniform draw meets the field `Primitives.bernoulli`** at the same
constant `C ≥ 2`. -/
theorem bernoulliOf_spec {C P Q T : ℕ} (hC : 2 ≤ C) (hPQ : P ≤ Q) (hQ : 1 ≤ Q)
    {c : Comp (Option ℕ)} (h : UniformSpec C Q T c) :
    SamplerSpec (bernoulliOf P c) ((C * lg Q : ℕ) : ℝ≥0∞) (C * lg Q) ∧
      failProb (bernoulliOf P c) < 2⁻¹ ^ T ∧
      sampleProb (bernoulliOf P c) true = (1 - failProb (bernoulliOf P c)) * P / Q ∧
      sampleProb (bernoulliOf P c) false =
        (1 - failProb (bernoulliOf P c)) * (Q - P : ℕ) / Q ∧
      (∀ ω b, (bernoulliOf P c).out ω = some (some b) → ∃ u < Q, b = decide (u < P)) ∧
      ∀ ω, (bernoulliOf P c).time ω ≤ ((T * (C * lg Q) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨⟨hm, he, hsp⟩, hf, hs0, hsupp, htime⟩ := h
  have hfail : failProb (bernoulliOf P c) = failProb c := by
    rw [← outProb_eq_failProb, ← outProb_eq_failProb, bernoulliOf,
      outProb_bind_pure hm]
    simp only [Option.map_eq_none_iff]
  have hL := one_le_lg Q
  have hcard : ∀ b : Bool, (((Finset.range Q).filter fun k => decide (k < P) = b).card : ℝ≥0∞) =
      if b then (P : ℝ≥0∞) else ((Q - P : ℕ) : ℝ≥0∞) := by
    intro b
    cases b
    · have : (Finset.range Q).filter (fun k => decide (k < P) = false) = Finset.Ico P Q := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          decide_eq_false_iff_not, not_lt]; omega
      rw [this, Nat.card_Ico]; rfl
    · have : (Finset.range Q).filter (fun k => decide (k < P) = true) = Finset.range P := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]; omega
      rw [this, Finset.card_range]; rfl
  refine ⟨⟨meas_bind hm fun _ => meas_pure _, ?_, fun ω => ?_⟩, hfail ▸ hf, ?_, ?_,
    fun ω b hb => ?_, fun ω => ?_⟩
  · rw [bernoulliOf, expTime_bind hm fun _ => meas_pure _]
    have h0 : ∀ ω, (c ω).elim 0 (fun _ => (0 : ℝ≥0∞)) = 0 := fun ω => by rcases c ω <;> rfl
    simpa [expTime_pure, h0] using he
  · obtain ⟨v, hv, hb, hs⟩ := hsp (evens ω)
    refine ⟨v.map fun k => decide (k < P), ?_, ?_, ?_⟩
    · rw [bernoulliOf, out_bind, hv]; rfl
    · rcases v with _ | v
      · show 1 + 0 ≤ C * lg Q; nlinarith
      · show 1 + 1 ≤ C * lg Q; nlinarith
    · refine space_bind_le (fun ω' => ?_) (fun ω' x hx ω'' => ?_) ω
      · obtain ⟨v', hv', -, hs'⟩ := hsp ω'; exact hs'
      · obtain ⟨v', hv', hb', -⟩ := hsp ω'
        rw [hv'] at hx; cases hx
        have : (Sized.bits x : ℕ∞) ≤ (C * lg Q : ℕ) := by exact_mod_cast hb'
        simpa [space, Comp.pure] using this
  · rw [← outProb_eq_sampleProb,
      outProb_bernoulliOf hQ ⟨⟨hm, he, hsp⟩, hf, hs0, hsupp, htime⟩, hcard, hfail]
    rw [ite_eq_left rfl, mul_comm (1 - failProb c), mul_div_assoc]
  · rw [← outProb_eq_sampleProb,
      outProb_bernoulliOf hQ ⟨⟨hm, he, hsp⟩, hf, hs0, hsupp, htime⟩, hcard, hfail]
    rw [ite_eq_right (by simp), mul_comm (1 - failProb c), mul_div_assoc]
  · obtain ⟨v, hv, -⟩ := hsp (evens ω)
    have hb' : (bernoulliOf P c).out ω = some (v.map fun k => decide (k < P)) := by
      rw [bernoulliOf, out_bind, hv]; rfl
    rw [hb'] at hb
    rcases v with _ | u
    · cases hb
    · cases hb
      exact ⟨u, hsupp (evens ω) u hv, rfl⟩
  · have := Comp.time_bind_le (t₂ := 0)
      (f := fun o : Option ℕ => (Comp.pure (o.map fun k => decide (k < P)) : Comp (Option Bool)))
      htime (fun _ _ _ ω' => by simp [time, Comp.pure]) ω
    simpa [bernoulliOf] using this

/-- The capped Bernoulli(`P/Q`) draw: one capped uniform draw on `{0, …, Q−1}` read as
`u < P`. -/
noncomputable def bernoulliC (P Q T : ℕ) : Comp (Option Bool) := bernoulliOf P (uniformC Q T)

/-- The field `Primitives.bernoulli` for the constant `C ≥ 7`. -/
noncomputable def bernoulliWitness (C : ℕ) (hC : 7 ≤ C) (P Q T : ℕ) (hPQ : P ≤ Q) (hQ : 1 ≤ Q)
    (hT : 1 ≤ T) :
    {c : Comp (Option Bool) //
      SamplerSpec c ((C * lg Q : ℕ) : ℝ≥0∞) (C * lg Q) ∧
      failProb c < 2⁻¹ ^ T ∧
      sampleProb c true = (1 - failProb c) * P / Q ∧
      sampleProb c false = (1 - failProb c) * (Q - P : ℕ) / Q ∧
      (∀ ω b, c.out ω = some (some b) → ∃ u < Q, b = decide (u < P)) ∧
      ∀ ω, c.time ω ≤ ((T * (C * lg Q) : ℕ) : ℕ∞)} :=
  ⟨bernoulliC P Q T, bernoulliOf_spec (by omega) hPQ hQ (uniformC_spec C hC Q T hQ hT)⟩

/-! ### The uncapped uniform draw (§2.1, PDF p. 8: "repeat until `u < K`") -/

/-- **The uncapped uniform draw** on `{0, …, K−1}`: attempts of `uniformProp K` until one
accepts (`Comp.untilLoop`); a run on which no attempt accepts diverges. -/
noncomputable def uniformUncappedC (K : ℕ) : Comp ℕ := untilLoop (uniformProp K)

/-- **The uncapped uniform draw meets the field `Primitives.uniformUncapped`** for every
`C ≥ 7`: it halts with probability `1`, its law is `Unif({0, …, K−1})`, its expected time is
`≤ C lg K` (Fatou over the caps, each `≤ 2⌈log₂ K⌉`), and a run that returns has space
`≤ C lg K`. -/
theorem uniformUncappedC_spec (C : ℕ) (hC : 7 ≤ C) (K : ℕ) (hK : 1 ≤ K) :
    (uniformUncappedC K).Meas ∧ (uniformUncappedC K).expTime ≤ ((C * lg K : ℕ) : ℝ≥0∞) ∧
      (∀ ω k, (uniformUncappedC K).out ω = some k →
        k < K ∧ (uniformUncappedC K).space ω ≤ ((C * lg K : ℕ) : ℕ∞)) ∧
      (uniformUncappedC K).outProb (fun _ => True) = 1 ∧
      ∀ k < K, (uniformUncappedC K).outProb (· = k) = (K : ℝ≥0∞)⁻¹ := by
  classical
  set r := (uniformProp K).outProb (· = some none)
  have hm := clog_le_lg K
  have hL := one_le_lg K
  have hmeas : (uniformUncappedC K).Meas := meas_untilLoop (meas_uniformProp K)
  have hlawT : ∀ T, ∀ k < K, sampleProb (capLoop T (uniformProp K)) k = (1 - r ^ T) / K := by
    intro T k hk
    have hlaw := capLoop_law T (meas_uniformProp K) (Finset.range K) (uniformProp_none K)
      (fun k hk => uniformProp_acc (Finset.mem_range.1 hk)) rfl
      (by rw [Finset.card_range]; exact uniformProp_sum K)
    have := hlaw.2 k (Finset.mem_range.2 hk)
    rw [Finset.card_range] at this
    rw [this, hlaw.1]
  have hr : r < 1 := (uniformProp_rej_lt hK).trans (by norm_num)
  have hinf : ⨅ T : ℕ, r ^ T = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      fun T => iInf_le _ T) (zero_le)
  have hlaw : ∀ k < K, (uniformUncappedC K).outProb (· = k) = (K : ℝ≥0∞)⁻¹ := by
    intro k hk
    rw [uniformUncappedC, outProb_untilLoop]
    calc ⨆ T, sampleProb (capLoop T (uniformProp K)) k = ⨆ T : ℕ, (1 - r ^ T) / K :=
          iSup_congr fun T => hlawT T k hk
      _ = (⨆ T : ℕ, (1 - r ^ T)) / K := (ENNReal.iSup_div _ _).symm
      _ = (K : ℝ≥0∞)⁻¹ := by rw [← ENNReal.sub_iInf, hinf, tsub_zero, one_div]
  have hhalt : (uniformUncappedC K).outProb (fun _ => True) = 1 := by
    refine le_antisymm prob_le_one ?_
    set A : ℕ → Set (ℕ → Bool) := fun k => {ω | ∃ v, (uniformUncappedC K).out ω = some v ∧ v = k}
    have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    calc (1 : ℝ≥0∞) = ∑ k ∈ Finset.range K, (K : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top K)]
      _ = ∑ k ∈ Finset.range K, coinMeasure (A k) :=
          Finset.sum_congr rfl fun k hk => (hlaw k (Finset.mem_range.1 hk)).symm
      _ = coinMeasure (⋃ k ∈ Finset.range K, A k) := by
          refine (measure_biUnion_finset (fun i _ j _ hij => ?_)
            fun k _ => hmeas.measurableSet_out _).symm
          refine Set.disjoint_left.2 fun ω hi hj => hij ?_
          obtain ⟨v, hv, rfl⟩ := hi
          obtain ⟨v', hv', rfl⟩ := hj
          rw [hv] at hv'
          exact Option.some.inj hv'
      _ ≤ (uniformUncappedC K).outProb (fun _ => True) := by
          refine measure_mono fun ω hω => ?_
          simp only [Set.mem_iUnion] at hω
          obtain ⟨k, -, v, hv, -⟩ := hω
          exact ⟨v, hv, trivial⟩
  refine ⟨hmeas, ?_, fun ω k hk => ⟨?_, ?_⟩, hhalt, hlaw⟩
  · refine expTime_untilLoop_le (meas_uniformProp K) hhalt
      (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    exact (uniformC_spec C hC K T hK hT).1.2.1
  · obtain ⟨T, hT⟩ := untilLoop_out_eq_some_iff.1 hk
    exact uniformC_support K T ω k hT
  · refine untilLoop_space_le (S := ((C * lg K : ℕ) : ℕ∞)) (fun T ω => ?_) ω hk
    obtain ⟨x, k, h1, -, h3⟩ :=
      (ebnd_capLoop T (ebnd_uniformProp K) (by omega : 2 ≤ Nat.clog 2 K + 3)).2.2 ω
    simp only [space, h1, Option.elim_some]
    exact h3.trans (Nat.cast_le.2 (by nlinarith))

/-- The field `Primitives.uniformUncapped` for the constant `C ≥ 7`. -/
noncomputable def uniformUncappedWitness (C : ℕ) (hC : 7 ≤ C) (K : ℕ) (hK : 1 ≤ K) :
    {c : Comp ℕ //
      c.Meas ∧ c.expTime ≤ ((C * lg K : ℕ) : ℝ≥0∞) ∧
      (∀ ω k, c.out ω = some k → k < K ∧ c.space ω ≤ ((C * lg K : ℕ) : ℕ∞)) ∧
      c.outProb (fun _ => True) = 1 ∧
      ∀ k < K, c.outProb (· = k) = (K : ℝ≥0∞)⁻¹} :=
  ⟨uniformUncappedC K, uniformUncappedC_spec C hC K hK⟩

end Witness

end IntegerFactorization
