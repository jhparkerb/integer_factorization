module

public import IntegerFactorization.Sec6.GboxDraw
public import IntegerFactorization.Sec6.AdjElim
public import IntegerFactorization.Sec6.LagrangeGaussComp
public import IntegerFactorization.StatedStepCosts
public import IntegerFactorization.Sec4.FiberParam
public import IntegerFactorization.Params
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Lemma 4.2(2), the lattice-point rejection loop (PDF p. 30)

Lemma 4.2(2) (PDF p. 29): "There is a uniform zero-error Las Vegas Turing machine outputting
`c̃ ∈ L̃_N ∩ B̃` … Capping its inner LLL-box rejection loop at `⌈10(L̂₁+1)²⌉` proposals (and each
coordinate uniform draw at `⌈10(L̂₁+1)²⌉` attempts) runs in deterministic `(ln N)^{O(1)}` time and
fails with probability `≤ e^{−5(ln N)²}`."

This file is the part of the proof (PDF p. 30) after the radii are drawn: "Given independent
`R₀, …, R_d ∼ q̃`, set `B_R := ∏_{i=0}^d [−Rᵢ, Rᵢ]`. To draw exactly from `Unif(L̃_N ∩ B_R)`,
apply deterministic `(3/4)`-LLL reduction (Section 2.1) to the standard basis `(N, 0, …, 0)` and
`(−m_Nⁱ mod N, 0, …, 1, …, 0)` (`1 ≤ i ≤ d`) of `Λ_{d+1}` to obtain a `(3/4)`-LLL-reduced basis
matrix `B_lat = [b₁, …, b_{d+1}] ∈ ℤ^{(d+1)×(d+1)}` with `det B_lat = ±N`, and compute
`A_adj := N B_lat⁻¹ ∈ ℤ^{(d+1)×(d+1)}` by exact Gaussian elimination in deterministic
`(ln N)^{O(1)}` time and `O(d³ ln N)` space. By Proposition 2.2(1) (since `g₁ᵈ ≥ Gᵈ > N/2`),
`sup_{z ∈ P_{d+1}} ‖z‖_∞ ≤ η_{d+1} := ⌈(d+1) 2^{(d+2)/2} G⌉`. Set `c̃₀ := (r_N, 0, …, 0) ∈ L̃_N`
and `B_R⁺ := ∏_{i=0}^d [−(Rᵢ + η_{d+1}), Rᵢ + η_{d+1}]`. Draw `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)`, compute
`y := A_adj (x − c̃₀)`, `k_j := ⌊(2y_j + N)/(2N)⌋` (so `θ_j := y_j/N − k_j ∈ [−1/2, 1/2)`), and
`c̃ := c̃₀ + B_lat k ∈ L̃_N` (the unique point of `L̃_N` with `x ∈ c̃ + P_{d+1}`), accepting iff
`c̃ ∈ B_R`.

Every `c̃ ∈ L̃_N ∩ B_R` satisfies `c̃ + P_{d+1} ⊆ B_R⁺` and `|(c̃ + P_{d+1}) ∩ ℤ^{d+1}| =
[ℤ^{d+1} : Λ_{d+1}] = N`, so accepted samples follow `Unif(L̃_N ∩ B_R)` exactly. By Proposition
2.2(2) and Lemma 2.8(2), `|L̃_N ∩ B_R| = (1/N) ∏_{i=0}^d (2Rᵢ + 1)(1 + O(L_N(2/3, −3.8)))`, and
each proposal accepts with probability `1 − O(L_N(2/3, −3.8)) > 3/4` (giving capped timeout
probability `≤ (1/4)^{10(ln N)²} + 11(ln N)²(d+1) 2^{−10(ln N)²} ≤ e^{−5(ln N)²}`)."

The radii `R` are an input (they are drawn by the layer-cake sampler, the other part of the
proof). `m_N` and `r_N` (Definition 4.1(2), PDF p. 28) are inputs too.

## The computation
* `Params.latSetup`: the standard basis (its entries `−m_Nⁱ mod N` by the §2.1 primitives
  `modpow` and `add`), the §2.1 primitive `lll` on it, `A_adj` by exact (fraction-free)
  Gaussian elimination on `[B_lat | I]` with the primitives `mul`, `add`, `divmod` (`aadjC`; its
  value `out_aadjC`, from `AdjElim.readV_elimV`), and `η_{d+1}` (computed from
  `X = (d+1)² 2^{d+2} G²` as `⌈√X⌉` by binary search over the primitives `add`, `divmod`, `mul`;
  the paper states no cost for it, so its §2.1 arithmetic is
  charged at §2.1 cost and its comparisons are free).
* `Params.latProp`: one proposal: `d+1` capped uniform draws (`x_i = u_i − (R_i + η)`, `u_i` uniform
  on `{0, …, 2(R_i + η)}`), then `y`, `k`, `c̃` by the arithmetic primitives (the paper derives no
  cost for them, so they are loops of `mul`, `add`, `divmod`), and the test `c̃ ∈ B_R`
  (comparisons, not charged: the paper charges no comparison, loop counter or zero test).
* `Params.latDraw = latSetup` then `capLoop ⌈10(L̂₁+1)²⌉ latProp`.

## The statements
* `returns_latDraw`, `meas_latDraw`: it returns a value on every coin sequence.
* `latDraw_some`: given acceptance the output is exactly `Unif(L̃_N ∩ B_R)`.
* `latCount`: `|N |L̃_N ∩ B_R| − ∏(2Rᵢ+1)| ≤ L_N(2/3, −3.8) ∏(2Rᵢ+1)`.
* `latAccept`: a proposal `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)` accepts with probability
  `N |L̃_N ∩ B_R| / |ℤ^{d+1} ∩ B_R⁺| ≥ 1 − 2 L_N(2/3, −3.8) > 3/4`.
* `latDraw_none_le`: timeout probability `≤ (1/4)^{10(ln N)²} + 11(ln N)²(d+1) 2^{−10(ln N)²}
  ≤ e^{−5(ln N)²}`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### Comp helpers -/

namespace Comp

variable {α β : Type}

/-- One pass of `mapC`: run `f i` and append its value to the results so far (the append is data
movement, not charged: the paper charges none). -/
@[glue_allow HAppend.hAppend@List rMove]
noncomputable def mapPass [Sized α] {n : ℕ} (f : Fin n → Comp α) (i : Fin n) (l : List α) :
    Comp (List α) :=
  f i >>=ᶜ fun a => pure (l ++ [a])

/-- The computation that returns a value on no coin sequence (used only on an unreachable branch).
-/
def diverge : Comp α := fun _ => none

theorem meas_diverge : (diverge : Comp α).Meas := by
  refine ⟨(Set.countable_singleton none).mono ?_, fun s => ?_⟩
  · rintro _ ⟨ω, rfl⟩; rfl
  · exact MeasurableSet.const (none ∈ s)

/-- Run `f 0, …, f (n−1)` in order and collect the results, as an overwrite loop
(`Comp.iterate`): the state is the list of the results so far, each pass's list overwriting the
last. The vector is read off the final list, which has length `n` on every run (`out_mapC`), so
the other branch is never reached. Data movement and the loop counter are not charged (the paper
charges neither). -/
@[glue_allow Fin.cast rMove, glue_allow List.get rMove, glue_allow List.length rCount]
noncomputable def mapC [Sized α] (n : ℕ) (f : Fin n → Comp α) : Comp (Fin n → α) :=
  iterate (mapPass f) (List.finRange n) [] >>=ᶜ fun l =>
    if h : l.length = n then pure (fun i => l.get (i.cast h.symm)) else diverge

theorem meas_mapPass [Sized α] {n : ℕ} {f : Fin n → Comp α} (hf : ∀ i, (f i).Meas) (i : Fin n)
    (l : List α) : (mapPass f i l).Meas :=
  meas_bind (hf i) fun _ => meas_pure _

theorem meas_mapC [Sized α] : ∀ (n : ℕ) {f : Fin n → Comp α},
    (∀ i, (f i).Meas) → (mapC n f).Meas := fun _ _ hf =>
  meas_bind (meas_iterate _ (meas_mapPass hf) _ _) fun l => by
    split_ifs
    · exact meas_pure _
    · exact meas_diverge

theorem out_mapPass [Sized α] {n : ℕ} {f : Fin n → Comp α} {v : Fin n → α}
    (hf : ∀ i ω, (f i).out ω = some (v i)) (i : Fin n) (l : List α) (ω : ℕ → Bool) :
    (mapPass f i l).out ω = some (l ++ [v i]) := by
  simp only [mapPass, out_bind, hf, Option.bind_some]; rfl

theorem foldl_append_map {γ : Type} (v : γ → α) :
    ∀ (xs : List γ) (l : List α), xs.foldl (fun l x => l ++ [v x]) l = l ++ xs.map v
  | [], l => by simp
  | x :: xs, l => by
    rw [List.foldl_cons, foldl_append_map v xs, List.map_cons, List.append_assoc]; rfl

theorem out_iterate_mapPass [Sized α] {n : ℕ} {f : Fin n → Comp α} {v : Fin n → α}
    (hf : ∀ i ω, (f i).out ω = some (v i)) (xs : List (Fin n)) (l : List α) (ω : ℕ → Bool) :
    (iterate (mapPass f) xs l).out ω = some (l ++ xs.map v) := by
  rw [out_iterate_foldl _ (fun i l => l ++ [v i]) (out_mapPass hf), foldl_append_map]

theorem out_mapC [Sized α] : ∀ (n : ℕ) {f : Fin n → Comp α} {v : Fin n → α},
    (∀ i ω, (f i).out ω = some (v i)) → ∀ ω, (mapC n f).out ω = some v := by
  intro n f v hf ω
  rw [mapC, out_bind, out_iterate_mapPass hf, Option.bind_some, List.nil_append,
    ← List.ofFn_eq_map, dite_eq_left_of_eq_true (eq_true List.length_ofFn)]
  simp only [out, pure, Option.map_some]
  congr 1
  funext i
  simp

/-- Integrating a function of the output of `c` followed by `pure ∘ φ`. -/
theorem lintegral_bind_pure [Sized α] {c : Comp α} (hc : c.Meas) (φ : α → β)
    (H : β → ℝ≥0∞) :
    ∫⁻ ω, ((c >>=ᶜ fun a => pure (φ a)).out ω).elim 0 H ∂coinMeasure =
      ∫⁻ ω, (c.out ω).elim 0 (fun a => H (φ a)) ∂coinMeasure := by
  have hF : Measurable fun ω => (c.out ω).elim 0 (fun a => H (φ a)) :=
    hc.measurable_comp (fun o : Option (α × Cost) => (o.map Prod.fst).elim 0 fun a => H (φ a))
  have hF2 : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) =>
      (c.out p.1).elim 0 (fun a => H (φ a)) := hF.comp measurable_fst
  have hpt : ∀ ω, ((c >>=ᶜ fun a => pure (φ a)).out ω).elim 0 H =
      (fun p : (ℕ → Bool) × (ℕ → Bool) => (c.out p.1).elim 0 (fun a => H (φ a)))
        (coinSplit ω) := by
    intro ω
    simp only [out_bind, coinSplit]
    rcases c.out (evens ω) with _ | a <;> rfl
  rw [lintegral_congr hpt, measurePreserving_coinSplit.lintegral_comp hF2,
    lintegral_prod _ hF2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

end Comp

/-! ### The capped coordinate draws -/

namespace Primitives

variable (prim : Primitives)

/-- One pass of `drawVec`, coordinate `i`: from a partially filled vector `some v`, the capped
uniform draw `uᵢ ∈ {0, …, Kᵢ − 1}` (`T` attempts), written into coordinate `i`, or `none` if it
times out; a timed-out state `none` is kept, at no cost (fail-fast). -/
@[glue_allow Function.update rMove,
  glue_allow Option.map rMove,
  glue_allow instDecidableEqFin rTest]
noncomputable def vecPass (T : ℕ) {n : ℕ} (K : Fin n → ℕ) (i : Fin n) :
    Option (Fin n → ℕ) → Comp (Option (Fin n → ℕ))
  | none => Comp.pure none
  | some v => prim.drawU (K i) T >>=ᶜ fun o => Comp.pure (o.map fun a => Function.update v i a)

/-- `d+1` capped uniform draws `uᵢ ∈ {0, …, Kᵢ − 1}`, each capped at `T` attempts, in order;
`none` if one of them times out. An overwrite loop (`Comp.iterate`): the state is the partially
filled vector (or `none` after a timeout), each pass's state overwriting the last. -/
noncomputable def drawVec (T : ℕ) (n : ℕ) (K : Fin n → ℕ) : Comp (Option (Fin n → ℕ)) :=
  Comp.iterate (prim.vecPass T K) (List.finRange n) (some fun _ => 0)

theorem meas_vecPass (T : ℕ) {n : ℕ} (K : Fin n → ℕ) (i : Fin n) (s : Option (Fin n → ℕ)) :
    (prim.vecPass T K i s).Meas := by
  rcases s with _ | v
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (prim.meas_drawU _ _) fun _ => Comp.meas_pure _

theorem returns_vecPass (T : ℕ) {n : ℕ} (K : Fin n → ℕ) (i : Fin n) (s : Option (Fin n → ℕ)) :
    (prim.vecPass T K i s).Returns := by
  rcases s with _ | v
  · exact fun _ => rfl
  · exact Comp.returns_bind (f := fun o => Comp.pure (o.map fun a => Function.update v i a))
      (prim.returns_drawU _ _) fun _ _ => rfl

theorem meas_drawVec (T : ℕ) : ∀ (n : ℕ) (K : Fin n → ℕ), (prim.drawVec T n K).Meas :=
  fun _ K => Comp.meas_iterate _ (prim.meas_vecPass T K) _ _

theorem returns_drawVec (T : ℕ) : ∀ (n : ℕ) (K : Fin n → ℕ), (prim.drawVec T n K).Returns :=
  fun _ K => Comp.returns_iterate _ (prim.returns_vecPass T K) _ _

/-- A timed-out state is kept by the remaining passes. -/
theorem out_iterate_vecPass_none (T : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    ∀ (xs : List (Fin n)) (ω : ℕ → Bool),
      (Comp.iterate (prim.vecPass T K) xs none).out ω = some none
  | [], _ => rfl
  | _ :: xs, ω => by
    rw [Comp.out_iterate_cons]
    exact out_iterate_vecPass_none T K xs (odds ω)

/-- The capped uniform draw's timeout probability `f(K)`. -/
noncomputable def fU (K T : ℕ) : ℝ≥0∞ := failProb (prim.drawU K T)

/-- One coordinate's probability `(1 − f(K))/K`. -/
noncomputable def qU (K T : ℕ) : ℝ≥0∞ := (1 - prim.fU K T) / K

theorem fU_eq (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    prim.fU K T = failProb (prim.uniformCapped K T hK hT).1 := by
  rw [fU, prim.drawU_eq K T hK hT]

theorem fU_lt (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) : prim.fU K T < 2⁻¹ ^ T := by
  rw [prim.fU_eq K T hK hT]; exact (prim.uniformCapped K T hK hT).2.2.1

theorem fU_le_one (K T : ℕ) : prim.fU K T ≤ 1 := prob_le_one

theorem K_mul_qU (K T : ℕ) (hK : 1 ≤ K) : (K : ℝ≥0∞) * prim.qU K T = 1 - prim.fU K T := by
  unfold qU
  rw [ENNReal.mul_div_cancel (by exact_mod_cast (show K ≠ 0 by omega)) (ENNReal.natCast_ne_top _)]

/-- The box `∏ {0, …, Kᵢ − 1}` of drawn vectors. -/
def ubox {n : ℕ} (K : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => Finset.range (K i)

/-- The probability that some coordinate draw times out. -/
noncomputable def fVec (T : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℝ≥0∞
  | 0, _ => 0
  | n + 1, K => prim.fU (K 0) T + (1 - prim.fU (K 0) T) * fVec T n (Fin.tail K)

/-- The timeout probability of the coordinate draws with caps `K₁, K₂, …`, in order. -/
noncomputable def fList (T : ℕ) : List ℕ → ℝ≥0∞
  | [] => 0
  | K :: Ks => prim.fU K T + (1 - prim.fU K T) * fList T Ks

theorem fVec_eq_fList (T : ℕ) : ∀ (n : ℕ) (K : Fin n → ℕ),
    prim.fVec T n K = prim.fList T (List.ofFn K)
  | 0, _ => rfl
  | n + 1, K => by rw [fVec, List.ofFn_succ, fList, fVec_eq_fList T n]; rfl

/-- Integrating against the capped uniform draw (any `K ≥ 1`, `T ≥ 1`). -/
theorem lintegral_drawU (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (h : Option ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((prim.drawU K T).out ω).elim 0 h ∂coinMeasure =
      h none * prim.fU K T + ∑ k ∈ Finset.range K, h (some k) * prim.qU K T := by
  rw [prim.drawU_eq K T hK hT, prim.lintegral_uniform K T hK hT, qU, prim.fU_eq K T hK hT]

open Classical in
/-- **Law of the passes over the coordinates `xs`** (distinct), from the partially filled vector
`v`: `Pr[some u] = ∏_{i ∈ xs} qᵢ` if `u` agrees with `v` off `xs` and `uᵢ < Kᵢ` on `xs`, else `0`;
`Pr[none]` is the timeout probability of the draws in order. -/
theorem iterate_vecPass_law (T : ℕ) (hT : 1 ≤ T) {n : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i) :
    ∀ (xs : List (Fin n)), xs.Nodup → ∀ v : Fin n → ℕ,
      (∀ u, (Comp.iterate (prim.vecPass T K) xs (some v)).outProb (· = some u) =
        if (∀ i, i ∉ xs → u i = v i) ∧ (∀ i ∈ xs, u i < K i) then
          (xs.map fun i => prim.qU (K i) T).prod else 0) ∧
      (Comp.iterate (prim.vecPass T K) xs (some v)).outProb (· = none) =
        prim.fList T (xs.map K)
  | [], _, v => by
    refine ⟨fun u => ?_, ?_⟩
    · rw [Comp.iterate_nil, Comp.outProb_pure]
      by_cases h : u = v
      · subst h; simp
      · have h' : ¬ ∀ i, u i = v i := fun h' => h (funext h')
        have h'' : ¬ some v = some u := fun e => h (Option.some.inj e).symm
        simp only [h'', ite_false, List.not_mem_nil, not_false_eq_true, forall_const,
          false_imp_iff, implies_true, and_true, h']
    · rw [Comp.iterate_nil, Comp.outProb_pure]; simp [fList]
  | i :: xs, hnd, v => by
    have hi : i ∉ xs := (List.nodup_cons.1 hnd).1
    have ih := iterate_vecPass_law T hT K hK xs (List.nodup_cons.1 hnd).2
    have hm := prim.meas_vecPass T K
    have hstep : ∀ Q : Option (Fin n → ℕ) → Prop,
        (Comp.iterate (prim.vecPass T K) (i :: xs) (some v)).outProb Q =
          (Comp.iterate (prim.vecPass T K) xs none).outProb Q * prim.fU (K i) T +
            ∑ k ∈ Finset.range (K i), (Comp.iterate (prim.vecPass T K) xs
              (some (Function.update v i k))).outProb Q * prim.qU (K i) T := by
      intro Q
      rw [Comp.outProb_iterate_cons _ hm, vecPass,
        Comp.lintegral_bind_pure (prim.meas_drawU _ _), prim.lintegral_drawU _ _ (hK i) hT]
      rfl
    have hnone : ∀ Q : Option (Fin n → ℕ) → Prop,
        (Comp.iterate (prim.vecPass T K) xs none).outProb Q = if Q none then 1 else 0 :=
      fun Q => Comp.outProb_of_out (prim.out_iterate_vecPass_none T K xs) Q
    refine ⟨fun u => ?_, ?_⟩
    · rw [hstep, hnone]
      simp only [reduceCtorEq, ite_false, zero_mul, zero_add, (ih _).1 u]
      have hc : ∀ k, ((∀ j, j ∉ xs → u j = Function.update v i k j) ∧ (∀ j ∈ xs, u j < K j)) ↔
          (k = u i ∧ ((∀ j, j ∉ i :: xs → u j = v j) ∧ (∀ j ∈ xs, u j < K j))) := by
        intro k
        constructor
        · rintro ⟨h1, h2⟩
          have hk : u i = k := by simpa using h1 i hi
          refine ⟨hk.symm, fun j hj => ?_, h2⟩
          have hji : j ≠ i := fun e => hj (e ▸ List.mem_cons_self ..)
          have := h1 j (fun hx => hj (List.mem_cons_of_mem _ hx))
          rwa [Function.update_of_ne hji] at this
        · rintro ⟨rfl, h1, h2⟩
          refine ⟨fun j hj => ?_, h2⟩
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact h1 j (by simp [hji, hj])
      simp only [hc, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
        List.forall_mem_cons, List.map_cons, List.prod_cons]
      split_ifs <;> first | rfl | exact mul_comm _ _
    · rw [hstep, hnone]
      simp only [ite_true, one_mul, fun k => (ih (Function.update v i k)).2, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, List.map_cons, fList]
      rw [mul_comm (prim.fList T _), ← mul_assoc, prim.K_mul_qU _ _ (hK i)]

open Classical in
/-- **Law of the coordinate draws**: `Pr[some u] = ∏ qᵢ` on the box, `0` off it;
`Pr[none] = fVec`. -/
theorem drawVec_law (T : ℕ) (hT : 1 ≤ T) : ∀ (n : ℕ) (K : Fin n → ℕ), (∀ i, 1 ≤ K i) →
    (∀ u, (prim.drawVec T n K).outProb (· = some u) =
      if u ∈ ubox K then ∏ i, prim.qU (K i) T else 0) ∧
    (prim.drawVec T n K).outProb (· = none) = prim.fVec T n K := by
  intro n K hK
  obtain ⟨hs, hn⟩ := prim.iterate_vecPass_law T hT K hK (List.finRange n) (List.nodup_finRange n)
    (fun _ => 0)
  refine ⟨fun u => ?_, ?_⟩
  · rw [drawVec, hs u, Fin.prod_univ_def]
    have : ((∀ i, i ∉ List.finRange n → u i = 0) ∧ (∀ i ∈ List.finRange n, u i < K i)) ↔
        u ∈ ubox K := by
      simp [ubox, List.mem_finRange]
    simp only [this]
  · rw [drawVec, hn, fVec_eq_fList, List.ofFn_eq_map]

theorem fVec_le (T : ℕ) : ∀ (n : ℕ) (K : Fin n → ℕ), prim.fVec T n K ≤ ∑ i, prim.fU (K i) T
  | 0, _ => by simp [fVec]
  | n + 1, K => by
    rw [fVec, Fin.sum_univ_succ]
    gcongr
    calc (1 - prim.fU (K 0) T) * prim.fVec T n (Fin.tail K) ≤ 1 * prim.fVec T n (Fin.tail K) := by
          gcongr; exact tsub_le_self
      _ = _ := one_mul _
      _ ≤ _ := fVec_le T n _

theorem fVec_add (T : ℕ) : ∀ (n : ℕ) (K : Fin n → ℕ),
    prim.fVec T n K + ∏ i, (1 - prim.fU (K i) T) = 1
  | 0, _ => by simp [fVec]
  | n + 1, K => by
    rw [fVec, Fin.prod_univ_succ, add_assoc, ← mul_add]
    have := fVec_add T n (Fin.tail K)
    simp only [Fin.tail] at this
    rw [this, mul_one, add_tsub_cancel_of_le (prim.fU_le_one _ _)]

open Classical in
/-- Integrating against the coordinate draws: a finite sum over the box. -/
theorem lintegral_drawVec (T : ℕ) (hT : 1 ≤ T) (n : ℕ) (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i)
    (h : Option (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, ((prim.drawVec T n K).out ω).elim 0 h ∂coinMeasure =
      h none * prim.fVec T n K + ∑ u ∈ ubox K, h (some u) * ∏ i, prim.qU (K i) T := by
  obtain ⟨hs, hn⟩ := prim.drawVec_law T hT n K hK
  have hm := prim.meas_drawVec T n K
  have hsum : ∑ v ∈ insert none ((ubox K).image some),
      (prim.drawVec T n K).outProb (· = v) = 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hn]
    have : ∀ u ∈ ubox K, (prim.drawVec T n K).outProb (· = some u) = ∏ i, prim.qU (K i) T :=
      fun u hu => by rw [hs u, ite_eq_left hu]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ubox, Fintype.card_piFinset]
    simp only [Finset.card_range]
    push_cast
    rw [← Finset.prod_mul_distrib]
    simp only [fun i => prim.K_mul_qU (K i) T (hK i)]
    exact prim.fVec_add T n K
  rw [Comp.lintegral_out_eq_sum hm _ (Comp.ae_mem_of_sum hm _ hsum), Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hn]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hs u, ite_eq_left hu]

end Primitives

/-! ### The lattice data and the map `x ↦ c̃` (pure values) -/

namespace LatDraw

variable {n : ℕ}

/-- The entry `−mⁱ mod N` of the standard basis, from `v = mⁱ mod N`. -/
def negMod (N : ℕ) (v : ℕ) : ℤ := if v = 0 then 0 else (N : ℤ) + -(v : ℤ)

/-- The standard basis of `Λ_n` (rows): `(N, 0, …, 0)` and `(eᵢ, 0, …, 1, …, 0)`, `1 ≤ i < n`. -/
def stdBasis (N : ℕ) (e : Fin n → ℤ) : Fin n → Fin n → ℤ := fun j s =>
  if (j : ℕ) = 0 then (if (s : ℕ) = 0 then (N : ℤ) else 0)
  else if (s : ℕ) = 0 then e j else if s = j then 1 else 0

/-- `B_lat`: the matrix whose `j`-th column is `b j`. -/
def blat (b : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun s j => b j s

theorem blat_apply (b : Fin n → Fin n → ℤ) (s j : Fin n) : blat b s j = b j s := rfl

/-- `A_adj = N B_lat⁻¹` (an integer matrix when `det B_lat = ±N`). -/
noncomputable def aadj (N : ℕ) (b : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun j s => (N : ℤ) * (blat b).adjugate j s / (blat b).det

/-- `y = A_adj (x − c̃₀)`. -/
def yv (A : Fin n → Fin n → ℤ) (c0 x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => ∑ t, A j t * (x t + -c0 t)

/-- `k_j = ⌊(2y_j + N)/(2N)⌋`. -/
def kv (N : ℕ) (A : Fin n → Fin n → ℤ) (c0 x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => roundDiv (yv A c0 x j) N

/-- `c̃ = c̃₀ + B_lat k`. -/
def cv (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 x : Fin n → ℤ) : Fin n → ℤ :=
  fun s => c0 s + ∑ j, b j s * kv N A c0 x j

/-- The integer combination `∑ⱼ eⱼ bⱼ`. -/
def lc (b : Fin n → Fin n → ℤ) (e : Fin n → ℤ) : Fin n → ℤ := fun s => ∑ j, e j * b j s

/-- The coset `L_{n,N}(r) = {c : ∑ cᵢ mⁱ ≡ r (mod N)}`. -/
def InCoset (N : ℕ) (m r : ℤ) (c : Fin n → ℤ) : Prop := (N : ℤ) ∣ ∑ s, c s * m ^ (s : ℕ) - r

section Algebra

variable (N : ℕ) (m r : ℤ) (b A : Fin n → Fin n → ℤ) (c0 : Fin n → ℤ)

theorem roundDiv_add (p e : ℤ) (hN : 0 < N) :
    roundDiv (p + N * e) N = roundDiv p N + e := by
  unfold roundDiv
  rw [show 2 * (p + (N : ℤ) * e) + N = (2 * p + N) + e * (2 * N) by ring]
  rw [Int.add_mul_ediv_right _ _ (by positivity)]

/-- `A_adj B_lat = N · 1`, entrywise. -/
def LeftInv : Prop := ∀ j k, ∑ t, A j t * b k t = if j = k then (N : ℤ) else 0

/-- `B_lat A_adj = N · 1`, entrywise. -/
def RightInv : Prop := ∀ s t, ∑ j, b j s * A j t = if s = t then (N : ℤ) else 0

theorem aadj_inv (hN : 0 < N) (hdet : |(blat b).det| = N) :
    LeftInv N b (aadj N b) ∧ RightInv N b (aadj N b) := by
  have hd : (blat b).det = N ∨ (blat b).det = -N := by
    rcases abs_eq (by positivity : (0 : ℤ) ≤ N) |>.1 hdet with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  -- `A_adj = σ adj`, `σ det = N`
  obtain ⟨σ, hσ, hA⟩ : ∃ σ : ℤ, σ * (blat b).det = N ∧
      ∀ j s, aadj N b j s = σ * (blat b).adjugate j s := by
    rcases hd with h | h
    · refine ⟨1, by rw [h]; ring, fun j s => ?_⟩
      simp only [aadj, h, one_mul]
      exact Int.mul_ediv_cancel_left _ hN0
    · refine ⟨-1, by rw [h]; ring, fun j s => ?_⟩
      simp only [aadj, h, Int.ediv_neg, Int.mul_ediv_cancel_left _ hN0]
      ring
  have hL := Matrix.adjugate_mul (blat b)
  have hR := Matrix.mul_adjugate (blat b)
  constructor
  · intro j k
    have := congrFun (congrFun hL j) k
    simp only [Matrix.mul_apply, blat_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at this
    simp only [hA]
    calc ∑ t, σ * (blat b).adjugate j t * b k t = σ * ∑ t, (blat b).adjugate j t * b k t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by rw [this]; split_ifs <;> simp [← hσ]
  · intro s t
    have := congrFun (congrFun hR s) t
    simp only [Matrix.mul_apply, blat_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at this
    simp only [hA]
    calc ∑ j, b j s * (σ * (blat b).adjugate j t) = σ * ∑ j, b j s * (blat b).adjugate j t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by rw [this]; split_ifs <;> simp [← hσ]

/-- **Equivariance**: `c̃(x + ∑ eⱼ bⱼ) = c̃(x) + ∑ eⱼ bⱼ`. -/
theorem cv_add_lc (hN : 0 < N) (hL : LeftInv N b A) (x e : Fin n → ℤ) :
    cv N b A c0 (x + lc b e) = cv N b A c0 x + lc b e := by
  have hy : ∀ j, yv A c0 (x + lc b e) j = yv A c0 x j + N * e j := by
    intro j
    simp only [yv, lc, Pi.add_apply]
    have : ∑ t, A j t * (∑ k, e k * b k t) = N * e j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ t, A j t * (e k * b k t) = e k * (if j = k then (N : ℤ) else 0) := by
        intro k; rw [← hL j k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [← this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hk : ∀ j, kv N A c0 (x + lc b e) j = kv N A c0 x j + e j := by
    intro j; simp only [kv, hy, roundDiv_add N _ _ hN]
  funext s
  simp only [cv, hk, lc, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `c̃(x)` lies in the coset of `c̃₀`. -/
theorem cv_inCoset (hmem : ∀ j, InLambda (N : ℤ) m (b j)) (hc0 : InCoset N m r c0)
    (x : Fin n → ℤ) : InCoset N m r (cv N b A c0 x) := by
  unfold InCoset cv
  have : ∑ s, (c0 s + ∑ j, b j s * kv N A c0 x j) * m ^ (s : ℕ) - r =
      (∑ s, c0 s * m ^ (s : ℕ) - r) + ∑ j, kv N A c0 x j * ∑ s, b j s * m ^ (s : ℕ) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun s j => b j s * kv N A c0 x j * m ^ (s : ℕ))]
    have : ∀ j s, b j s * kv N A c0 x j * m ^ (s : ℕ) = kv N A c0 x j * (b j s * m ^ (s : ℕ)) :=
      fun j s => by ring
    simp only [this]; ring
  rw [this]
  exact dvd_add hc0 (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hmem j) _)

/-- `x − c̃(x) = ∑ θⱼ bⱼ` with `θⱼ = yⱼ/N − kⱼ ∈ [−1/2, 1/2)`. -/
theorem sub_cv (hN : 0 < N) (hR : RightInv N b A) (x : Fin n → ℤ) :
    ∃ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) ∧
      ∀ s, ((x s - cv N b A c0 x s : ℤ) : ℝ) = ∑ j, θ j * (b j s : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun j => (yv A c0 x j : ℝ) / N - kv N A c0 x j, fun j => ?_, fun s => ?_⟩
  · -- `2N k ≤ 2y + N < 2N (k + 1)`
    have h2 : (0 : ℤ) < 2 * N := by positivity
    have h1 := Int.ediv_mul_le (2 * yv A c0 x j + N) h2.ne'
    have h3 := Int.lt_ediv_add_one_mul_self (2 * yv A c0 x j + N) h2
    simp only [kv, roundDiv]
    set k := (2 * yv A c0 x j + N) / (2 * N)
    have h1' : (k : ℝ) * (2 * N) ≤ 2 * yv A c0 x j + N := by exact_mod_cast h1
    have h3' : (2 * yv A c0 x j + N : ℝ) < (k + 1) * (2 * N) := by exact_mod_cast h3
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hNr]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNr]; nlinarith
  · have hy : ∑ j, b j s * yv A c0 x j = N * (x s + -c0 s) := by
      simp only [yv, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ t, ∑ j, b j s * (A j t * (x t + -c0 t)) =
          (if s = t then (N : ℤ) else 0) * (x t + -c0 t) := by
        intro t; rw [← hR s t, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hy' : (∑ j, (b j s : ℝ) * (yv A c0 x j : ℝ)) = N * ((x s : ℝ) - c0 s) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at this; rw [this]; ring
    simp only [cv]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    have : ∑ j, (yv A c0 x j : ℝ) * (b j s : ℝ) = N * ((x s : ℝ) - c0 s) := by
      rw [← hy']; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, mul_div_cancel_left₀ _ hNr.ne']
    have : ∑ j, (kv N A c0 x j : ℝ) * (b j s : ℝ) = ∑ j, (b j s : ℝ) * (kv N A c0 x j : ℝ) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring

open Classical in
/-- **Fiber count** (`|(c̃ + P) ∩ ℤⁿ| = [ℤⁿ : Λₙ] = N`): for `c̃` in the coset, if every `x` with
`c̃(x) = c̃` is `φ(u)` for some `u ∈ U` (`φ` injective), exactly `N` points of `U` map to `c̃`. -/
theorem fiber_card (hn : 0 < n) (hN : 0 < N) (hL : LeftInv N b A)
    (hmem : ∀ j, InLambda (N : ℤ) m (b j))
    (hspan : ∀ h : Fin n → ℤ, InLambda (N : ℤ) m h → ∃ e : Fin n → ℤ, ∀ s, h s = ∑ j, e j * b j s)
    (hc0 : InCoset N m r c0)
    {ι : Type} (U : Finset ι) (φ : ι → Fin n → ℤ) (hφ : Function.Injective φ)
    (c : Fin n → ℤ) (hc : InCoset N m r c)
    (hU : ∀ x, cv N b A c0 x = c → ∃ u ∈ U, φ u = x) :
    (U.filter fun u => cv N b A c0 (φ u) = c).card = N := by
  have : NeZero N := ⟨hN.ne'⟩
  let form : (Fin n → ℤ) → ZMod N := fun x => ((∑ s, x s * m ^ (s : ℕ) : ℤ) : ZMod N)
  have hlc : ∀ e, form (lc b e) = 0 := by
    intro e
    simp only [form, lc]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ∑ s, (∑ j, e j * b j s) * m ^ (s : ℕ) = ∑ j, e j * ∑ s, b j s * m ^ (s : ℕ) := by
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
    rw [this]; exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hmem j) _
  have hform_add : ∀ x y, form (x + y) = form x + form y := by
    intro x y; simp only [form, Pi.add_apply, add_mul, Finset.sum_add_distrib]; push_cast; rfl
  -- a difference in `Λ` is an integer combination
  have hdiff : ∀ x y, form x = form y → ∃ e, x = y + lc b e := by
    intro x y hxy
    have : InLambda (N : ℤ) m (x - y) := by
      unfold InLambda
      simp only [form] at hxy
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
      have : ∑ s, (x - y) s * m ^ (s : ℕ) =
          -(∑ s, y s * m ^ (s : ℕ) - ∑ s, x s * m ^ (s : ℕ)) := by
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
      rw [this]; exact (dvd_neg).2 hxy
    obtain ⟨e, he⟩ := hspan _ this
    refine ⟨e, funext fun s => ?_⟩
    have := he s
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, lc]; omega
  have hcard : (Finset.univ : Finset (ZMod N)).card = N := by
    rw [Finset.card_univ, ZMod.card]
  refine (Finset.card_bij (t := (Finset.univ : Finset (ZMod N))) (fun u _ => form (φ u))
    (fun _ _ => Finset.mem_univ _) ?_ ?_).trans hcard
  · intro u hu u' hu' h
    simp only [Finset.mem_filter] at hu hu'
    obtain ⟨e, he⟩ := hdiff _ _ h
    have h1 := cv_add_lc N b A c0 hN hL (φ u') e
    rw [← he, hu.2, hu'.2] at h1
    have : lc b e = 0 := by
      funext s; have := congrFun h1 s; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    rw [this, add_zero] at he
    exact hφ he
  · intro t _
    let z : Fin n → ℤ := fun s => if (s : ℕ) = 0 then ((t.val : ℕ) : ℤ) else 0
    have hz : form z = t := by
      simp only [form, z]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro s _ hs
        have : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
        simp [this]
      · simp
    have hcz : form c = form (cv N b A c0 z) := by
      have h1 := cv_inCoset N m r b A c0 hmem hc0 z
      simp only [form]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      unfold InCoset at hc h1
      have := dvd_sub h1 hc
      rwa [show ∑ s, cv N b A c0 z s * m ^ (s : ℕ) - r - (∑ s, c s * m ^ (s : ℕ) - r) =
        ∑ s, cv N b A c0 z s * m ^ (s : ℕ) - ∑ s, c s * m ^ (s : ℕ) by ring] at this
    obtain ⟨e, he⟩ := hdiff _ _ hcz
    have hx : cv N b A c0 (z + lc b e) = c := by
      rw [cv_add_lc N b A c0 hN hL, ← he]
    obtain ⟨u, hu, hφu⟩ := hU _ hx
    refine ⟨u, Finset.mem_filter.2 ⟨hu, by rw [hφu, hx]⟩, ?_⟩
    rw [hφu, hform_add, hlc, add_zero, hz]

end Algebra

/-- `X = (d+1)² 2^{d+2} G²`. -/
def etaX (d G : ℕ) : ℤ := ((d : ℤ) + 1) * ((d : ℤ) + 1) * 2 ^ (d + 2) * ((G : ℤ) * G)

/-- `η_{d+1} = ⌈√X⌉`. -/
def etaV (d G : ℕ) : ℤ :=
  if etaX d G ≤ 1 then etaX d G else csqrtV (etaX d G) (etaX d G).toNat 1 (etaX d G)

/-- **`η_{d+1} = ⌈(d+1) 2^{(d+2)/2} G⌉`** (PDF p. 30). -/
theorem etaV_eq (d G : ℕ) :
    etaV d G = ⌈((d + 1 : ℕ) : ℝ) * 2 ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) * G⌉₊ := by
  set X := etaX d G with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef, etaX]; positivity
  have hv : ((d + 1 : ℕ) : ℝ) * 2 ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) * G = Real.sqrt X := by
    have h2 : (2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) = Real.sqrt (2 ^ (d + 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h2, hXdef, etaX]
    push_cast
    rw [show ((d : ℝ) + 1) * ((d : ℝ) + 1) * 2 ^ (d + 2) * ((G : ℝ) * G) =
      (((d : ℝ) + 1) * G) ^ 2 * 2 ^ (d + 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  rw [hv]
  -- `k` with `(k−1)² < X ≤ k²`
  have key : ∀ k : ℤ, 0 ≤ k → (k = 0 ∧ X = 0 ∨ 1 ≤ k ∧ (k - 1) * (k - 1) < X ∧ X ≤ k * k) →
      k = ⌈Real.sqrt X⌉₊ := by
    intro k hk0 hk
    rcases hk with ⟨rfl, hX⟩ | ⟨hk1, hlo, hhi⟩
    · simp [hX]
    · have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0).symm
      rw [hkn]
      congr 1
      symm
      rw [Nat.ceil_eq_iff (by omega)]
      have hkr : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkn.symm
      have hkr1 : ((k.toNat - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), hkr]; simp
      rw [hkr, hkr1]
      have hlo' : ((k : ℝ) - 1) * ((k : ℝ) - 1) < X := by exact_mod_cast hlo
      have hhi' : (X : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast hhi
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      constructor
      · rw [show (k : ℝ) - 1 = Real.sqrt (((k : ℝ) - 1) ^ 2) by
          rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      · rw [show (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
  unfold etaV
  rw [← hXdef]
  split_ifs with h
  · apply key X hX0
    rcases (show X = 0 ∨ X = 1 by omega) with h0 | h1
    · exact Or.inl ⟨h0, h0⟩
    · exact Or.inr ⟨by omega, by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  · obtain ⟨h1, h2, h3⟩ := csqrtV_spec X X.toNat 1 X (by norm_num) (by omega) (by omega)
      (by nlinarith) (by omega)
    exact key _ (by omega) (Or.inr ⟨h1, h2, h3⟩)

end LatDraw

/-! ### The computation -/

namespace Primitives

variable (prim : Primitives)

open LatDraw

/-- `k = ⌊(2y + N)/(2N)⌋` (PDF p. 30) by the §2.1 `mul`, `add` and `divmod`; the zero test of
`2N` is not charged (the paper charges no zero test). -/
noncomputable def rdC (p : ℤ) (N : ℕ) : Comp ℤ :=
  (prim.mul 2 p).run >>=ᶜ fun a => (prim.add a N).run >>=ᶜ fun b =>
  (prim.mul 2 N).run >>=ᶜ fun c =>
    if h : c = 0 then Comp.pure 0 else (prim.divmod b c h).run >>=ᶜ fun r => Comp.pure r.1

theorem out_rdC (p : ℤ) (N : ℕ) (ω : ℕ → Bool) : (prim.rdC p N).out ω = some (roundDiv p N) := by
  simp only [rdC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  split_ifs with h
  · have hq : (N : ℤ) = 0 := by omega
    simp [Comp.out, Comp.pure, roundDiv, hq]
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, out_pure, roundDiv]

theorem meas_rdC (p : ℤ) (N : ℕ) : (prim.rdC p N).Meas := by
  refine Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun c => ?_
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

/-- One pass of `dotC`, index `i`, from the partial sum `s = ∑_{j > i} aⱼ bⱼ`: `p = aᵢ bᵢ` by `mul`,
then `p + s` by `add` (§2.1). -/
noncomputable def dotPass {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) (s : ℤ) : Comp ℤ :=
  (prim.mul (a i) (b i)).run >>=ᶜ fun p => (prim.add p s).run

/-- `∑ᵢ aᵢ bᵢ`: `n` multiplications and `n` additions (§2.1), as an overwrite loop
(`Comp.iterate`) over `i = n − 1, …, 0` whose state, the partial sum, is overwritten at each pass;
the loop counter is not charged. -/
@[glue_allow List.reverse rMove]
noncomputable def dotC (n : ℕ) (a b : Fin n → ℤ) : Comp ℤ :=
  Comp.iterate (prim.dotPass a b) (List.finRange n).reverse 0

theorem out_dotPass {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) (s : ℤ) (ω : ℕ → Bool) :
    (prim.dotPass a b i s).out ω = some (a i * b i + s) := rfl

theorem meas_dotPass {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) (s : ℤ) :
    (prim.dotPass a b i s).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => DetCost.meas_run _

theorem foldr_add_sum {γ : Type} (g : γ → ℤ) :
    ∀ l : List γ, l.foldr (fun x s => g x + s) 0 = (l.map g).sum
  | [] => rfl
  | x :: l => by rw [List.foldr_cons, foldr_add_sum g l, List.map_cons, List.sum_cons]

theorem out_dotC : ∀ (n : ℕ) (a b : Fin n → ℤ) (ω : ℕ → Bool),
    (prim.dotC n a b).out ω = some (∑ i, a i * b i) := by
  intro n a b ω
  rw [dotC, Comp.out_iterate_foldl _ (fun i s => a i * b i + s) (prim.out_dotPass a b),
    List.foldl_reverse, foldr_add_sum (fun i => a i * b i), Fin.sum_univ_def]

theorem meas_dotC : ∀ (n : ℕ) (a b : Fin n → ℤ), (prim.dotC n a b).Meas :=
  fun _ a b => Comp.meas_iterate _ (prim.meas_dotPass a b) _ _

/-- `x = u − h`, `z = x − c̃₀`, `y = A_adj z`, `k = ⌊(2y + N)/(2N)⌋`, `c̃ = c̃₀ + B_lat k`
(PDF p. 30), by the arithmetic primitives. -/
noncomputable def detC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (u : Fin n → ℕ) : Comp (Fin n → ℤ) :=
  Comp.mapC n (fun s => (prim.add (u s) (-h s)).run) >>=ᶜ fun x =>
  Comp.mapC n (fun s => (prim.add (x s) (-c0 s)).run) >>=ᶜ fun z =>
  Comp.mapC n (fun j => prim.dotC n (A j) z) >>=ᶜ fun y =>
  Comp.mapC n (fun j => prim.rdC (y j) N) >>=ᶜ fun k =>
  Comp.mapC n (fun s => prim.dotC n (fun j => b j s) k >>=ᶜ fun t => (prim.add (c0 s) t).run)

/-- The drawn point `x = u − h`. -/
def xOf {n : ℕ} (h : Fin n → ℤ) (u : Fin n → ℕ) : Fin n → ℤ := fun s => (u s : ℤ) + -h s

theorem out_detC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (u : Fin n → ℕ) (ω : ℕ → Bool) :
    (prim.detC N b A c0 h u).out ω = some (cv N b A c0 (xOf h u)) := by
  simp only [detC, Comp.out_bind]
  rw [Comp.out_mapC n (f := fun s => (prim.add (u s) (-h s)).run) (v := xOf h u)
    (fun s ω => DetCost.out_run _ ω), Option.bind_some]
  rw [Comp.out_mapC n (f := fun s => (prim.add (xOf h u s) (-c0 s)).run)
    (v := fun s => xOf h u s + -c0 s) (fun s ω => DetCost.out_run _ ω), Option.bind_some]
  rw [Comp.out_mapC n (f := fun j => prim.dotC n (A j) fun s => xOf h u s + -c0 s)
    (v := yv A c0 (xOf h u)) (fun j ω => prim.out_dotC n _ _ ω), Option.bind_some]
  rw [Comp.out_mapC n (f := fun j => prim.rdC (yv A c0 (xOf h u) j) N)
    (v := kv N A c0 (xOf h u)) (fun j ω => prim.out_rdC _ _ ω), Option.bind_some]
  refine Comp.out_mapC n (fun s ω => ?_) _
  simp only [Comp.out_bind, prim.out_dotC, Option.bind_some, DetCost.out_run, cv]

theorem meas_detC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (u : Fin n → ℕ) : (prim.detC N b A c0 h u).Meas :=
  Comp.meas_bind (Comp.meas_mapC n fun _ => DetCost.meas_run _) fun _ =>
  Comp.meas_bind (Comp.meas_mapC n fun _ => DetCost.meas_run _) fun _ =>
  Comp.meas_bind (Comp.meas_mapC n fun _ => prim.meas_dotC n _ _) fun _ =>
  Comp.meas_bind (Comp.meas_mapC n fun _ => prim.meas_rdC _ _) fun _ =>
  Comp.meas_mapC n fun _ => Comp.meas_bind (prim.meas_dotC n _ _) fun _ => DetCost.meas_run _

/-- The deterministic part of a proposal: `c̃` from `u`, then the test `c̃ ∈ B_R` (PDF p. 30,
"accepting iff `c̃ ∈ B_R`"). The test is a set of comparisons, which the paper does not charge. -/
@[glue_allow Nat.decidableForallFin rTest, glue_allow abs rNeg]
noncomputable def propDetC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (R : Fin n → ℕ) (u : Fin n → ℕ) : Comp (Option (Option (Fin n → ℤ))) :=
  prim.detC N b A c0 h u >>=ᶜ fun c =>
    Comp.pure (if ∀ s, |c s| ≤ R s then some (some c) else some none)

theorem out_propDetC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (R : Fin n → ℕ) (u : Fin n → ℕ) (ω : ℕ → Bool) :
    (prim.propDetC N b A c0 h R u).out ω =
      some (if ∀ s, |cv N b A c0 (xOf h u) s| ≤ R s then some (some (cv N b A c0 (xOf h u)))
        else some none) := by
  simp only [propDetC, Comp.out_bind, prim.out_detC, Option.bind_some, out_pure]

theorem meas_propDetC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (R : Fin n → ℕ) (u : Fin n → ℕ) : (prim.propDetC N b A c0 h R u).Meas :=
  Comp.meas_bind (prim.meas_detC _ _ _ _ _ _) fun _ => Comp.meas_pure _

/-- The entry `−mʲ mod N` of the standard basis (PDF p. 30: "`(−m_N^i mod N, 0, …, 1, …, 0)`"):
`modpow` (§2.1), then `N − v` by `add` (§2.1); `0` for the first row, which is `(N, 0, …, 0)`.
The paper states no cost for building the basis; its §2.1 operations are charged at §2.1 cost, the
index and zero tests are not charged (the paper charges no test). -/
noncomputable def entC {n : ℕ} (N m : ℕ) (j : Fin n) : Comp ℤ :=
  if (j : ℕ) = 0 then Comp.pure 0 else
  if h : 2 ≤ N ∧ m < N then (prim.modpow m j N h.1 h.2).run >>=ᶜ fun v =>
    if v = 0 then Comp.pure 0 else (prim.add N (-(v : ℤ))).run
  else Comp.pure 0

/-- Its value. -/
def entV {n : ℕ} (N m : ℕ) (j : Fin n) : ℤ :=
  if (j : ℕ) = 0 then 0 else if 2 ≤ N ∧ m < N then negMod N (m ^ (j : ℕ) % N) else 0

theorem out_entC {n : ℕ} (N m : ℕ) (j : Fin n) (ω : ℕ → Bool) :
    (prim.entC N m j).out ω = some (entV N m j) := by
  unfold entC entV
  by_cases h1 : (j : ℕ) = 0
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 2 ≤ N ∧ m < N
    · rw [dite_eq_left h2, ite_eq_left h2]
      simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, negMod]
      by_cases h3 : m ^ (j : ℕ) % N = 0
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]; exact DetCost.out_run _ _
    · rw [dite_eq_right h2, ite_eq_right h2]; rfl

theorem meas_entC {n : ℕ} (N m : ℕ) (j : Fin n) : (prim.entC N m j).Meas := by
  unfold entC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun v => by
      split_ifs
      · exact Comp.meas_pure _
      · exact DetCost.meas_run _
  · exact Comp.meas_pure _

/-- The hypotheses of the §2.1 `lll` primitive on the standard basis, with `B₀ = N`. -/
def LLLOk {n : ℕ} (N : ℕ) (e : Fin n → ℤ) : Prop :=
  1 ≤ n ∧ 2 ≤ N ∧ LinearIndependent ℤ (stdBasis N e) ∧
    ∀ j, ∑ i, stdBasis N e j i ^ 2 ≤ (N : ℤ) ^ 2

open Classical in
/-- The `(3/4)`-LLL-reduced basis the §2.1 primitive returns. -/
noncomputable def lllV {n : ℕ} (N : ℕ) (e : Fin n → ℤ) : Option (Fin n → Fin n → ℤ) :=
  if h : LLLOk N e then
    some (prim.lll n h.1 (stdBasis N e) h.2.2.1 N h.2.1 h.2.2.2).val
  else none

/-- **The entries of `B_lat` are below `n N`**: the reduced rows returned by the §2.1 `lll`
primitive on the standard basis (`B₀ = N`) satisfy `‖b_j‖² ≤ n N²`, so every entry has
`|b_{ji}| ≤ n N` — about `lg N` bits, as the paper's own sizes on p. 30 require. This is the bound
the `A_adj` step consumes (`detB_aadjC_of_lllV`); the primitive's space `C n³ lg N` bounds the
entries too (`lllV_bits`) but is `n³` times larger. -/
theorem lllV_natAbs_le {n : ℕ} (N : ℕ) (e : Fin n → ℤ) {b : Fin n → Fin n → ℤ}
    (h : prim.lllV N e = some b) : ∀ j i, (b j i).natAbs ≤ n * N := by
  unfold lllV at h
  split_ifs at h with hok
  · cases h; exact (prim.lll _ _ _ _ _ _ _).spec.2.2

open Classical in
/-- "apply deterministic `(3/4)`-LLL reduction (Section 2.1) to the standard basis" (p. 30). -/
@[glue_allow LatDraw.stdBasis rMove]
noncomputable def lllC {n : ℕ} (N : ℕ) (e : Fin n → ℤ) : Comp (Option (Fin n → Fin n → ℤ)) :=
  if h : LLLOk N e then
    (prim.lll n h.1 (stdBasis N e) h.2.2.1 N h.2.1 h.2.2.2).run >>=ᶜ fun b => Comp.pure (some b)
  else Comp.pure none

theorem out_lllC {n : ℕ} (N : ℕ) (e : Fin n → ℤ) (ω : ℕ → Bool) :
    (prim.lllC N e).out ω = some (prim.lllV N e) := by
  unfold lllC lllV
  split_ifs
  · simp only [Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some]; rfl
  · rfl

theorem meas_lllC {n : ℕ} (N : ℕ) (e : Fin n → ℤ) : (prim.lllC N e).Meas := by
  unfold lllC
  split_ifs
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _
  · exact Comp.meas_pure _

/-- One entry of a pass of the elimination (`AdjElim.rowOp`): `(D' x − a y) / D` by `mul`, `mul`,
`add` and `divmod` (§2.1); the zero test of `D` before `divmod` is not charged (the paper charges no
test). -/
noncomputable def elimEntryC (D D' a x y : ℤ) : Comp ℤ :=
  if h : D = 0 then Comp.pure 0 else
  (prim.mul D' x).run >>=ᶜ fun p => (prim.mul a y).run >>=ᶜ fun q =>
  (prim.add p (-q)).run >>=ᶜ fun t => (prim.divmod t D h).run >>=ᶜ fun qr => Comp.pure qr.1

theorem out_elimEntryC (D D' a x y : ℤ) (ω : ℕ → Bool) :
    (prim.elimEntryC D D' a x y).out ω = some ((D' * x + -(a * y)) / D) := by
  unfold elimEntryC
  split_ifs with h
  · rw [h, Int.ediv_zero]; rfl
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]; rfl

theorem meas_elimEntryC (D D' a x y : ℤ) : (prim.elimEntryC D D' a x y).Meas := by
  unfold elimEntryC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _)
      fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
        Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

/-- The row operation of one pass on a half `X` of `[B | I]` (`AdjElim.rowOp`): row `r` kept, every
other row `i` replaced entry by entry (`elimEntryC`). -/
@[glue_allow instDecidableEqFin rTest]
noncomputable def elimRowOpC {n : ℕ} (D D' : ℤ) (u : Fin n → ℤ) (r : Fin n)
    (X : Fin n → Fin n → ℤ) : Comp (Fin n → Fin n → ℤ) :=
  Comp.mapC n fun i => if i = r then Comp.pure (X r) else
    Comp.mapC n fun c => prim.elimEntryC D D' (u i) (X i c) (X r c)

theorem out_elimRowOpC {n : ℕ} (D D' : ℤ) (u : Fin n → ℤ) (r : Fin n) (X : Fin n → Fin n → ℤ)
    (ω : ℕ → Bool) : (prim.elimRowOpC D D' u r X).out ω = some (AdjElim.rowOp D D' u r X) := by
  refine Comp.out_mapC _ (fun i ω => ?_) ω
  by_cases hi : i = r
  · rw [ite_eq_left hi]
    show some (X r) = some fun c => AdjElim.rowOp D D' u r X i c
    simp [AdjElim.rowOp, hi]
  · rw [ite_eq_right hi]
    refine Comp.out_mapC _ (fun c ω => ?_) ω
    rw [prim.out_elimEntryC]
    simp [AdjElim.rowOp, hi]

theorem meas_elimRowOpC {n : ℕ} (D D' : ℤ) (u : Fin n → ℤ) (r : Fin n) (X : Fin n → Fin n → ℤ) :
    (prim.elimRowOpC D D' u r X).Meas :=
  Comp.meas_mapC _ fun i => by
    split_ifs
    · exact Comp.meas_pure _
    · exact Comp.meas_mapC _ fun _ => prim.meas_elimEntryC _ _ _ _ _

/-- Pass `k` of the elimination (`AdjElim.passV`): the pivot search (comparisons and zero tests,
not charged), then the row operation on both halves of `[B | I]`; `none` when column `k` has no
pivot (then `det B_lat = 0`, `AdjElim.det_eq_zero_of_no_pivot`). -/
@[glue_allow AdjElim.pivotRow rTest]
noncomputable def elimPassC {n : ℕ} (k : ℕ) :
    Option (AdjElim.ElimSt n) → Comp (Option (AdjElim.ElimSt n))
  | none => Comp.pure none
  | some (D, U, V) =>
    if hk : k < n then
      match AdjElim.pivotRow U k hk with
      | none => Comp.pure none
      | some r =>
        prim.elimRowOpC D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r U >>=ᶜ fun U' =>
        prim.elimRowOpC D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r V >>=ᶜ fun V' =>
          Comp.pure (some (U r ⟨k, hk⟩, U', V'))
    else Comp.pure (some (D, U, V))

theorem out_elimPassC {n : ℕ} (k : ℕ) (s : Option (AdjElim.ElimSt n)) (ω : ℕ → Bool) :
    (prim.elimPassC k s).out ω = some (AdjElim.passV k s) := by
  rcases s with _ | ⟨D, U, V⟩
  · rfl
  · by_cases hk : k < n
    · simp only [elimPassC, AdjElim.passV, hk, ↓reduceDIte]
      rcases AdjElim.pivotRow U k hk with _ | r
      · rfl
      · simp only [Comp.out_bind, prim.out_elimRowOpC, Option.bind_some]; rfl
    · simp only [elimPassC, AdjElim.passV, hk, ↓reduceDIte]; rfl

theorem meas_elimPassC {n : ℕ} (k : ℕ) (s : Option (AdjElim.ElimSt n)) :
    (prim.elimPassC k s).Meas := by
  rcases s with _ | ⟨D, U, V⟩
  · exact Comp.meas_pure _
  · by_cases hk : k < n
    · simp only [elimPassC, hk, ↓reduceDIte]
      rcases AdjElim.pivotRow U k hk with _ | r
      · exact Comp.meas_pure _
      · exact Comp.meas_bind (prim.meas_elimRowOpC _ _ _ _ _) fun _ =>
          Comp.meas_bind (prim.meas_elimRowOpC _ _ _ _ _) fun _ => Comp.meas_pure _
    · simp only [elimPassC, hk, ↓reduceDIte]; exact Comp.meas_pure _

/-- One entry of the readout: `ε N v / (ε D)` by `mul` and `divmod` (§2.1), `ε = ±1` the sign of
the pivot permutation (multiplications by a sign and the zero test before `divmod` are not
charged). -/
@[glue_allow HMul.hMul@Int rSign]
noncomputable def adjReadEntryC (N : ℕ) (ε D v : ℤ) : Comp ℤ :=
  if h : ε * D = 0 then Comp.pure 0 else
  (prim.mul N v).run >>=ᶜ fun p => (prim.divmod (ε * p) (ε * D) h).run >>=ᶜ fun qr =>
    Comp.pure qr.1

theorem out_adjReadEntryC (N : ℕ) (ε D v : ℤ) (ω : ℕ → Bool) :
    (prim.adjReadEntryC N ε D v).out ω = some (ε * ((N : ℤ) * v) / (ε * D)) := by
  unfold adjReadEntryC
  split_ifs with h
  · rw [h, Int.ediv_zero]; rfl
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]; rfl

theorem meas_adjReadEntryC (N : ℕ) (ε D v : ℤ) : (prim.adjReadEntryC N ε D v).Meas := by
  unfold adjReadEntryC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

/-- The readout after the passes (`AdjElim.readV`): row `l` of `A_adj` is `ε N V_j / (ε D)`, `j`
the pivot row of column `l` (found by zero tests) and `ε` the sign of the pivot permutation
(comparisons and a product of signs, not charged). -/
@[glue_allow AdjElim.pivSign rSign, glue_allow AdjElim.readRow rTest]
noncomputable def adjReadC {n : ℕ} (N : ℕ) :
    Option (AdjElim.ElimSt n) → Comp (Fin n → Fin n → ℤ)
  | none => Comp.pure fun _ _ => 0
  | some (D, U, V) => Comp.mapC n fun l => match AdjElim.readRow U l with
    | none => Comp.pure fun _ => 0
    | some j => Comp.mapC n fun s => prim.adjReadEntryC N (AdjElim.pivSign U) D (V j s)

theorem out_adjReadC {n : ℕ} (N : ℕ) (s : Option (AdjElim.ElimSt n)) (ω : ℕ → Bool) :
    (prim.adjReadC N s).out ω = some (AdjElim.readV N s) := by
  rcases s with _ | ⟨D, U, V⟩
  · rfl
  · refine Comp.out_mapC _ (fun l ω => ?_) ω
    simp only [AdjElim.readV]
    rcases AdjElim.readRow U l with _ | j
    · rfl
    · exact Comp.out_mapC _ (fun s ω => prim.out_adjReadEntryC _ _ _ _ ω) ω

theorem meas_adjReadC {n : ℕ} (N : ℕ) (s : Option (AdjElim.ElimSt n)) :
    (prim.adjReadC N s).Meas := by
  rcases s with _ | ⟨D, U, V⟩
  · exact Comp.meas_pure _
  · refine Comp.meas_mapC _ fun l => ?_
    rcases AdjElim.readRow U l with _ | j
    · exact Comp.meas_pure _
    · exact Comp.meas_mapC _ fun _ => prim.meas_adjReadEntryC _ _ _ _

/-- "compute `A_adj := N B_lat⁻¹ ∈ ℤ^{(d+1)×(d+1)}` by exact Gaussian elimination" (PDF p. 30):
fraction-free Gauss–Jordan elimination on `[B_lat | I]` (`AdjElim`), `n` passes of §2.1 `mul`,
`add`, `divmod` in an overwrite loop (`Comp.iterate`, its state `(D, U, V)` overwritten at each
pass), then the readout `ε N V_j / (ε D)` by `mul` and `divmod`. Its value is `A_adj`
(`out_aadjC`); its time and space are `Primitives.detB_aadjC` (Sec6/LapSamplerCost.lean). -/
@[glue_allow AdjElim.initSt rMove]
noncomputable def aadjC {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) : Comp (Fin n → Fin n → ℤ) :=
  Comp.iterate prim.elimPassC (List.range n) (some (AdjElim.initSt fun s j => b j s)) >>=ᶜ
    prim.adjReadC N

/-- **The elimination computes `A_adj`**: `aadjC` returns `N adj(B_lat) / det B_lat`
(`AdjElim.readV_elimV`). -/
theorem out_aadjC {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) (ω : ℕ → Bool) :
    (prim.aadjC N b).out ω = some (aadj N b) := by
  unfold aadjC
  rw [Comp.out_bind, Comp.out_iterate_foldl _ (fun k s => AdjElim.passV k s)
    (fun k s ω => prim.out_elimPassC k s ω), Option.bind_some, prim.out_adjReadC]
  have h := AdjElim.readV_elimV N (blat b)
  exact congrArg some h

theorem meas_aadjC {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) : (prim.aadjC N b).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ (prim.meas_elimPassC) _ _) fun _ => prim.meas_adjReadC _ _

/-- One pass of `pow2C`: `p ↦ 2p` by `mul` (§2.1). -/
noncomputable def pow2Pass (_ : Unit) (p : ℤ) : Comp ℤ := (prim.mul 2 p).run

/-- `2ᵏ` by `k` multiplications by `2` (§2.1), as an overwrite loop (`Comp.iterate`) whose state,
the power so far, is overwritten at each pass; the loop counter is not charged. -/
noncomputable def pow2C (k : ℕ) : Comp ℤ := Comp.iterate prim.pow2Pass (List.replicate k ()) 1

theorem out_pow2Pass (u : Unit) (p : ℤ) (ω : ℕ → Bool) :
    (prim.pow2Pass u p).out ω = some (2 * p) := rfl

theorem foldl_mul_two : ∀ (k : ℕ) (s : ℤ),
    (List.replicate k ()).foldl (fun s _ => 2 * s) s = 2 ^ k * s
  | 0, s => by simp
  | k + 1, s => by
    rw [List.replicate_succ, List.foldl_cons, foldl_mul_two k]; ring

theorem out_pow2C : ∀ (k : ℕ) (ω : ℕ → Bool), (prim.pow2C k).out ω = some (2 ^ k) := by
  intro k ω
  rw [pow2C, Comp.out_iterate_foldl _ (fun _ p => 2 * p) prim.out_pow2Pass, foldl_mul_two,
    mul_one]

theorem meas_pow2C : ∀ k : ℕ, (prim.pow2C k).Meas :=
  fun _ => Comp.meas_iterate _ (fun _ _ => DetCost.meas_run _) _ _

theorem ok_pow2C (k : ℕ) : (prim.pow2C k).Ok :=
  ⟨prim.meas_pow2C k, Comp.returns_iterate _ (fun _ _ => (DetCost.ok_run _).2) _ _⟩

/-- `η_{d+1} := ⌈(d+1) 2^{(d+2)/2} G⌉` (PDF p. 30), computed as `⌈√X⌉`, `X = (d+1)² 2^{d+2} G²`
(the paper states no cost for it, so its §2.1 arithmetic is charged at §2.1 cost; the
comparison `X ≤ 1` is not charged). -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def etaC (d G : ℕ) : Comp ℤ :=
  (prim.add d 1).run >>=ᶜ fun d1 => (prim.mul d1 d1).run >>=ᶜ fun a =>
  prim.pow2C (d + 2) >>=ᶜ fun p => (prim.mul a p).run >>=ᶜ fun ap =>
  (prim.mul G G).run >>=ᶜ fun g2 => (prim.mul ap g2).run >>=ᶜ fun X =>
    if X ≤ 1 then Comp.pure X else prim.csqrtC X X.toNat 1 X

theorem out_etaC (d G : ℕ) (ω : ℕ → Bool) : (prim.etaC d G).out ω = some (etaV d G) := by
  simp only [etaC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_pow2C]
  unfold etaV etaX
  split_ifs <;> first | rfl | exact prim.out_csqrtC _ _ _ _ _

theorem meas_etaC (d G : ℕ) : (prim.etaC d G).Meas := by
  refine Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _)
    fun _ => Comp.meas_bind (prim.meas_pow2C _) fun _ => Comp.meas_bind (DetCost.meas_run _)
    fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _)
    fun _ => ?_
  split_ifs
  · exact Comp.meas_pure _
  · exact prim.meas_csqrtC _ _ _ _

end Primitives

/-! ### The standard basis spans `Λ_n` -/

namespace LatDraw

variable {n : ℕ}

section Std

variable (N : ℕ) (m : ℤ) (e : Fin (n + 1) → ℤ)

@[simp] theorem std_zero_zero : stdBasis N e 0 0 = N := by simp [stdBasis]
@[simp] theorem std_zero_succ (t : Fin n) : stdBasis N e 0 t.succ = 0 := by simp [stdBasis]
@[simp] theorem std_succ_zero (t : Fin n) : stdBasis N e t.succ 0 = e t.succ := by
  simp [stdBasis]
@[simp] theorem std_succ_succ (t t' : Fin n) :
    stdBasis N e t.succ t'.succ = if t' = t then 1 else 0 := by
  simp [stdBasis, Fin.succ_inj]

variable (he : ∀ t : Fin n, (N : ℤ) ∣ e t.succ + m ^ ((t : ℕ) + 1))

include he in
theorem std_mem : ∀ j, InLambda (N : ℤ) m (stdBasis N e j) := by
  intro j
  unfold InLambda
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [Fin.sum_univ_succ]; simp
  · rw [Fin.sum_univ_succ]
    simp only [std_succ_zero, Fin.val_zero, pow_zero, mul_one, std_succ_succ, Fin.val_succ,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact he t

include he in
theorem std_span : ∀ h : Fin (n + 1) → ℤ, InLambda (N : ℤ) m h →
    ∃ c : Fin (n + 1) → ℤ, ∀ s, h s = ∑ i, c i * stdBasis N e i s := by
  intro h hh
  unfold InLambda at hh
  rw [Fin.sum_univ_succ] at hh
  -- `N ∣ h₀ − ∑ h_{t+1} e_{t+1}`
  have hd : (N : ℤ) ∣ h 0 - ∑ t : Fin n, h t.succ * e t.succ := by
    have h2 : (N : ℤ) ∣ ∑ t : Fin n, h t.succ * (e t.succ + m ^ ((t : ℕ) + 1)) :=
      Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (he t) _
    have := dvd_sub hh h2
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, mul_add,
      Finset.sum_add_distrib] at this
    rwa [show h 0 + ∑ t : Fin n, h t.succ * m ^ ((t : ℕ) + 1) -
      (∑ t : Fin n, h t.succ * e t.succ + ∑ t : Fin n, h t.succ * m ^ ((t : ℕ) + 1)) =
      h 0 - ∑ t : Fin n, h t.succ * e t.succ by ring] at this
  obtain ⟨q, hq⟩ := hd
  refine ⟨Fin.cons q (fun t => h t.succ), fun s => ?_⟩
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun t' => ?_) s
  · simp only [Fin.cons_zero, std_zero_zero, Fin.cons_succ, std_succ_zero]
    linarith
  · simp only [Fin.cons_zero, std_zero_succ, mul_zero, zero_add, Fin.cons_succ, std_succ_succ,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem std_norm (hN : 1 ≤ N) (he' : ∀ t : Fin n, 0 ≤ e t.succ ∧ e t.succ ≤ N - 1) :
    ∀ j, ∑ i, stdBasis N e j i ^ 2 ≤ (N : ℤ) ^ 2 := by
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [Fin.sum_univ_succ]; simp
  · rw [Fin.sum_univ_succ]
    simp only [std_succ_zero, std_succ_succ, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨h1, h2⟩ := he' t
    nlinarith

end Std

theorem negMod_spec (N m j : ℕ) (hN : 1 ≤ N) :
    0 ≤ negMod N (m ^ j % N) ∧ negMod N (m ^ j % N) ≤ N - 1 ∧
      (N : ℤ) ∣ negMod N (m ^ j % N) + (m : ℤ) ^ j := by
  have hlt : m ^ j % N < N := Nat.mod_lt _ (by omega)
  have hdm : ((m : ℤ) ^ j) = N * ((m ^ j / N : ℕ) : ℤ) + ((m ^ j % N : ℕ) : ℤ) := by
    have := Nat.div_add_mod (m ^ j) N
    exact_mod_cast this.symm
  unfold negMod
  split_ifs with h
  · refine ⟨le_rfl, by omega, ?_⟩
    rw [hdm, h]; simp
  · refine ⟨by omega, by omega, ?_⟩
    rw [hdm]
    exact ⟨1 + (m ^ j / N : ℕ), by ring⟩

end LatDraw

/-! ### The computation, for the parameters of Definition 2.7 -/

namespace Params

variable (prim : Primitives) (P : Params)

open LatDraw Primitives

/-- `c̃₀ = (r_N, 0, …, 0)`. -/
def c0v (r : ℕ) : Fin (P.d + 1) → ℤ := fun s => if (s : ℕ) = 0 then (r : ℤ) else 0

/-- The setup's output: `B_lat`, `A_adj`, `η_{d+1}`. -/
abbrev LatData := (Fin (P.d + 1) → Fin (P.d + 1) → ℤ) × (Fin (P.d + 1) → Fin (P.d + 1) → ℤ) × ℤ

/-- The deterministic setup (PDF p. 30): the standard basis of `Λ_{d+1}`, `(3/4)`-LLL on it,
`A_adj`, and `η_{d+1}`. -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def latSetup (m : ℕ) : Comp (Option (LatData P)) :=
  Comp.mapC (P.d + 1) (prim.entC P.N m) >>=ᶜ fun e =>
  prim.lllC P.N e >>=ᶜ fun bo => match bo with
  | none => Comp.pure none
  | some b => prim.aadjC P.N b >>=ᶜ fun A => prim.etaC P.d P.G >>=ᶜ fun η =>
      Comp.pure (some (b, A, η))

/-- Its value. -/
noncomputable def latSetupV (m : ℕ) : Option (LatData P) :=
  match prim.lllV P.N (fun j : Fin (P.d + 1) => entV P.N m j) with
  | none => none
  | some b => some (b, aadj P.N b, etaV P.d P.G)

/-- The half-widths `Rᵢ + η` and sizes `2(Rᵢ + η) + 1` of `B_R⁺`, by `add` and `mul`. -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def latBounds (R : Fin (P.d + 1) → ℕ) (η : ℤ) : Comp (Fin (P.d + 1) → ℤ × ℕ) :=
  Comp.mapC (P.d + 1) fun i => (prim.add (R i) η).run >>=ᶜ fun h => (prim.mul 2 h).run >>=ᶜ
    fun t => (prim.add t 1).run >>=ᶜ fun K => Comp.pure (h, K.toNat)

/-- Their value. -/
def latBoundsV (R : Fin (P.d + 1) → ℕ) (η : ℤ) : Fin (P.d + 1) → ℤ × ℕ :=
  fun i => ((R i : ℤ) + η, (2 * ((R i : ℤ) + η) + 1).toNat)

/-- The value of the acceptance test `c̃ ∈ B_R` (computed, uncharged, by `propDetC`). -/
def latRes (R : Fin (P.d + 1) → ℕ) (c : Fin (P.d + 1) → ℤ) : Option (Option (Fin (P.d + 1) → ℤ)) :=
  if ∀ s, |c s| ≤ R s then some (some c) else some none

/-- **One proposal** (PDF p. 30): "Draw `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)`, compute `y := A_adj(x − c̃₀)`,
`k_j := ⌊(2y_j + N)/(2N)⌋` …, and `c̃ := c̃₀ + B_lat k ∈ L̃_N` …, accepting iff `c̃ ∈ B_R`." -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def latProp (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : Comp (Option (Option (Fin (P.d + 1) → ℤ))) :=
  prim.drawVec P.Tel (P.d + 1) (fun i => (hK i).2) >>=ᶜ fun o => match o with
  | none => Comp.pure none
  | some u => prim.propDetC P.N b A (c0v P r) (fun i => (hK i).1) R u

/-- **The lattice-point sampler of Lemma 4.2(2)** given the radii `R` (PDF p. 30), with its
rejection loop capped at `⌈10(L̂₁+1)²⌉` proposals and each coordinate draw at `⌈10(L̂₁+1)²⌉`
attempts (PDF p. 29). Inputs: `m = m_N`, `r = r_N`. -/
noncomputable def latDraw (m r : ℕ)
    (R : Fin (P.d + 1) → ℕ) : Comp (Option (Fin (P.d + 1) → ℤ)) :=
  latSetup prim P m >>=ᶜ fun st => match st with
  | none => Comp.pure none
  | some (b, A, η) => latBounds prim P R η >>=ᶜ fun hK =>
      Comp.capLoop P.Tel (latProp prim P hK b A r R)

/-! #### Values, measurability, returning a value -/

theorem out_latSetup (m : ℕ) (ω : ℕ → Bool) :
    (latSetup prim P m).out ω = some (latSetupV prim P m) := by
  simp only [latSetup, Comp.out_bind]
  rw [Comp.out_mapC _ (f := prim.entC P.N m) (v := fun j => entV P.N m j)
    (fun j ω => prim.out_entC _ _ j ω), Option.bind_some, prim.out_lllC, Option.bind_some]
  unfold latSetupV
  rcases prim.lllV P.N (fun j : Fin (P.d + 1) => entV P.N m j) with _ | b
  · rfl
  · simp only [Comp.out_bind, prim.out_aadjC, prim.out_etaC, Option.bind_some]
    rfl

theorem meas_latSetup (m : ℕ) : (latSetup prim P m).Meas := by
  refine Comp.meas_bind (Comp.meas_mapC _ fun _ => prim.meas_entC _ _ _) fun _ =>
    Comp.meas_bind (prim.meas_lllC _ _) fun bo => ?_
  rcases bo with _ | b
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (prim.meas_aadjC _ _) fun _ =>
      Comp.meas_bind (prim.meas_etaC _ _) fun _ => Comp.meas_pure _

theorem out_latBounds (R : Fin (P.d + 1) → ℕ) (η : ℤ) (ω : ℕ → Bool) :
    (latBounds prim P R η).out ω = some (latBoundsV P R η) := by
  refine Comp.out_mapC _ (fun i ω => ?_) ω
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, latBoundsV]
  rfl

theorem meas_latBounds (R : Fin (P.d + 1) → ℕ) (η : ℤ) : (latBounds prim P R η).Meas :=
  Comp.meas_mapC _ fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_pure _

theorem meas_latProp (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : (latProp prim P hK b A r R).Meas := by
  refine Comp.meas_bind (prim.meas_drawVec _ _ _) fun o => ?_
  rcases o with _ | u
  · exact Comp.meas_pure _
  · exact prim.meas_propDetC _ _ _ _ _ _ _

theorem returns_latProp (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : (latProp prim P hK b A r R).Returns := by
  refine Comp.returns_bind (prim.returns_drawVec _ _ _) fun o => ?_
  rcases o with _ | u
  · exact fun _ => rfl
  · exact Comp.returns_of_out (prim.out_propDetC _ _ _ _ _ _ _)

theorem meas_latDraw (m r : ℕ)
    (R : Fin (P.d + 1) → ℕ) : (latDraw prim P m r R).Meas := by
  refine Comp.meas_bind (meas_latSetup prim P m) fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (meas_latBounds prim P R η) fun _ =>
      Comp.meas_capLoop (meas_latProp prim P _ _ _ _ _) _

/-- **The sampler returns a value on every coin sequence** (Lemma 4.2(2): "Capping its inner LLL-box
rejection loop … runs in deterministic `(ln N)^{O(1)}` time", PDF p. 29). -/
theorem returns_latDraw (m r : ℕ)
    (R : Fin (P.d + 1) → ℕ) : (latDraw prim P m r R).Returns := by
  refine Comp.returns_bind (Comp.returns_of_out (out_latSetup prim P m)) fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact fun _ => rfl
  · exact Comp.returns_bind (Comp.returns_of_out (out_latBounds prim P R η)) fun _ =>
      Comp.returns_capLoop (returns_latProp prim P _ _ _ _ _) _

end Params

/-! ### The lattice facts the proof uses -/

namespace LatDraw

variable {n : ℕ}

/-- What the setup provides (PDF p. 30): `B_lat` is a basis of `Λ_n` (`mem`, `span`), `A_adj B_lat
= B_lat A_adj = N · 1`, and `sup_{z ∈ P_n} ‖z‖_∞ ≤ η` (Proposition 2.2(1)). -/
structure LatGood (N : ℕ) (m : ℤ) (b A : Fin n → Fin n → ℤ) (η : ℤ) : Prop where
  mem : ∀ j, InLambda (N : ℤ) m (b j)
  span : ∀ h : Fin n → ℤ, InLambda (N : ℤ) m h → ∃ e : Fin n → ℤ, ∀ s, h s = ∑ j, e j * b j s
  left : LeftInv N b A
  right : RightInv N b A
  eta : ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
    |∑ j, θ j * (b j s : ℝ)| ≤ η

instance (N : ℕ) (m r : ℤ) : DecidablePred (InCoset (n := n) N m r) :=
  fun c => by unfold InCoset; infer_instance

/-- `L_{n,N}(r) ∩ B_R`. -/
def lnr (N : ℕ) (m r : ℤ) (R : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i => Finset.Icc (-(R i : ℤ)) (R i)).filter (InCoset N m r)

theorem mem_lnr {N : ℕ} {m r : ℤ} {R : Fin n → ℕ} {c : Fin n → ℤ} :
    c ∈ lnr N m r R ↔ InCoset N m r c ∧ ∀ s, |c s| ≤ R s := by
  simp only [lnr, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  tauto

section Count

variable {N : ℕ} {m r : ℤ} {b A : Fin n → Fin n → ℤ} {η : ℤ} {c0 : Fin n → ℤ}
  (hg : LatGood N m b A η) (hN : 0 < N) (hn : 0 < n) (hc0 : InCoset N m r c0)
  (R : Fin n → ℕ)

/-- The half-widths `h_i = Rᵢ + η`. -/
def hw (R : Fin n → ℕ) (η : ℤ) : Fin n → ℤ := fun i => (R i : ℤ) + η

/-- The sizes `Kᵢ = 2(Rᵢ + η) + 1`. -/
def kw (R : Fin n → ℕ) (η : ℤ) : Fin n → ℕ := fun i => (2 * ((R i : ℤ) + η) + 1).toNat

include hg hN hn hc0 in
/-- **Every `c̃ ∈ L̃_N ∩ B_R` is the output of exactly `N` proposals** (PDF p. 30: "Every
`c̃ ∈ L̃_N ∩ B_R` satisfies `c̃ + P_{d+1} ⊆ B_R⁺` and `|(c̃ + P_{d+1}) ∩ ℤ^{d+1}| = N`"). -/
theorem acc_card {c : Fin n → ℤ} (hc : c ∈ lnr N m r R) :
    ((Primitives.ubox (kw R η)).filter fun u =>
      cv N b A c0 (Primitives.xOf (hw R η) u) = c).card = N := by
  obtain ⟨hcc, hcR⟩ := mem_lnr.1 hc
  refine fiber_card N m r b A c0 hn hN hg.left hg.mem hg.span hc0 _ _ ?_ c hcc ?_
  · intro u u' h
    funext s
    have := congrFun h s
    simp only [Primitives.xOf] at this
    omega
  · intro x hx
    obtain ⟨θ, hθ, hxθ⟩ := sub_cv N b A c0 hN hg.right x
    refine ⟨fun s => (x s + hw R η s).toNat, ?_, ?_⟩
    · simp only [Primitives.ubox, Fintype.mem_piFinset, Finset.mem_range, kw, hw]
      intro s
      have h1 := hg.eta θ hθ s
      rw [← hxθ s, hx] at h1
      have h1' : |x s - c s| ≤ η := by exact_mod_cast h1
      have := abs_le.1 h1'
      have := abs_le.1 (hcR s)
      omega
    · funext s
      have h1 := hg.eta θ hθ s
      rw [← hxθ s, hx] at h1
      have h1' : |x s - c s| ≤ η := by exact_mod_cast h1
      have := abs_le.1 h1'
      have := abs_le.1 (hcR s)
      simp only [Primitives.xOf, hw]
      omega

include hg hN hn hc0 in
/-- The proposals that are rejected: `|ℤⁿ ∩ B_R⁺| − N |L̃_N ∩ B_R|` of them. -/
theorem rej_card :
    ((Primitives.ubox (kw R η)).filter fun u =>
      ¬ ∀ s, |cv N b A c0 (Primitives.xOf (hw R η) u) s| ≤ R s).card + N * (lnr N m r R).card =
      (Primitives.ubox (kw R η)).card := by
  set U := Primitives.ubox (kw R η)
  set f := fun u => cv N b A c0 (Primitives.xOf (hw R η) u)
  have hacc : (U.filter fun u => ∀ s, |f u s| ≤ R s).card = N * (lnr N m r R).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := lnr N m r R)]
    · rw [Finset.sum_congr rfl fun c hc => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.filter_filter]
      have : ∀ u, ((∀ s, |f u s| ≤ R s) ∧ f u = c) ↔ f u = c := fun u =>
        ⟨fun h => h.2, fun h => ⟨h ▸ (mem_lnr.1 hc).2, h⟩⟩
      rw [Finset.filter_congr fun u _ => this u]
      exact acc_card hg hN hn hc0 R hc
    · intro u hu
      exact mem_lnr.2 ⟨cv_inCoset N m r b A c0 hg.mem hc0 _, (Finset.mem_filter.1 hu).2⟩
  rw [← hacc, add_comm]
  exact Finset.card_filter_add_card_filter_not _

end Count

/-- **The branch of `lllC` is always taken in `latSetup`**: for `2 ≤ N` and `m < N`, the basis
entries `entV N m` (the values of `entC`) satisfy `LLLOk`, so the `else` branch of `lllC`
(`Comp.pure none`) is never reached there. The standard basis is in `Λ_{n+1}` and spans it
(`std_mem`, `std_span`), so it is independent (`lattice_basis_ind`), and its columns have norm
`≤ N` (`std_norm`). -/
theorem lllOk_entV {n N m : ℕ} (hN : 2 ≤ N) (hm : m < N) :
    Primitives.LLLOk N (fun j : Fin (n + 1) => Primitives.entV N m j) := by
  set e : Fin (n + 1) → ℤ := fun j => Primitives.entV N m j with he_def
  have hesucc : ∀ t : Fin n, e t.succ = negMod N (m ^ ((t : ℕ) + 1) % N) := by
    intro t
    simp only [he_def, Primitives.entV, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_left ⟨hN, hm⟩]
  have he : ∀ t : Fin n, (N : ℤ) ∣ e t.succ + (m : ℤ) ^ ((t : ℕ) + 1) := fun t => by
    rw [hesucc]; exact (negMod_spec N m _ (by omega)).2.2
  have he' : ∀ t : Fin n, 0 ≤ e t.succ ∧ e t.succ ≤ N - 1 := fun t => by
    rw [hesucc]; exact ⟨(negMod_spec N m _ (by omega)).1, (negMod_spec N m _ (by omega)).2.1⟩
  have hNz : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ⟨by omega, hN, lattice_basis_ind (n := n + 1) (N : ℤ) m hNz (by omega) _
    (std_mem N (m : ℤ) e he) (std_span N (m : ℤ) e he), std_norm N e (by omega) he'⟩

end LatDraw

namespace Params

variable (prim : Primitives) (P : Params)

open LatDraw Primitives Real

/-! #### The setup is correct -/

/-- **The setup returns a `(3/4)`-LLL-reduced basis of `Λ_{d+1}`, `A_adj = N B_lat⁻¹`, and
`η_{d+1}` bounding `P_{d+1}`** (PDF p. 30, by Proposition 2.2(1) "since `g₁ᵈ ≥ Gᵈ > N/2`"). -/
theorem latSetupV_good {g₀ g₁ m : ℕ} (hN3 : 3 ≤ P.N) (hG : 2 ≤ P.G) (hd : 1 ≤ P.d)
    (hg0 : P.G ≤ g₀ ∧ g₀ ≤ 2 * P.G) (hg1 : P.G ≤ g₁ ∧ g₁ ≤ 2 * P.G) (hcop : Nat.Coprime g₀ g₁)
    (hm : (P.N : ℤ) ∣ (g₁ : ℤ) * m - g₀) (hmN : m < P.N) (hbig : P.N < 2 * g₁ ^ P.d) :
    ∃ b, latSetupV prim P m = some (b, aadj P.N b, etaV P.d P.G) ∧
      LatGood P.N m b (aadj P.N b) (etaV P.d P.G) := by
  have hN0 : 0 < P.N := by omega
  have hNz : (0 : ℤ) < P.N := by exact_mod_cast hN0
  set e : Fin (P.d + 1) → ℤ := fun j => entV P.N m j with he_def
  have hesucc : ∀ t : Fin P.d, e t.succ = negMod P.N (m ^ ((t : ℕ) + 1) % P.N) := by
    intro t
    simp only [he_def, entV, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, hmN⟩]
  have he : ∀ t : Fin P.d, (P.N : ℤ) ∣ e t.succ + (m : ℤ) ^ ((t : ℕ) + 1) := fun t => by
    rw [hesucc]; exact (negMod_spec P.N m _ (by omega)).2.2
  have he' : ∀ t : Fin P.d, 0 ≤ e t.succ ∧ e t.succ ≤ P.N - 1 := fun t => by
    rw [hesucc]; exact ⟨(negMod_spec P.N m _ (by omega)).1, (negMod_spec P.N m _ (by omega)).2.1⟩
  have hmemw := std_mem P.N (m : ℤ) e he
  have hspanw := std_span P.N (m : ℤ) e he
  have hindw := lattice_basis_ind (n := P.d + 1) (P.N : ℤ) m hNz (by omega) _ hmemw hspanw
  have hok : LLLOk P.N e := ⟨by omega, by omega, hindw, std_norm P.N e (by omega) he'⟩
  set L := prim.lll (P.d + 1) hok.1 (stdBasis P.N e) hok.2.2.1 P.N hok.2.1 hok.2.2.2
  have hV : prim.lllV P.N e = some L.val := by unfold lllV; rw [dite_eq_left hok]
  obtain ⟨hspanEq, hred, -⟩ := L.spec
  set b := L.val
  have hle : Submodule.span ℤ (Set.range (stdBasis P.N e)) ≤
      LinearMap.ker (polyFormLin (n := P.d + 1) (P.N : ℤ) (m : ℤ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (mem_ker_polyFormLin _ _ hNz _).2 (hmemw j)
  have hmem : ∀ j, InLambda (P.N : ℤ) (m : ℤ) (b j) := fun j =>
    (mem_ker_polyFormLin _ _ hNz _).1 (hle (hspanEq ▸ Submodule.subset_span ⟨j, rfl⟩))
  have hspan : ∀ h : Fin (P.d + 1) → ℤ, InLambda (P.N : ℤ) (m : ℤ) h →
      ∃ c : Fin (P.d + 1) → ℤ, ∀ s, h s = ∑ i, c i * b i s := by
    intro h hh
    obtain ⟨c, hc⟩ := hspanw h hh
    have hmem' : h ∈ Submodule.span ℤ (Set.range (stdBasis P.N e)) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, funext fun s => by rw [hc s]; simp [Finset.sum_apply]⟩
    rw [← hspanEq, Submodule.mem_span_range_iff_exists_fun] at hmem'
    obtain ⟨c', hc'⟩ := hmem'
    exact ⟨c', fun s => by rw [← hc']; simp [Finset.sum_apply]⟩
  have hind := lattice_basis_ind (n := P.d + 1) (P.N : ℤ) m hNz (by omega) b hmem hspan
  have hdet := lambda_det (n := P.d + 1) (P.N : ℤ) m hNz (by omega) b hmem hspan hind
  have hdet' : |(blat b).det| = P.N := by
    rw [show blat b = (Matrix.of b).transpose by ext s j; rfl, Matrix.det_transpose, hdet]
  obtain ⟨hL, hR⟩ := aadj_inv P.N b hN0 hdet'
  have hli := real_li_of_lattice_basis (n := P.d + 1) (P.N : ℤ) m hNz (by omega) b hmem hspan hind
  -- Proposition 2.2(1) (`g₁^d ≥ G^d > N/2`, PDF p. 30)
  have hpar := ((prop_2_2_1 (n := P.d + 1) (P.N : ℤ) (P.G : ℤ) g₀ g₁ m (by omega) hNz
    (by exact_mod_cast (show 1 ≤ P.G by omega))
    ⟨by exact_mod_cast (show 1 ≤ g₀ by omega), by exact_mod_cast hg0.2⟩
    ⟨by exact_mod_cast (show 1 ≤ g₁ by omega), by exact_mod_cast hg1.2⟩
    (Nat.isCoprime_iff_coprime.2 hcop) hm
    (by rw [Nat.add_sub_cancel]; exact_mod_cast hbig)).2.2 b hmem hspan hli hred).2.2
  refine ⟨b, ?_, ⟨hmem, hspan, hL, hR, fun θ hθ s => ?_⟩⟩
  · unfold latSetupV; rw [← he_def, hV]
  · refine (hpar.2 θ hθ s).trans ?_
    rw [etaV_eq]
    push_cast
    exact Nat.le_ceil _

/-! #### The law of one proposal -/

open Classical in
theorem outProb_latProp (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) (hK1 : ∀ i, 1 ≤ (hK i).2) (hT : 1 ≤ P.Tel)
    (Q : Option (Option (Fin (P.d + 1) → ℤ)) → Prop) :
    (latProp prim P hK b A r R).outProb Q =
      (if Q none then 1 else 0) * prim.fVec P.Tel (P.d + 1) (fun i => (hK i).2) +
      ∑ u ∈ ubox (fun i => (hK i).2),
        (if Q (latRes P R (cv P.N b A (c0v P r) (xOf (fun i => (hK i).1) u))) then 1 else 0) *
          ∏ i, prim.qU (hK i).2 P.Tel := by
  unfold latProp
  rw [Comp.outProb_bind_out (prim.meas_drawVec _ _ _) (fun o => by
      rcases o with _ | u
      · exact Comp.meas_pure _
      · exact prim.meas_propDetC _ _ _ _ _ _ _),
    prim.lintegral_drawVec _ hT _ _ hK1]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Comp.outProb_of_out (prim.out_propDetC _ _ _ _ _ _ _)]
  rfl

/-! #### Large-`N` facts (Lemma 2.8, Definition 6.1's caps) -/

/-- The facts about the parameters that the lattice step uses, for `N ≥ N₀`. -/
structure LatLarge : Prop where
  N3 : 3 ≤ P.N
  G2 : 2 ≤ P.G
  d1 : 1 ≤ P.d
  NG : P.N < P.G ^ (P.d - P.J - 4)
  T1 : 1 ≤ P.Tel
  Tlo : 10 * (log P.N) ^ 2 ≤ (P.Tel : ℝ)
  Thi : (P.Tel : ℝ) ≤ 11 * (log P.N) ^ 2
  dlog : (P.d : ℝ) + 1 ≤ log P.N
  logN : 10 ^ 4 ≤ log (P.N : ℝ)
  lam : 10 ^ 8 ≤ Lambda23 (P.N : ℝ)
  slack : (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
    L23 P.N 3.01
  wcut : L23 P.N 3.01 ≤ P.Wcut / L23 P.N 3.9

variable {P} in
theorem latLarge (hP : P.Spec) (hL : LargeN P.N) : LatLarge P := by
  obtain ⟨hm, -, hlogN, hmU⟩ := Params.m_facts hP hL
  obtain ⟨hG1, -, hG0⟩ := Params.G_log hP hL
  obtain ⟨-, hd⟩ := Params.d_near hP hL
  have hl := hL.logN
  have hU := hL.U
  have h1 : (1 : ℝ) ≤ log P.N := by linarith
  refine ⟨?_, ?_, ?_, Params.N_lt_G_pow hP hL, one_le_Tel hP h1, Tel_ge hP h1, ?_, ?_, hl, hm,
    Params.lll_slack hP hL, ?_⟩
  · by_contra h
    have hN2 : (P.N : ℝ) ≤ 2 := by exact_mod_cast (show P.N ≤ 2 by omega)
    rcases Nat.eq_zero_or_pos P.N with h0 | h0
    · rw [h0] at hl; norm_num at hl
    · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < P.N by exact_mod_cast h0)]
  · have : (1 : ℝ) ≤ log P.G := by linarith
    have h2 : (2 : ℝ) ≤ P.G := by
      calc (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
        _ ≤ exp (log P.G) := exp_le_exp.2 this
        _ = P.G := exp_log hG0
    exact_mod_cast h2
  · exact le_trans (by norm_num) (Params.d_r0_Q0_bounds_of_Ups_ge hP (le_trans
      (by norm_num) hU) hL.pow).1
  · have herr := abs_le.1 hP.L1h_err
    have h25 : (2⁻¹ : ℝ) ^ 25 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * ((P.L1h : ℝ) + 1) ^ 2 by positivity)
    have hL1 : (P.L1h : ℝ) + 1 ≤ log P.N + 2 := by linarith [herr.2]
    have hL0 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith [herr.1]
    have hsq := pow_le_pow_left₀ hL0 hL1 2
    unfold Tel
    nlinarith
  · have : Ups (P.N : ℝ) ≤ log P.N := by
      rw [hlogN]; nlinarith
    linarith
  · rw [le_div_iff₀ (show 0 < L23 (P.N : ℝ) 3.9 from exp_pos _), L23_mul]
    exact le_trans (exp_le_exp.2 (by nlinarith)) (Params.Wcut_bounds hP hL).1

end Params

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- `L̃_N ∩ B_R`. -/
noncomputable def LNR (R : Fin (C.d + 1) → ℕ) : Finset C.Vec :=
  (Fintype.piFinset fun i => Finset.Icc (-(R i : ℤ)) (R i)).filter C.InLN

open Classical in
theorem LNR_eq (R : Fin (C.d + 1) → ℕ) :
    C.LNR R = LatDraw.lnr C.N (C.mN : ℤ) (C.rN : ℤ) R := by
  unfold LNR LatDraw.lnr
  exact Finset.filter_congr fun c _ => (C.InLN_iff_dvd c).trans Iff.rfl

theorem mem_LNR {R : Fin (C.d + 1) → ℕ} {c : C.Vec} :
    c ∈ C.LNR R ↔ C.InLN c ∧ ∀ s, |c s| ≤ R s := by
  rw [LNR_eq, LatDraw.mem_lnr, C.InLN_iff_dvd]; rfl

end PolyCtx

namespace Params

variable (prim : Primitives)

open LatDraw Primitives Real

section Ctx

variable (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hB : BaseHyp C.P C.g₀ C.g₁)

include hP hL hB in
theorem lat_big : C.P.N < 2 * C.g₁ ^ C.P.d := by
  have hl := latLarge hP hL
  obtain ⟨-, -, -, hG1, -, -, -⟩ := hB
  have h1 : C.P.G ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ (C.P.d - C.P.J - 4) :=
    Nat.pow_le_pow_left hG1 _
  have h2 : C.g₁ ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ C.P.d :=
    Nat.pow_le_pow_right (by have := hl.G2; omega) (by omega)
  calc C.P.N < C.P.G ^ (C.P.d - C.P.J - 4) := hl.NG
    _ ≤ C.g₁ ^ C.P.d := h1.trans h2
    _ ≤ 2 * C.g₁ ^ C.P.d := Nat.le_mul_of_pos_left _ (by norm_num)

include hP hL hB in
theorem lat_setup : ∃ b, latSetupV prim C.P C.mN = some (b, aadj C.N b, etaV C.d C.P.G) ∧
    LatGood C.N C.mN b (aadj C.N b) (etaV C.d C.P.G) := by
  have hl := latLarge hP hL
  obtain ⟨-, hG0, hG0', hG1, hG1', hcop, hcopN⟩ := hB
  have hN0 : C.N ≠ 0 := by have := hl.N3; show C.P.N ≠ 0; omega
  have hc1 : Nat.Coprime C.g₁ C.N := Nat.Coprime.coprime_mul_left hcopN
  have hbig : C.P.N < 2 * C.g₁ ^ C.P.d := by
    have h1 : C.P.G ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ (C.P.d - C.P.J - 4) :=
      Nat.pow_le_pow_left hG1 _
    have h2 : C.g₁ ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ C.P.d :=
      Nat.pow_le_pow_right (by have := hl.G2; omega) (by omega)
    calc C.P.N < C.P.G ^ (C.P.d - C.P.J - 4) := hl.NG
      _ ≤ C.g₁ ^ C.P.d := h1.trans h2
      _ ≤ 2 * C.g₁ ^ C.P.d := Nat.le_mul_of_pos_left _ (by norm_num)
  have hmN : C.mN < C.N := by
    have : NeZero C.N := ⟨hN0⟩
    exact ZMod.val_lt _
  exact latSetupV_good prim C.P hl.N3 hl.G2 hl.d1 ⟨hG0, hG0'⟩ ⟨hG1, hG1'⟩ hcop
    (C.dvd_g1_mN_sub hN0 hc1) hmN hbig

theorem c0_coset : InCoset C.N (C.mN : ℤ) (C.rN : ℤ) (c0v C.P C.rN) := by
  unfold InCoset c0v
  rw [Fin.sum_univ_succ]
  simp

/-- The lattice sampler reduces to the capped loop on its setup's values. -/
theorem latDraw_outProb {b A : Fin (C.d + 1) → Fin (C.d + 1) → ℤ} {η : ℤ}
    (hs : latSetupV prim C.P C.mN = some (b, A, η)) (R : Fin (C.d + 1) → ℕ)
    (Q : Option C.Vec → Prop) :
    (latDraw prim C.P C.mN C.rN R).outProb Q =
      (Comp.capLoop C.P.Tel (latProp prim C.P (latBoundsV C.P R η) b A C.rN R)).outProb Q := by
  unfold latDraw
  rw [Comp.outProb_det_bind (meas_latSetup prim C.P _) (out_latSetup prim C.P _) (fun st => by
      rcases st with _ | ⟨b, A, η⟩
      · exact Comp.meas_pure _
      · exact Comp.meas_bind (meas_latBounds prim C.P R η) fun _ =>
          Comp.meas_capLoop (meas_latProp prim C.P _ _ _ _ _) _), hs]
  exact Comp.outProb_det_bind (meas_latBounds prim C.P R η) (out_latBounds prim C.P R η)
    (fun _ => Comp.meas_capLoop (meas_latProp prim C.P _ _ _ _ _) _) Q

theorem kw_pos (R : Fin (C.d + 1) → ℕ) {η : ℤ} (hη : 0 ≤ η) :
    ∀ i, 1 ≤ (latBoundsV C.P R η i).2 := by
  intro i; simp only [latBoundsV]; omega

theorem latRes_eq (R : Fin (C.d + 1) → ℕ) (x c : C.Vec) :
    latRes C.P R x = some (some c) ↔ x = c ∧ ∀ s, |c s| ≤ R s := by
  unfold latRes
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun h' => ⟨h', h' ▸ h⟩, fun h' => h'.1⟩
  · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_and]
    rintro rfl; exact h

theorem etaV_nonneg (d G : ℕ) : 0 ≤ etaV d G := by rw [etaV_eq]; positivity

include hP hL hB in
/-- **Given acceptance, the output is exactly `Unif(L̃_N ∩ B_R)`** (PDF p. 30: "so accepted
samples follow `Unif(L̃_N ∩ B_R)` exactly"): every `c̃ ∈ L̃_N ∩ B_R` has the same probability
`κ`, every other vector probability `0`. -/
theorem latDraw_some (R : Fin (C.d + 1) → ℕ) :
    ∃ κ : ℝ≥0∞, (∀ c : C.Vec, C.InLN c → (∀ s, |c s| ≤ R s) →
        (latDraw prim C.P C.mN C.rN R).outProb (· = some c) = κ) ∧
      ∀ c : C.Vec, ¬ (C.InLN c ∧ ∀ s, |c s| ≤ R s) →
        (latDraw prim C.P C.mN C.rN R).outProb (· = some c) = 0 := by
  classical
  have hl := latLarge hP hL
  obtain ⟨b, hs, hg⟩ := lat_setup prim C hP hL hB
  have hη := etaV_nonneg C.d C.P.G
  set hK := latBoundsV C.P R (etaV C.d C.P.G)
  set Qn := ∏ i, prim.qU (hK i).2 C.P.Tel
  set rr := (latProp prim C.P hK b (aadj C.N b) C.rN R).outProb (· = some none)
  have hN0 : 0 < C.N := by have := hl.N3; show 0 < C.P.N; omega
  have hacc : ∀ c : C.Vec, (latProp prim C.P hK b (aadj C.N b) C.rN R).outProb
      (· = some (some c)) = (if c ∈ C.LNR R then (C.N : ℝ≥0∞) else 0) * Qn := by
    intro c
    rw [outProb_latProp prim C.P _ _ _ _ _ (kw_pos C R hη) hl.T1]
    simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
    simp only [latRes_eq]
    rw [← Finset.sum_mul, Finset.sum_boole]
    congr 1
    by_cases hc : c ∈ C.LNR R
    · rw [ite_eq_left hc]
      have hc' : c ∈ lnr C.N (C.mN : ℤ) (C.rN : ℤ) R := by rwa [← C.LNR_eq]
      rw [Finset.filter_congr (q := fun u => cv C.N b (aadj C.N b) (c0v C.P C.rN)
          (xOf (hw R (etaV C.d C.P.G)) u) = c) fun u _ =>
        ⟨fun h => h.1, fun h => ⟨h, (mem_lnr.1 hc').2⟩⟩]
      exact_mod_cast acc_card hg hN0 (by omega) (c0_coset C) R hc'
    · rw [ite_eq_right hc]
      simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro u - ⟨hu, hR⟩
      apply hc
      rw [C.LNR_eq, mem_lnr]
      exact ⟨hu ▸ cv_inCoset C.N _ _ b _ _ hg.mem (c0_coset C) _, hR⟩
  refine ⟨C.N * Qn * ∑ k ∈ Finset.range C.P.Tel, rr ^ k, fun c hc hR => ?_, fun c hc => ?_⟩
  · rw [latDraw_outProb prim C hs, Comp.capLoop_some _ (meas_latProp prim C.P _ _ _ _ _), hacc,
      ite_eq_left (C.mem_LNR.2 ⟨hc, hR⟩)]
  · rw [latDraw_outProb prim C hs, Comp.capLoop_some _ (meas_latProp prim C.P _ _ _ _ _), hacc,
      ite_eq_right (fun h => hc (C.mem_LNR.1 h))]
    simp

end Ctx

/-! #### Lemma 2.8(2) in the form the count uses -/

section Slack

variable {P}

theorem LatLarge.Lc_le (hl : LatLarge P) : L23 P.N (-3.8) ≤ 1 / 11 := by
  have h1 : L23 (P.N : ℝ) (-3.8) ≤ exp (-10) := exp_le_exp.2 (by nlinarith [hl.lam])
  have h2 : (11 : ℝ) ≤ exp 10 := by linarith [add_one_le_exp (10 : ℝ)]
  rw [exp_neg] at h1
  calc L23 (P.N : ℝ) (-3.8) ≤ (exp 10)⁻¹ := h1
    _ ≤ 1 / 11 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2

theorem LatLarge.Lc_pos (_hl : LatLarge P) : 0 < L23 P.N (-3.8) := exp_pos _

/-- `16 (d+1) ⌈(d+1) 2^{(d+3)/2} G⌉ ≤ L_N(2/3, 3.01) ≤ W_cut / L_N(2/3, 3.9)` (Lemma 2.8(2)),
read as `(d+1)⌈(d+1) 2^{(d+3)/2} G⌉ ≤ W_cut L_N(2/3, −3.8) / 16`. -/
theorem LatLarge.slack_le_Wcut (hl : LatLarge P) :
    ((P.d : ℝ) + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ ≤
      P.Wcut * L23 P.N (-3.8) / 16 := by
  have h1 := hl.slack
  have h2 := hl.wcut
  have h3 : (P.Wcut : ℝ) / L23 P.N 3.9 = P.Wcut * L23 P.N (-3.9) := by
    rw [div_eq_mul_inv]; congr 1
    rw [L23, L23, ← Real.exp_neg]; ring_nf
  have h4 : L23 (P.N : ℝ) (-3.9) ≤ L23 P.N (-3.8) := exp_le_exp.2 (by nlinarith [hl.lam])
  have hW : (0 : ℝ) ≤ P.Wcut := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h4 hW]

theorem LatLarge.Wcut_ge (hl : LatLarge P) : (1 : ℝ) ≤ P.Wcut := by
  have h2 := hl.wcut
  have ha : (1 : ℝ) ≤ L23 P.N 3.01 := one_le_exp (by nlinarith [hl.lam])
  have hb : (1 : ℝ) ≤ L23 P.N 3.9 := one_le_exp (by nlinarith [hl.lam])
  rw [le_div_iff₀ (by linarith)] at h2
  nlinarith

/-- `(d+1) 2^{(d+2)/2} G ≤ ⌈(d+1) 2^{(d+3)/2} G⌉` and `η_{d+1}` too. -/
theorem eta_le_slack (d G : ℕ) :
    ((d + 1 : ℕ) : ℝ) * 2 ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) * G ≤
      ⌈((d + 1 : ℝ) * 2 ^ (((d : ℝ) + 3) / 2) * G)⌉₊ ∧
    (etaV d G : ℝ) ≤ ⌈((d + 1 : ℝ) * 2 ^ (((d : ℝ) + 3) / 2) * G)⌉₊ := by
  have hle : ((d + 1 : ℕ) : ℝ) * 2 ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) * G ≤
      (d + 1 : ℝ) * 2 ^ (((d : ℝ) + 3) / 2) * G := by
    have hexp : (2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) + 1) / 2) ≤ 2 ^ (((d : ℝ) + 3) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hc] at hexp ⊢
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
      (by positivity)
  refine ⟨hle.trans (Nat.le_ceil _), ?_⟩
  rw [etaV_eq]
  push_cast
  exact_mod_cast Nat.ceil_mono hle

end Slack

/-- Proposition 2.2(2) with `W_min` replaced by a lower bound `W₀`. -/
theorem boxCoset_card_bounds_of_width_ge (N G g₀ g₁ m : ℤ) (d₀ : ℕ) (hN : 3 ≤ N) (hd : 2 ≤ d₀)
    (hG : 2 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hcopN : IsCoprime g₁ N) (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (d₀ - 1))
    (A Bd : Fin d₀ → ℤ) (hAB : ∀ i, A i < Bd i) (rN : ℤ) (W₀ : ℝ) (hW0 : 0 < W₀)
    (hW : ∀ i, W₀ ≤ ((Bd i - A i : ℤ) : ℝ))
    (h16 : 16 * d₀ * ((d₀ : ℝ) * 2 ^ (((d₀ : ℝ) + 1) / 2) * G) ≤ W₀) :
    ((∏ i, (Bd i - A i + 1) : ℤ) : ℝ) / N *
        (1 - 6 * d₀ * ((d₀ : ℝ) * 2 ^ (((d₀ : ℝ) + 1) / 2) * G) / W₀) ≤
      (((Fintype.piFinset fun i => Finset.Icc (A i) (Bd i)).filter
        fun c => N ∣ ∑ i : Fin d₀, c i * m ^ (i : ℕ) - rN).card : ℝ) ∧
    (((Fintype.piFinset fun i => Finset.Icc (A i) (Bd i)).filter
        fun c => N ∣ ∑ i : Fin d₀, c i * m ^ (i : ℕ) - rN).card : ℝ) ≤
      ((∏ i, (Bd i - A i + 1) : ℤ) : ℝ) / N *
        (1 + 16 * d₀ * ((d₀ : ℝ) * 2 ^ (((d₀ : ℝ) + 1) / 2) * G) / (3 * W₀)) := by
  have key := prop22_box N G g₀ g₁ m d₀ hN hd hG hg₀ hg₁ hcop hcopN hm hbig A Bd hAB rN
  dsimp only at key
  set Wm : ℤ := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
    (fun i => Bd i - A i) with hWm
  have hle : W₀ ≤ (Wm : ℝ) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) (fun i => Bd i - A i)
    rw [hWm, hi]; exact hW i
  obtain ⟨h1, h2⟩ := key (h16.trans hle)
  have hη : 0 ≤ (d₀ : ℝ) * 2 ^ (((d₀ : ℝ) + 1) / 2) * G := by
    have : (0 : ℝ) ≤ G := by exact_mod_cast (show (0 : ℤ) ≤ G by omega)
    positivity
  have hM : 0 ≤ ((∏ i, (Bd i - A i + 1) : ℤ) : ℝ) / N := by
    apply div_nonneg _ (by exact_mod_cast (show (0 : ℤ) ≤ N by omega))
    push_cast
    exact Finset.prod_nonneg fun i _ => by
      have := hAB i
      linarith [(show ((A i : ℝ)) < Bd i by exact_mod_cast this)]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hM) h1
    gcongr
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM)
    gcongr

theorem count_algebra {N X M d0 e Wc Lc : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hW : 0 < Wc)
    (hx0 : 0 ≤ d0 * e) (hx : d0 * e ≤ Wc * Lc / 16)
    (h1 : M / N * (1 - 6 * d0 * e / (2 * Wc)) ≤ X)
    (h2 : X ≤ M / N * (1 + 16 * d0 * e / (3 * (2 * Wc)))) : |N * X - M| ≤ Lc * M := by
  have ha : 6 * d0 * e / (2 * Wc) ≤ Lc := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hb : 16 * d0 * e / (3 * (2 * Wc)) ≤ Lc := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hMN : 0 ≤ M / N := div_nonneg hM hN.le
  have e1 : N * (M / N) = M := by field_simp
  have l1 : M * (1 - Lc) ≤ N * X := by
    have := mul_le_mul_of_nonneg_left (h1.trans' (mul_le_mul_of_nonneg_left
      (by linarith : 1 - Lc ≤ 1 - 6 * d0 * e / (2 * Wc)) hMN)) hN.le
    rw [← mul_assoc, e1] at this; exact this
  have l2 : N * X ≤ M * (1 + Lc) := by
    have := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (by linarith : 1 + 16 * d0 * e / (3 * (2 * Wc)) ≤ 1 + Lc) hMN)) hN.le
    rw [← mul_assoc, e1] at this; exact this
  rw [abs_le]; constructor <;> nlinarith

section Ctx2

variable (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hB : BaseHyp C.P C.g₀ C.g₁)

include hP hL hB in
/-- **`|L̃_N ∩ B_R| = (1/N) ∏ (2Rᵢ + 1)(1 + O(L_N(2/3, −3.8)))`** (PDF p. 30, "By Proposition
2.2(2) and Lemma 2.8(2)"), for radii `Rᵢ ≥ W_cut`. -/
theorem latCount (R : Fin (C.d + 1) → ℕ) (hR : ∀ i, C.P.Wcut ≤ R i) :
    |(C.N : ℝ) * (C.LNR R).card - ∏ i, (2 * (R i : ℝ) + 1)| ≤
      L23 C.N (-3.8) * ∏ i, (2 * (R i : ℝ) + 1) := by
  have hl := latLarge hP hL
  have hbig := lat_big C hP hL hB
  obtain ⟨-, hG0, hG0', hG1, hG1', hcop, hcopN⟩ := hB
  have hN0 : C.N ≠ 0 := by have := hl.N3; show C.P.N ≠ 0; omega
  have hc1 : Nat.Coprime C.g₁ C.N := Nat.Coprime.coprime_mul_left hcopN
  have hW1 := hl.Wcut_ge
  have hS := hl.slack_le_Wcut
  have hE := (eta_le_slack C.P.d C.P.G).1
  have hLc := hl.Lc_le
  have hLc0 := hl.Lc_pos
  have hdη : ((C.d + 1 : ℕ) : ℝ) * (((C.d + 1 : ℕ) : ℝ) * 2 ^ ((((C.d + 1 : ℕ) : ℝ) + 1) / 2) *
      ((C.P.G : ℤ) : ℝ)) ≤ C.P.Wcut * L23 C.N (-3.8) / 16 := by
    rw [Int.cast_natCast]
    refine le_trans ?_ hS
    push_cast at hE ⊢
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hdη0 : 0 ≤ ((C.d + 1 : ℕ) : ℝ) * (((C.d + 1 : ℕ) : ℝ) *
      2 ^ ((((C.d + 1 : ℕ) : ℝ) + 1) / 2) * ((C.P.G : ℤ) : ℝ)) := by
    rw [Int.cast_natCast]; positivity
  have key := boxCoset_card_bounds_of_width_ge (C.N : ℤ) (C.P.G : ℤ) C.g₀ C.g₁ C.mN (C.d + 1)
    (by exact_mod_cast hl.N3) (by have := hl.d1; show 2 ≤ C.P.d + 1; omega)
    (by exact_mod_cast hl.G2)
    ⟨by exact_mod_cast (show 1 ≤ C.g₀ by have := hl.G2; omega), by exact_mod_cast hG0'⟩
    ⟨by exact_mod_cast (show 1 ≤ C.g₁ by have := hl.G2; omega), by exact_mod_cast hG1'⟩
    (Nat.isCoprime_iff_coprime.2 hcop) (Nat.isCoprime_iff_coprime.2 hc1)
    (C.dvd_g1_mN_sub hN0 hc1) (by rw [Nat.add_sub_cancel]; exact_mod_cast hbig)
    (fun i => -(R i : ℤ)) (fun i => (R i : ℤ))
    (fun i => by have := hR i; have : (1 : ℝ) ≤ R i := hW1.trans (by exact_mod_cast this)
                 have : 1 ≤ R i := by exact_mod_cast this
                 omega)
    (C.rN : ℤ) (2 * C.P.Wcut) (by positivity)
    (fun i => by
      have : (C.P.Wcut : ℝ) ≤ R i := by exact_mod_cast hR i
      push_cast; linarith)
    (by nlinarith)
  have hM0 : ((∏ i, ((R i : ℤ) - -(R i : ℤ) + 1) : ℤ) : ℝ) = ∏ i, (2 * (R i : ℝ) + 1) := by
    push_cast; exact Finset.prod_congr rfl fun i _ => by ring
  have hcnt : ((C.LNR R).card : ℝ) = (((Fintype.piFinset fun i =>
      Finset.Icc (-(R i : ℤ)) (R i)).filter fun c =>
        (C.N : ℤ) ∣ ∑ i : Fin (C.d + 1), c i * (C.mN : ℤ) ^ (i : ℕ) - C.rN).card : ℝ) := by
    rw [C.LNR_eq]; congr 2
  rw [hM0] at key
  rw [hcnt]
  have hNr : (0 : ℝ) < C.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : ((C.N : ℤ) : ℝ) = (C.N : ℝ) := Int.cast_natCast _
  rw [hNc] at key
  exact count_algebra hNr (Finset.prod_nonneg fun i _ => by positivity) (by linarith) hdη0 hdη
    key.1 key.2

include hP hL hB in
/-- **Each proposal accepts with probability `1 − O(L_N(2/3, −3.8)) > 3/4`** (PDF p. 30): a
proposal `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)` is accepted for exactly `N |L̃_N ∩ B_R|` of the
`∏ (2(Rᵢ + η_{d+1}) + 1)` points, and that ratio is `≥ 1 − 2 L_N(2/3, −3.8) > 3/4`. -/
theorem latAccept (R : Fin (C.d + 1) → ℕ) (hR : ∀ i, C.P.Wcut ≤ R i) :
    1 - 2 * L23 C.N (-3.8) ≤ (C.N : ℝ) * (C.LNR R).card /
        ∏ i, (2 * ((R i : ℝ) + etaV C.d C.P.G) + 1) ∧
      3 / 4 < (C.N : ℝ) * (C.LNR R).card / ∏ i, (2 * ((R i : ℝ) + etaV C.d C.P.G) + 1) := by
  have hl := latLarge hP hL
  have hc := abs_le.1 (latCount C hP hL hB R hR)
  have hLc := hl.Lc_le
  have hLc0 := hl.Lc_pos
  have hW1 := hl.Wcut_ge
  set Lc := L23 (C.N : ℝ) (-3.8)
  set η : ℝ := ((etaV C.d C.P.G : ℤ) : ℝ)
  have hη0 : 0 ≤ η := by simp only [η]; exact_mod_cast etaV_nonneg C.d C.P.G
  set W : ℝ := (C.P.Wcut : ℝ)
  set t := η / W
  have ht : ((C.d : ℝ) + 1) * t ≤ Lc := by
    have h1 := hl.slack_le_Wcut
    have h2 := (eta_le_slack C.P.d C.P.G).2
    have : ((C.d : ℝ) + 1) * η ≤ W * Lc / 16 :=
      le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    simp only [t, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have ht0 : 0 ≤ t := div_nonneg hη0 (by linarith)
  have ht1 : t ≤ 1 := by
    have : t ≤ ((C.d : ℝ) + 1) * t :=
      le_mul_of_one_le_left ht0 (by linarith [show (0:ℝ) ≤ C.d from Nat.cast_nonneg _])
    linarith
  set Bx := ∏ i, (2 * ((R i : ℝ) + η) + 1)
  have hBx : 0 < Bx := Finset.prod_pos fun i _ => by positivity
  have hfac : ∀ i, (1 - t) * (2 * ((R i : ℝ) + η) + 1) ≤ 2 * (R i : ℝ) + 1 := by
    intro i
    have hRi : W ≤ R i := by simp only [W]; exact_mod_cast hR i
    have : t * (2 * ((R i : ℝ) + η) + 1) ≥ 2 * η := by
      simp only [t]
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hprod : (1 - t) ^ (C.d + 1) * Bx ≤ ∏ i, (2 * (R i : ℝ) + 1) := by
    have : ∏ i, (1 - t) * (2 * ((R i : ℝ) + η) + 1) ≤ ∏ i, (2 * (R i : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (by positivity))
        (fun i _ => hfac i)
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  have hbern : 1 - ((C.d : ℝ) + 1) * t ≤ (1 - t) ^ (C.d + 1) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) (C.d + 1)
    push_cast at this; rw [← sub_eq_add_neg] at this; linarith
  have hM : (1 - Lc) * Bx ≤ ∏ i, (2 * (R i : ℝ) + 1) := by
    refine le_trans ?_ hprod
    exact mul_le_mul_of_nonneg_right (by linarith) hBx.le
  have hNX : (1 - 2 * Lc) * Bx ≤ (C.N : ℝ) * (C.LNR R).card := by
    have hMp : 0 ≤ ∏ i, (2 * (R i : ℝ) + 1) := Finset.prod_nonneg fun i _ => by positivity
    nlinarith
  have h1 : 1 - 2 * Lc ≤ (C.N : ℝ) * (C.LNR R).card / Bx := by rw [le_div_iff₀ hBx]; exact hNX
  exact ⟨h1, by linarith⟩

theorem latRes_none (R : Fin (C.d + 1) → ℕ) (x : C.Vec) :
    latRes C.P R x = some none ↔ ¬ ∀ s, |x s| ≤ R s := by
  unfold latRes; split_ifs with h <;> simp [h]

theorem latRes_ne_none (R : Fin (C.d + 1) → ℕ) (x : C.Vec) : latRes C.P R x ≠ none := by
  unfold latRes; split_ifs <;> simp

include hP hL hB in
/-- A proposal is rejected with probability `≤ 1/4` (PDF p. 30: "each proposal accepts with
probability `1 − O(L_N(2/3, −3.8)) > 3/4`"). -/
theorem latProp_reject {b : Fin (C.d + 1) → Fin (C.d + 1) → ℤ}
    (hg : LatGood C.N C.mN b (aadj C.N b) (etaV C.d C.P.G)) (R : Fin (C.d + 1) → ℕ)
    (hR : ∀ i, C.P.Wcut ≤ R i) :
    (latProp prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN R).outProb
      (· = some none) ≤ 1 / 4 := by
  classical
  have hl := latLarge hP hL
  have hη := etaV_nonneg C.d C.P.G
  have hN0 : 0 < C.N := by have := hl.N3; show 0 < C.P.N; omega
  rw [outProb_latProp prim C.P _ _ _ _ _ (kw_pos C R hη) hl.T1]
  simp only [reduceCtorEq, ite_false, zero_mul, zero_add, latRes_none]
  rw [← Finset.sum_mul, Finset.sum_boole]
  set U := ubox (fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).2)
  set Qn := ∏ i, prim.qU (latBoundsV C.P R (etaV C.d C.P.G) i).2 C.P.Tel
  have hrc := rej_card hg hN0 (by omega) (c0_coset C) R
  have hU : (U.card : ℝ) = ∏ i, (2 * ((R i : ℝ) + etaV C.d C.P.G) + 1) := by
    simp only [U, ubox, Fintype.card_piFinset, Finset.card_range, latBoundsV]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : (0 : ℤ) ≤ 2 * ((R i : ℤ) + etaV C.d C.P.G) + 1 := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]; push_cast; ring
  have hacc := (latAccept C hP hL hB R hR).2
  rw [C.LNR_eq, ← hU, lt_div_iff₀ (by rw [hU]; exact Finset.prod_pos fun i _ => by positivity)]
    at hacc
  set rej := (U.filter fun u => ¬ ∀ s, |cv C.N b (aadj C.N b) (c0v C.P C.rN)
    (xOf (fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).1) u) s| ≤ R s).card
  have h4 : 4 * rej ≤ U.card := by
    have : (rej : ℝ) + C.N * (lnr C.N (C.mN : ℤ) (C.rN : ℤ) R).card = U.card := by
      exact_mod_cast hrc
    have : (4 * rej : ℝ) ≤ U.card := by linarith
    exact_mod_cast this
  have hQ : (U.card : ℝ≥0∞) * Qn ≤ 1 := by
    simp only [U, Qn, ubox, Fintype.card_piFinset, Finset.card_range]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one fun i _ => ?_
    rw [prim.K_mul_qU _ _ (kw_pos C R hη i)]
    exact tsub_le_self
  rw [one_div, ENNReal.le_inv_iff_mul_le, mul_comm, ← mul_assoc]
  calc (4 : ℝ≥0∞) * rej * Qn ≤ U.card * Qn := by
        gcongr; exact_mod_cast h4
    _ ≤ 1 := hQ

include hP hL hB in
/-- **The capped timeout**: with `T = ⌈10(L̂₁+1)²⌉` proposals and coordinate attempts, the
sampler times out with probability `≤ (1/4)^{10(ln N)²} + 11(ln N)²(d+1) 2^{−10(ln N)²} ≤
e^{−5(ln N)²}` (PDF p. 30). -/
theorem latDraw_none_le (R : Fin (C.d + 1) → ℕ)
    (hR : ∀ i, C.P.Wcut ≤ R i) :
    (latDraw prim C.P C.mN C.rN R).outProb (· = none) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (10 * log C.N ^ 2) +
        11 * log C.N ^ 2 * ((C.d : ℝ) + 1) * 2 ^ (-(10 * log C.N ^ 2))) ∧
    (1 / 4 : ℝ) ^ (10 * log C.N ^ 2) + 11 * log C.N ^ 2 * ((C.d : ℝ) + 1) *
        2 ^ (-(10 * log C.N ^ 2)) ≤ exp (-5 * log C.N ^ 2) := by
  classical
  have hl := latLarge hP hL
  have hη := etaV_nonneg C.d C.P.G
  obtain ⟨b, hs, hg⟩ := lat_setup prim C hP hL hB
  set L := log (C.N : ℝ)
  have hL4 : (10 : ℝ) ^ 4 ≤ L := hl.logN
  have hdL : (C.d : ℝ) + 1 ≤ L := hl.dlog
  set T := C.P.Tel
  have hT1 : (10 : ℝ) * L ^ 2 ≤ T := hl.Tlo
  have hT2 : (T : ℝ) ≤ 11 * L ^ 2 := hl.Thi
  constructor
  · rw [latDraw_outProb prim C hs]
    set prop := latProp prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN R
    have hnone : prop.outProb (· = none) ≤ ((C.d + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ T := by
      rw [outProb_latProp prim C.P _ _ _ _ _ (kw_pos C R hη) hl.T1]
      simp only [ite_true, one_mul, latRes_ne_none, ite_false, zero_mul,
        Finset.sum_const_zero, add_zero]
      refine (prim.fVec_le _ _ _).trans ?_
      calc ∑ i, prim.fU (latBoundsV C.P R (etaV C.d C.P.G) i).2 T ≤ ∑ _i : Fin (C.d + 1), 2⁻¹ ^ T :=
            Finset.sum_le_sum fun i _ => (prim.fU_lt _ _ (kw_pos C R hη i) hl.T1).le
        _ = _ := by simp
    have hrej := latProp_reject prim C hP hL hB hg R hR
    refine (Comp.capLoop_none_le _ (meas_latProp prim C.P _ _ _ _ _)).trans ?_
    have e2 : (2⁻¹ : ℝ≥0∞) ^ T = ENNReal.ofReal ((1 / 2 : ℝ) ^ T) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    have e4 : (1 / 4 : ℝ≥0∞) ^ T = ENNReal.ofReal ((1 / 4 : ℝ) ^ T) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    calc (T : ℝ≥0∞) * prop.outProb (· = none) + prop.outProb (· = some none) ^ T
        ≤ T * (((C.d + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ T) + (1 / 4) ^ T := by gcongr
      _ = ENNReal.ofReal (T * (((C.d : ℝ) + 1) * (1 / 2 : ℝ) ^ T) + (1 / 4 : ℝ) ^ T) := by
        rw [e2, e4, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, show ((C.d : ℝ) + 1) = ((C.d + 1 : ℕ) : ℝ) by push_cast; rfl,
          ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h12 : (1 / 2 : ℝ) ^ T = (2 : ℝ) ^ (-(T : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
        have h2 : (2 : ℝ) ^ (-(T : ℝ)) ≤ 2 ^ (-(10 * L ^ 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4 : (1 / 4 : ℝ) ^ T ≤ (1 / 4 : ℝ) ^ (10 * L ^ 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hT1
        rw [h12]
        have hp : (0 : ℝ) ≤ 2 ^ (-(T : ℝ)) := by positivity
        have hd0 : (0 : ℝ) ≤ (C.d : ℝ) + 1 := by positivity
        have : (T : ℝ) * (((C.d : ℝ) + 1) * 2 ^ (-(T : ℝ))) ≤
            11 * L ^ 2 * ((C.d : ℝ) + 1) * 2 ^ (-(10 * L ^ 2)) := by
          calc (T : ℝ) * (((C.d : ℝ) + 1) * 2 ^ (-(T : ℝ)))
              ≤ 11 * L ^ 2 * (((C.d : ℝ) + 1) * 2 ^ (-(10 * L ^ 2))) := by
                gcongr
            _ = _ := by ring
        linarith
  · -- `(1/4)^{10L²} + 11L²(d+1) 2^{−10L²} ≤ e^{−5L²}`
    have hl2 := Real.log_two_gt_d9
    set x := L ^ 2
    have hx : (10 : ℝ) ^ 8 ≤ x := by simp only [x]; nlinarith
    have e1 : (1 / 4 : ℝ) ^ (10 * x) = exp (-5 * x) * exp (-((20 * log 2 - 5) * x)) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← exp_add,
        show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      congr 1; push_cast; ring
    have e2 : (2 : ℝ) ^ (-(10 * x)) = exp (-5 * x) * exp (-((10 * log 2 - 5) * x)) := by
      rw [Real.rpow_def_of_pos (by norm_num), ← exp_add]; congr 1; ring
    rw [e1, e2]
    have ha := exp_pos (-5 * x)
    have h1 : exp (-((20 * log 2 - 5) * x)) ≤ 1 / 2 := by
      rw [exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      linarith [add_one_le_exp ((20 * log 2 - 5) * x), show (1 : ℝ) ≤ (20 * log 2 - 5) * x by
        nlinarith]
    have h2 : 11 * x * ((C.d : ℝ) + 1) * exp (-((10 * log 2 - 5) * x)) ≤ 1 / 2 := by
      set c := (10 * log 2 - 5) * x
      have hc : 1.93 * x ≤ c := by simp only [c]; nlinarith
      have hq := quadratic_le_exp_of_nonneg (show 0 ≤ c by nlinarith)
      have hL0 : 0 ≤ L := by linarith
      have hxL : x = L * L := by simp only [x]; ring
      have : 22 * x * ((C.d : ℝ) + 1) ≤ exp c := by
        have h3 : 22 * x * ((C.d : ℝ) + 1) ≤ 22 * x * L := by gcongr
        have h4 : 22 * x * L ≤ c ^ 2 / 2 := by
          have : (1.93 * x) ^ 2 ≤ c ^ 2 := by gcongr
          rw [hxL] at this ⊢; nlinarith
        nlinarith
      rw [exp_neg]
      rw [show 11 * x * ((C.d : ℝ) + 1) * (exp c)⁻¹ = (11 * x * ((C.d : ℝ) + 1)) / exp c by ring,
        div_le_iff₀ (exp_pos _)]
      linarith
    nlinarith

end Ctx2

end Params

end IntegerFactorization
