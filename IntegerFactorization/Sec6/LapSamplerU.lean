import IntegerFactorization.Sec6.LapSamplerLaw
import IntegerFactorization.Sec6.CharDrawCost
import IntegerFactorization.Sec6.TreeLocalCBase

/-!
# Lemma 4.2(2), the uniform zero-error Las Vegas sampler (PDF pp. 29–30)

Lemma 4.2(2) (PDF p. 29): "There is a uniform zero-error Las Vegas Turing machine outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)` in expected time
and deterministic space `(ln N)^{O(1)}`."

The machine is the algorithm of the proof (PDF p. 30) without caps: the radii `R₀, …, R_d ∼ q̃`
(`radiusSampler`), `m_N`, `r_N`, the `(3/4)`-LLL set-up, then the LLL-box rejection loop run until
a proposal is accepted (`Comp.untilLoop`), each coordinate `x_i ∼ Unif(ℤ ∩ [−(Rᵢ + η), Rᵢ + η])`
drawn by §2.1's uncapped uniform draw (`Primitives.uniformUncapped`: "repeat until `u < K`").
`lapSampler` (Sec6/LapSampler.lean) is the same algorithm with both loops capped.

## The statements
* `PolyCtx.outProb_lapSamplerU`: its law is `P_alg` (`Palg`): `Pr[c̃] = P_alg(c̃)`. This is the
  paper's "with law `P_alg`": `P_alg` is defined as the law of this machine, and `Palg` is that
  law in closed form (the radii's law times `Unif(L̃_N ∩ B_R)`).
* `PolyCtx.halt_lapSamplerU`: it halts with probability `1`; `PolyCtx.allOut_lapSamplerU`: every
  output lies in `L̃_N ∩ B̃` (zero error).
* `PolyCtx.expTime_lapSamplerU_le`: expected time `≤ 2^20 (C+1)³ (lg N)^(C+14)`.
* `PolyCtx.rspace_lapSamplerU_of`: every run that returns has space `≤ 2^20 (C+1)² (lg N)^(C+8)`
  (a run that never returns is charged space `⊤` by the cost model, Def. 2.1).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### Comp: space on returning runs, the uncapped loop's law and time -/

namespace Comp

variable {α β : Type}

/-- **Space on the runs that return**: every run of `c` that returns a value has space `≤ S`. -/
def RSpace (c : Comp α) (S : ℕ∞) : Prop := ∀ ω v, c.out ω = some v → c.space ω ≤ S

theorem rspace_of_space {c : Comp α} {S : ℕ∞} (h : ∀ ω, c.space ω ≤ S) : c.RSpace S :=
  fun ω _ _ => h ω

theorem RSpace.mono {c : Comp α} {S S' : ℕ∞} (h : c.RSpace S) (hS : S ≤ S') : c.RSpace S' :=
  fun ω v hv => (h ω v hv).trans hS

theorem out_eq_some_iff {c : Comp α} {ω : ℕ → Bool} {v : α} :
    c.out ω = some v ↔ ∃ k, c ω = some (v, k) := by
  simp only [out, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x, k⟩, h, rfl⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩; exact ⟨(v, k), h, rfl⟩

/-- Space across a bind, on the runs that return. -/
theorem rspace_bind [Sized α] {c : Comp α} {f : α → Comp β} {S : ℕ∞} (hc : c.RSpace S)
    (hf : ∀ ω x, c.out ω = some x → ∀ ω' y, (f x).out ω' = some y →
      (Sized.bits x : ℕ∞) + (f x).space ω' ≤ S) : (c >>=ᶜ f).RSpace S := by
  intro ω y hy
  rw [space_bind_eq]
  rw [out_bind] at hy
  obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨k, hk⟩ := out_eq_some_iff.1 hx
  have h1 := hc _ _ hx
  simp only [space, hk, Option.elim_some] at h1 ⊢
  exact max_le h1 (hf _ _ hx _ _ hy)

/-- Space of the overwrite loop, on the runs that return (`space_iterate_le`). -/
theorem rspace_iterate {γ σ : Type} [Sized σ] (step : γ → σ → Comp σ) (I : σ → Prop) (S : ℕ∞)
    (hI : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' → I s')
    (hS : ∀ x s, I s → ∀ ω s', (step x s).out ω = some s' →
      (Sized.bits s : ℕ∞) + (step x s).space ω ≤ S) :
    ∀ (xs : List γ) (s : σ), I s → (iterate step xs s).RSpace S
  | [], s, _ => fun ω v _ => by simp [iterate_nil, space, pure]
  | x :: xs, s, hs => fun ω v hv => by
    rw [space_iterate_cons]
    rw [out_iterate_cons] at hv
    obtain ⟨s', h1, h2⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨k, hk⟩ := out_eq_some_iff.1 h1
    have hb := hS x s hs _ _ h1
    simp only [space, hk, Option.elim_some] at hb ⊢
    exact max_le hb (rspace_iterate step I S hI hS xs s' (hI x s hs _ _ h1) _ _ h2)

/-- **Space of the capped loop, on the runs that return** (`space_capLoop_le`). -/
theorem rspace_capLoop [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} {B S : ℕ}
    (hB : 2 ≤ B) (hout : prop.AllOut fun o => Sized.bits o ≤ B) (hsp : prop.RSpace S) :
    (capLoop T prop).RSpace (B + S : ℕ) := by
  have hpass_out : ∀ (x : Unit) (s : Option (Option α)), Sized.bits s ≤ B → ∀ ω s',
      (capPass prop x s).out ω = some s' → Sized.bits s' ≤ B := by
    intro x s hs ω s' h
    rcases s with _ | _ | a
    · simp only [capPass, out, pure, Option.map_some, Option.some.injEq] at h; subst h; exact hs
    · exact hout ω s' h
    · simp only [capPass, out, pure, Option.map_some, Option.some.injEq] at h; subst h; exact hs
  unfold capLoop
  refine rspace_bind ?_ fun ω s hs ω' y hy => ?_
  · refine rspace_iterate (capPass prop) (fun s => Sized.bits s ≤ B) _ hpass_out
      (fun x s hs ω s' h => ?_) _ _ (by show 1 + (1 + 0) ≤ B; omega)
    rcases s with _ | _ | a
    · simp only [capPass, space, pure, Option.elim_some, add_zero]; exact_mod_cast (by omega)
    · calc (Sized.bits (some none : Option (Option α)) : ℕ∞) + (capPass prop x (some none)).space ω
          ≤ (B : ℕ∞) + (S : ℕ∞) := add_le_add (by exact_mod_cast hs) (hsp ω s' h)
        _ = _ := by push_cast; rfl
    · simp only [capPass, space, pure, Option.elim_some, add_zero]; exact_mod_cast (by omega)
  · have := out_iterate_inv (capPass prop) (fun s => Sized.bits s ≤ B) hpass_out _ _
      (by show 1 + (1 + 0) ≤ B; omega) ω s hs
    simp only [space, pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega)

/-- **Space of the uncapped loop, on the runs that return**: such a run is the run of a capped
loop (`untilLoop_eq_of_accept`). -/
theorem rspace_untilLoop [Sized α] {prop : Comp (Option (Option α))} {S : ℕ∞}
    (hS : ∀ T, (capLoop T prop).RSpace S) : (untilLoop prop).RSpace S := by
  intro ω a h
  obtain ⟨T, hT⟩ := untilLoop_out_eq_some_iff.1 h
  obtain ⟨T₀, b, k, -, hb, hu⟩ := untilLoop_eq_of_accept ⟨T, a, hT⟩
  have := hS T₀ ω (some b) (by simp [out, hb])
  simp only [space, hb, Option.elim_some] at this
  simpa [space, hu] using this

/-- The uncapped loop returns only what some capped loop returns. -/
theorem allOut_untilLoop [Sized α] {prop : Comp (Option (Option α))} {Q : α → Prop}
    (h : prop.AllOut fun o => ∀ a, o = some (some a) → Q a) : (untilLoop prop).AllOut Q := by
  intro ω a ha
  obtain ⟨T, hT⟩ := untilLoop_out_eq_some_iff.1 ha
  exact allOut_capLoop h T ω _ hT a rfl

/-- **The law of the uncapped loop** (geometric series over the attempts):
`Pr[a] = Pr[prop accepts a] · (1 − Pr[prop rejects])⁻¹`. -/
theorem outProb_untilLoop_geom [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Meas)
    (a : α) : (untilLoop prop).outProb (· = a) =
      prop.outProb (· = some (some a)) * (1 - prop.outProb (· = some none))⁻¹ := by
  rw [outProb_untilLoop]
  simp only [← outProb_eq_sampleProb, capLoop_some _ hp]
  rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric]

/-- The probabilities of finitely many outputs sum to at most the probability of returning. -/
theorem sum_outProb_le_halt [DecidableEq α] {c : Comp α} (hc : c.Meas) (s : Finset α) :
    ∑ v ∈ s, c.outProb (· = v) ≤ c.outProb (fun _ => True) := by
  have hA : ∀ v, c.outProb (· = v) = coinMeasure {ω | c.out ω = some v} := fun v => by
    unfold outProb; congr 1; ext ω; simp
  simp only [hA]
  rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) (fun v _ => measurableSet_out_eq hc v)]
  · refine measure_mono fun ω hω => ?_
    simp only [Set.mem_iUnion] at hω
    obtain ⟨v, -, hv⟩ := hω
    exact ⟨v, hv, trivial⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [ha] at hb; exact hab (Option.some.inj hb)

/-- Expected time across a bind, the continuation bounded at the values the first part returns
almost surely. -/
theorem expTime_bind_le_ae [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) {A B : ℝ≥0∞} (hA : c.expTime ≤ A)
    (hB : ∀ᵐ ω ∂coinMeasure, ∀ x, c.out ω = some x → (f x).expTime ≤ B) :
    (c >>=ᶜ f).expTime ≤ A + B := by
  rw [expTime_bind hc hf]
  refine add_le_add hA ?_
  calc ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure ≤ ∫⁻ _ω, B ∂coinMeasure :=
        lintegral_mono_ae (hB.mono fun ω hω => by
          rcases h : c ω with _ | ⟨x, q⟩
          · exact zero_le
          · exact hω x (by simp [out, h]))
    _ = B := by simp

end Comp

/-! ### The uncapped coordinate draws -/

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp LapCost

/-- **§2.1's uncapped uniform draw** on `{0, …, K − 1}` (`uniformUncapped`; the value `0` for
`K = 0`, which the sampler never asks for). -/
noncomputable def drawUU (K : ℕ) : Comp ℕ :=
  if h : 1 ≤ K then (prim.uniformUncapped K h).1 else Comp.pure 0

theorem drawUU_eq (K : ℕ) (hK : 1 ≤ K) : prim.drawUU K = (prim.uniformUncapped K hK).1 := by
  unfold drawUU; rw [dite_eq_left_of_eq_true (eq_true hK)]

theorem meas_drawUU (K : ℕ) : (prim.drawUU K).Meas := by
  unfold drawUU
  split_ifs with h
  · exact (prim.uniformUncapped K h).2.1
  · exact Comp.meas_pure _

theorem expTime_drawUU_le (K : ℕ) : (prim.drawUU K).expTime ≤ ((prim.C * lg K : ℕ) : ℝ≥0∞) := by
  unfold drawUU
  split_ifs with h
  · exact (prim.uniformUncapped K h).2.2.1
  · rw [Comp.expTime_pure]; exact zero_le

/-- A returned value is `< K`, and its run has space `≤ C lg K`. -/
theorem drawUU_out (K : ℕ) (hK : 1 ≤ K) (ω : ℕ → Bool) (k : ℕ)
    (h : (prim.drawUU K).out ω = some k) :
    k < K ∧ (prim.drawUU K).space ω ≤ ((prim.C * lg K : ℕ) : ℕ∞) := by
  rw [prim.drawUU_eq K hK] at h ⊢
  exact (prim.uniformUncapped K hK).2.2.2.1 ω k h

theorem drawUU_law (K : ℕ) (hK : 1 ≤ K) :
    ∀ k < K, (prim.drawUU K).outProb (· = k) = (K : ℝ≥0∞)⁻¹ := by
  rw [prim.drawUU_eq K hK]; exact (prim.uniformUncapped K hK).2.2.2.2.2

/-- Integrating against the uncapped uniform draw: the average over `{0, …, K − 1}`. -/
theorem lintegral_drawUU (K : ℕ) (hK : 1 ≤ K) (h : ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((prim.drawUU K).out ω).elim 0 h ∂coinMeasure =
      ∑ k ∈ Finset.range K, h k * (K : ℝ≥0∞)⁻¹ := by
  have hm := prim.meas_drawUU K
  have hsum : ∑ k ∈ Finset.range K, (prim.drawUU K).outProb (· = k) = 1 := by
    rw [Finset.sum_congr rfl fun k hk => prim.drawUU_law K hK k (Finset.mem_range.1 hk),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast (show K ≠ 0 by omega)) (ENNReal.natCast_ne_top K)]
  rw [Comp.lintegral_out_eq_sum hm _ (Comp.ae_mem_of_sum hm _ hsum)]
  exact Finset.sum_congr rfl fun k hk => by rw [prim.drawUU_law K hK k (Finset.mem_range.1 hk)]

/-- One pass of `drawVecU`, coordinate `i`: the uncapped uniform draw `uᵢ ∈ {0, …, Kᵢ − 1}`,
written into coordinate `i`. -/
noncomputable def vecPassU {n : ℕ} (K : Fin n → ℕ) (i : Fin n) (v : Fin n → ℕ) :
    Comp (Fin n → ℕ) :=
  prim.drawUU (K i) >>=ᶜ fun a => Comp.pure (Function.update v i a)

/-- **The `n` uncapped coordinate draws** `uᵢ ∈ {0, …, Kᵢ − 1}`, in order, as an overwrite loop. -/
noncomputable def drawVecU (n : ℕ) (K : Fin n → ℕ) : Comp (Fin n → ℕ) :=
  Comp.iterate (prim.vecPassU K) (List.finRange n) fun _ => 0

theorem meas_vecPassU {n : ℕ} (K : Fin n → ℕ) (i : Fin n) (v : Fin n → ℕ) :
    (prim.vecPassU K i v).Meas :=
  Comp.meas_bind (prim.meas_drawUU _) fun _ => Comp.meas_pure _

theorem meas_drawVecU (n : ℕ) (K : Fin n → ℕ) : (prim.drawVecU n K).Meas :=
  Comp.meas_iterate _ (prim.meas_vecPassU K) _ _

open Classical in
/-- **Law of the passes over the coordinates `xs`** (distinct), from `v`:
`Pr[u] = ∏_{i ∈ xs} Kᵢ⁻¹` if `u` agrees with `v` off `xs` and `uᵢ < Kᵢ` on `xs`, else `0`. -/
theorem iterate_vecPassU_law {n : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i) :
    ∀ (xs : List (Fin n)), xs.Nodup → ∀ v u : Fin n → ℕ,
      (Comp.iterate (prim.vecPassU K) xs v).outProb (· = u) =
        if (∀ i, i ∉ xs → u i = v i) ∧ (∀ i ∈ xs, u i < K i) then
          (xs.map fun i => (K i : ℝ≥0∞)⁻¹).prod else 0
  | [], _, v, u => by
    rw [Comp.iterate_nil, Comp.outProb_pure]
    by_cases h : u = v
    · subst h; simp
    · have h' : ¬ ∀ i, u i = v i := fun h' => h (funext h')
      have h'' : ¬ v = u := fun e => h e.symm
      simp only [h'', ite_false, List.not_mem_nil, not_false_eq_true, forall_const,
        false_imp_iff, implies_true, and_true, h']
  | i :: xs, hnd, v, u => by
    have hi : i ∉ xs := (List.nodup_cons.1 hnd).1
    have ih := iterate_vecPassU_law K hK xs (List.nodup_cons.1 hnd).2
    have hstep : (Comp.iterate (prim.vecPassU K) (i :: xs) v).outProb (· = u) =
        ∑ k ∈ Finset.range (K i), (Comp.iterate (prim.vecPassU K) xs
          (Function.update v i k)).outProb (· = u) * (K i : ℝ≥0∞)⁻¹ := by
      rw [Comp.outProb_iterate_cons _ (prim.meas_vecPassU K), vecPassU,
        Comp.lintegral_bind_pure (prim.meas_drawUU _), prim.lintegral_drawUU _ (hK i)]
    rw [hstep]
    simp only [ih]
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

open Classical in
/-- **Law of the uncapped coordinate draws**: `Pr[u] = ∏ Kᵢ⁻¹` on the box, `0` off it. -/
theorem drawVecU_law (n : ℕ) (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i) (u : Fin n → ℕ) :
    (prim.drawVecU n K).outProb (· = u) = if u ∈ ubox K then ∏ i, (K i : ℝ≥0∞)⁻¹ else 0 := by
  rw [drawVecU, prim.iterate_vecPassU_law K hK _ (List.nodup_finRange n), Fin.prod_univ_def]
  have : ((∀ i, i ∉ List.finRange n → u i = 0) ∧ (∀ i ∈ List.finRange n, u i < K i)) ↔
      u ∈ ubox K := by
    simp [ubox, List.mem_finRange]
  simp only [this]

/-- `|∏ {0, …, Kᵢ − 1}| · ∏ Kᵢ⁻¹ = 1`. -/
theorem ubox_card_mul_prod_inv {n : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i) :
    ((ubox K).card : ℝ≥0∞) * ∏ i, (K i : ℝ≥0∞)⁻¹ = 1 := by
  simp only [ubox, Fintype.card_piFinset, Finset.card_range]
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => ENNReal.mul_inv_cancel
    (by exact_mod_cast (show K i ≠ 0 by have := hK i; omega)) (ENNReal.natCast_ne_top _)

open Classical in
/-- Integrating against the uncapped coordinate draws: the average over the box. -/
theorem lintegral_drawVecU (n : ℕ) (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i)
    (h : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, ((prim.drawVecU n K).out ω).elim 0 h ∂coinMeasure =
      ∑ u ∈ ubox K, h u * ∏ i, (K i : ℝ≥0∞)⁻¹ := by
  have hm := prim.meas_drawVecU n K
  have hsum : ∑ u ∈ ubox K, (prim.drawVecU n K).outProb (· = u) = 1 := by
    rw [Finset.sum_congr rfl fun u hu => by rw [prim.drawVecU_law n K hK u, ite_eq_left hu],
      Finset.sum_const, nsmul_eq_mul]
    exact Primitives.ubox_card_mul_prod_inv K hK
  rw [Comp.lintegral_out_eq_sum hm _ (Comp.ae_mem_of_sum hm _ hsum)]
  exact Finset.sum_congr rfl fun u hu => by rw [prim.drawVecU_law n K hK u, ite_eq_left hu]

/-- Every returned vector lies in the box: `uᵢ < Kᵢ`. -/
theorem allOut_drawVecU {n : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 1 ≤ K i) :
    (prim.drawVecU n K).AllOut fun u => ∀ i, u i < K i := by
  refine Comp.allOut_iterate (fun i v hv => ?_) _ _ fun i => by have := hK i; omega
  intro ω v' hv'
  rw [vecPassU, Comp.out_bind] at hv'
  obtain ⟨a, ha, hv'⟩ := Option.bind_eq_some_iff.1 hv'
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at hv'
  subst hv'
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]; exact (prim.drawUU_out _ (hK j) _ a ha).1
  · rw [Function.update_of_ne hj]; exact hv j

/-- Expected time `≤ n C Lk` for `lg Kᵢ ≤ Lk`. -/
theorem expTime_drawVecU_le (n : ℕ) (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk) :
    (prim.drawVecU n K).expTime ≤ ((n * (prim.C * Lk) : ℕ) : ℝ≥0∞) := by
  have := Comp.expTime_iterate_le (prim.vecPassU K) (prim.meas_vecPassU K) (fun _ => True)
    ((prim.C * Lk : ℕ) : ℝ≥0∞) (fun _ _ _ _ _ _ => trivial) (fun i v _ => by
      rw [vecPassU, Comp.expTime_bind_pure (prim.meas_drawUU _)]
      exact (prim.expTime_drawUU_le _).trans
        (by exact_mod_cast Nat.mul_le_mul_left _ (hK i))) (List.finRange n) (fun _ => 0) trivial
  unfold drawVecU
  refine this.trans ?_
  simp

/-- Space `≤ n (Lk + 1) + (C Lk + Lk + 1)` on the runs that return, for `1 ≤ Kᵢ`,
`lg Kᵢ ≤ Lk`: the vector so far, plus one draw and its value. -/
theorem rspace_drawVecU (n : ℕ) (K : Fin n → ℕ) (hK1 : ∀ i, 1 ≤ K i) {Lk : ℕ}
    (hK : ∀ i, lg (K i) ≤ Lk) :
    (prim.drawVecU n K).RSpace ((n * (Lk + 1) + (prim.C * Lk + Lk + 1) : ℕ) : ℕ∞) := by
  have hbit : ∀ i a, a < K i → Sized.bits a ≤ Lk + 1 := fun i a ha =>
    (bits_nat_le (lt_of_lt_of_le ha (lt_two_pow_lg (K i)).le)).trans (by have := hK i; omega)
  set I : (Fin n → ℕ) → Prop := fun v => ∀ i, v i < K i
  refine Comp.rspace_iterate (prim.vecPassU K) I _ (fun i v hv ω v' h => ?_)
    (fun i v hv ω v' h => ?_) _ _ fun i => by have := hK1 i; omega
  · rw [vecPassU, Comp.out_bind] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    subst h
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact (prim.drawUU_out _ (hK1 j) _ a ha).1
    · rw [Function.update_of_ne hj]; exact hv j
  · have hbv : Sized.bits v ≤ n * (Lk + 1) := by
      have := bits_vec_le (b := Lk + 1) (v := v) fun j => hbit j (v j) (hv j)
      simpa using this
    have hsp : (prim.vecPassU K i v).space ω ≤ ((prim.C * Lk + Lk + 1 : ℕ) : ℕ∞) := by
      rw [vecPassU] at h ⊢
      refine Comp.rspace_bind (S := ((prim.C * Lk + Lk + 1 : ℕ) : ℕ∞)) (fun ω a ha => ?_)
        (fun ω a ha ω' y hy => ?_) ω v' h
      · exact (prim.drawUU_out _ (hK1 i) ω a ha).2.trans
          (by exact_mod_cast (show prim.C * lg (K i) ≤ prim.C * Lk + Lk + 1 by
            have := Nat.mul_le_mul_left prim.C (hK i); omega))
      · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        have := hbit i a (prim.drawUU_out _ (hK1 i) ω a ha).1
        exact_mod_cast (by omega)
    calc (Sized.bits v : ℕ∞) + (prim.vecPassU K i v).space ω
        ≤ ((n * (Lk + 1) : ℕ) : ℕ∞) + ((prim.C * Lk + Lk + 1 : ℕ) : ℕ∞) :=
          add_le_add (by exact_mod_cast hbv) hsp
      _ = _ := by push_cast; ring

end Primitives

/-! ### The uncapped lattice draw (PDF p. 30) -/

namespace Params

variable (prim : Primitives) (P : Params)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

/-- **One proposal of the uncapped LLL-box rejection loop** (PDF p. 30): "Draw
`x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)`" by `d + 1` uncapped uniform draws (`drawVecU`), then compute `y`, `k`,
`c̃` and the test `c̃ ∈ B_R` as in `latProp` (`propDetC`). -/
noncomputable def latPropU (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : Comp (Option (Option (Fin (P.d + 1) → ℤ))) :=
  prim.drawVecU (P.d + 1) (fun i => (hK i).2) >>=ᶜ fun u =>
    prim.propDetC P.N b A (c0v P r) (fun i => (hK i).1) R u

/-- **The uncapped lattice draw of Lemma 4.2(2)** given the radii `R` (PDF p. 30): the set-up, then
proposals until one is accepted (`Comp.untilLoop`). The set-up's `none` branch is never reached
under Definition 4.1's hypotheses (`lat_setup`); there the machine diverges. -/
noncomputable def latDrawU [StatedStepCosts prim.C] (m r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    Comp (Fin (P.d + 1) → ℤ) :=
  latSetup prim P m >>=ᶜ fun st => match st with
  | none => Comp.diverge
  | some (b, A, η) => latBounds prim P R η >>=ᶜ fun hK =>
      Comp.untilLoop (latPropU prim P hK b A r R)

theorem meas_latPropU (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : (latPropU prim P hK b A r R).Meas :=
  Comp.meas_bind (prim.meas_drawVecU _ _) fun _ => prim.meas_propDetC _ _ _ _ _ _ _

theorem meas_latDrawU [StatedStepCosts prim.C] (m r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    (latDrawU prim P m r R).Meas := by
  refine Comp.meas_bind (meas_latSetup prim P m) fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact Comp.meas_diverge
  · exact Comp.meas_bind (meas_latBounds prim P R η) fun _ =>
      Comp.meas_untilLoop (meas_latPropU prim P _ _ _ _ _)

open Classical in
/-- The law of one uncapped proposal: an average over the box of `x`. -/
theorem outProb_latPropU (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) (hK1 : ∀ i, 1 ≤ (hK i).2)
    (Q : Option (Option (Fin (P.d + 1) → ℤ)) → Prop) :
    (latPropU prim P hK b A r R).outProb Q =
      ∑ u ∈ ubox (fun i => (hK i).2),
        (if Q (latRes P R (cv P.N b A (c0v P r) (xOf (fun i => (hK i).1) u))) then 1 else 0) *
          ∏ i, ((hK i).2 : ℝ≥0∞)⁻¹ := by
  unfold latPropU
  rw [Comp.outProb_bind_out (prim.meas_drawVecU _ _) (fun u => prim.meas_propDetC _ _ _ _ _ _ _),
    prim.lintegral_drawVecU _ _ hK1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Comp.outProb_of_out (prim.out_propDetC _ _ _ _ _ _ _)]
  rfl

/-- **An uncapped proposal accepts only points of `B_R`.** -/
theorem allOut_latPropU (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    (latPropU prim P hK b A r R).AllOut fun o => ∀ c, o = some (some c) →
      (∀ i, |c i| ≤ R i) ∧ ∃ u, c = cv P.N b A (c0v P r) (xOf (fun i => (hK i).1) u) := by
  unfold latPropU
  refine Comp.allOut_bind_any fun u => ?_
  intro ω v hv c hc
  subst hc
  rw [Primitives.out_propDetC, Option.some.injEq] at hv
  split_ifs at hv with h
  · cases hv; exact ⟨h, u, rfl⟩
  · cases hv

/-- **The uncapped lattice draw accepts only points of `B_R`** (PDF p. 30: "accepting iff
`c̃ ∈ B_R`"), on every run that returns. -/
theorem allOut_latDrawU [StatedStepCosts prim.C] (m r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    (latDrawU prim P m r R).AllOut fun c => ∀ i, |c i| ≤ R i := by
  unfold latDrawU
  refine Comp.allOut_bind_any fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · intro ω v hv; simp [Comp.out, Comp.diverge] at hv
  refine Comp.allOut_bind_any fun hK => Comp.allOut_untilLoop ?_
  intro ω v hv c hc
  exact (allOut_latPropU prim P hK b A r R ω v hv c hc).1

end Params

namespace Params

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

section Ctx

variable (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)

/-- The uncapped lattice sampler reduces to the uncapped loop on its set-up's values. -/
theorem latDrawU_outProb [StatedStepCosts prim.C] {b A : Fin (C.d + 1) → Fin (C.d + 1) → ℤ}
    {η : ℤ} (hs : latSetupV prim C.P C.mN = some (b, A, η)) (R : Fin (C.d + 1) → ℕ)
    (Q : C.Vec → Prop) :
    (latDrawU prim C.P C.mN C.rN R).outProb Q =
      (Comp.untilLoop (latPropU prim C.P (latBoundsV C.P R η) b A C.rN R)).outProb Q := by
  unfold latDrawU
  rw [Comp.outProb_det_bind (meas_latSetup prim C.P _) (out_latSetup prim C.P _) (fun st => by
      rcases st with _ | ⟨b, A, η⟩
      · exact Comp.meas_diverge
      · exact Comp.meas_bind (meas_latBounds prim C.P R η) fun _ =>
          Comp.meas_untilLoop (meas_latPropU prim C.P _ _ _ _ _)), hs]
  exact Comp.outProb_det_bind (meas_latBounds prim C.P R η) (out_latBounds prim C.P R η)
    (fun _ => Comp.meas_untilLoop (meas_latPropU prim C.P _ _ _ _ _)) Q

/-- `∏ Kᵢ⁻¹` for the box `B_R⁺`. -/
noncomputable abbrev Qbox (R : Fin (C.d + 1) → ℕ) : ℝ≥0∞ :=
  ∏ i, ((latBoundsV C.P R (etaV C.d C.P.G) i).2 : ℝ≥0∞)⁻¹

theorem Qbox_ne_zero (R : Fin (C.d + 1) → ℕ) : Qbox C R ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

theorem Qbox_ne_top (R : Fin (C.d + 1) → ℕ) : Qbox C R ≠ ⊤ :=
  ENNReal.prod_ne_top fun i _ => ENNReal.inv_ne_top.2 (by
    have := kw_pos C R (etaV_nonneg C.d C.P.G) i
    exact_mod_cast (show (latBoundsV C.P R (etaV C.d C.P.G) i).2 ≠ 0 by omega))

include hP hL in
/-- **One uncapped proposal** (PDF p. 30): it accepts each `c̃ ∈ L̃_N ∩ B_R` with probability
`N ∏ Kᵢ⁻¹` ("`|(c̃ + P_{d+1}) ∩ ℤ^{d+1}| = N`"), nothing else, rejects with probability `r`, and
`r + |L̃_N ∩ B_R| N ∏ Kᵢ⁻¹ = 1`. -/
theorem latPropU_law {b : Fin (C.d + 1) → Fin (C.d + 1) → ℤ}
    (hg : LatGood C.N C.mN b (aadj C.N b) (etaV C.d C.P.G)) (R : Fin (C.d + 1) → ℕ) :
    (∀ c : C.Vec, (latPropU prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN
        R).outProb (· = some (some c)) =
      (if c ∈ C.LNR R then (C.N : ℝ≥0∞) else 0) * Qbox C R) ∧
    (latPropU prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN R).outProb
        (· = some none) + (C.LNR R).card * ((C.N : ℝ≥0∞) * Qbox C R) = 1 := by
  classical
  have hl := latLarge hP hL
  have hη := etaV_nonneg C.d C.P.G
  have hN0 : 0 < C.N := by have := hl.N3; show 0 < C.P.N; omega
  have hK1 := kw_pos C R hη
  refine ⟨fun c => ?_, ?_⟩
  · rw [outProb_latPropU prim C.P _ _ _ _ _ hK1]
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
  · rw [outProb_latPropU prim C.P _ _ _ _ _ hK1]
    simp only [latRes_none]
    rw [← Finset.sum_mul, Finset.sum_boole]
    have hrc := rej_card hg hN0 (by omega) (c0_coset C) R
    rw [C.LNR_eq, ← mul_assoc, ← add_mul]
    have : (((ubox fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).2).filter fun u =>
        ¬ ∀ s, |cv C.N b (aadj C.N b) (c0v C.P C.rN)
          (xOf (fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).1) u) s| ≤ R s).card : ℝ≥0∞) +
        ((lnr C.N (C.mN : ℤ) (C.rN : ℤ) R).card : ℝ≥0∞) * C.N =
        ((ubox fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).2).card : ℝ≥0∞) := by
      rw [mul_comm]; exact_mod_cast hrc
    rw [this]
    exact Primitives.ubox_card_mul_prod_inv _ hK1

include hP hL hH in
/-- **A proposal is rejected with probability `≤ 1/4`** (PDF p. 30: "each proposal accepts with
probability `1 − O(L_N(2/3, −3.8)) > 3/4`"). -/
theorem latPropU_reject {b : Fin (C.d + 1) → Fin (C.d + 1) → ℤ}
    (hg : LatGood C.N C.mN b (aadj C.N b) (etaV C.d C.P.G)) (R : Fin (C.d + 1) → ℕ)
    (hR : ∀ i, C.P.Wcut ≤ R i) :
    (latPropU prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN R).outProb
      (· = some none) ≤ 4⁻¹ := by
  classical
  have hl := latLarge hP hL
  have hη := etaV_nonneg C.d C.P.G
  have hN0 : 0 < C.N := by have := hl.N3; show 0 < C.P.N; omega
  rw [outProb_latPropU prim C.P _ _ _ _ _ (kw_pos C R hη)]
  simp only [latRes_none]
  rw [← Finset.sum_mul, Finset.sum_boole]
  set U := ubox (fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).2)
  have hrc := rej_card hg hN0 (by omega) (c0_coset C) R
  have hU : (U.card : ℝ) = ∏ i, (2 * ((R i : ℝ) + etaV C.d C.P.G) + 1) := by
    simp only [U, ubox, Fintype.card_piFinset, Finset.card_range, latBoundsV]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : (0 : ℤ) ≤ 2 * ((R i : ℤ) + etaV C.d C.P.G) + 1 := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]; push_cast; ring
  have hacc := (latAccept C hP hL hH.1 R hR).2
  rw [C.LNR_eq, ← hU, lt_div_iff₀ (by rw [hU]; exact Finset.prod_pos fun i _ => by positivity)]
    at hacc
  set rej := (U.filter fun u => ¬ ∀ s, |cv C.N b (aadj C.N b) (c0v C.P C.rN)
    (xOf (fun i => (latBoundsV C.P R (etaV C.d C.P.G) i).1) u) s| ≤ R s).card
  have h4 : 4 * rej ≤ U.card := by
    have : (rej : ℝ) + C.N * (lnr C.N (C.mN : ℤ) (C.rN : ℤ) R).card = U.card := by
      exact_mod_cast hrc
    have : (4 * rej : ℝ) ≤ U.card := by linarith
    exact_mod_cast this
  have hQ : (U.card : ℝ≥0∞) * Qbox C R = 1 := Primitives.ubox_card_mul_prod_inv _ (kw_pos C R hη)
  rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← mul_assoc]
  calc (4 : ℝ≥0∞) * rej * Qbox C R ≤ U.card * Qbox C R := by
        gcongr; exact_mod_cast h4
    _ = 1 := hQ

include hP hL hH in
/-- **Given the radii, the uncapped draw is exactly `Unif(L̃_N ∩ B_R)`** (PDF p. 30: "so accepted
samples follow `Unif(L̃_N ∩ B_R)` exactly"). -/
theorem latDrawU_law [StatedStepCosts prim.C] (R : Fin (C.d + 1) → ℕ) (c : C.Vec) :
    (latDrawU prim C.P C.mN C.rN R).outProb (· = c) =
      if c ∈ C.LNR R then ((C.LNR R).card : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨b, hs, hg⟩ := lat_setup prim C hP hL hH.1
  obtain ⟨hacc, hsum⟩ := latPropU_law prim C hP hL hg R
  rw [latDrawU_outProb prim C hs, Comp.outProb_untilLoop_geom (meas_latPropU prim C.P _ _ _ _ _),
    hacc]
  set r := (latPropU prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN R).outProb
    (· = some none)
  set x := (C.N : ℝ≥0∞) * Qbox C R
  have hN0 : (C.N : ℝ≥0∞) ≠ 0 := by
    have := (latLarge hP hL).N3; exact_mod_cast (show C.P.N ≠ 0 by omega)
  have hx0 : x ≠ 0 := mul_ne_zero hN0 (Qbox_ne_zero C R)
  have hxt : x ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (Qbox_ne_top C R)
  have h1r : 1 - r = (C.LNR R).card * x :=
    (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
      (by rw [add_comm]; exact hsum)).symm
  split_ifs with hc
  · have hcard : ((C.LNR R).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨c, hc⟩).ne'
    rw [h1r, ENNReal.mul_inv (Or.inl hcard) (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
      ENNReal.mul_inv_cancel hx0 hxt, mul_one]
  · simp

include hP hL hH in
/-- **The uncapped loop halts with probability `1`** (for radii `Rᵢ ≥ W_cut`, so that
`L̃_N ∩ B_R ≠ ∅`). -/
theorem halt_untilLoop_latPropU [StatedStepCosts prim.C] {b : Fin (C.d + 1) → Fin (C.d + 1) → ℤ}
    (hs : latSetupV prim C.P C.mN = some (b, aadj C.N b, etaV C.d C.P.G))
    (R : Fin (C.d + 1) → ℕ) (hR : ∀ i, C.P.Wcut ≤ R i) :
    (Comp.untilLoop (latPropU prim C.P (latBoundsV C.P R (etaV C.d C.P.G)) b (aadj C.N b) C.rN
      R)).outProb (fun _ => True) = 1 := by
  classical
  refine le_antisymm prob_le_one ?_
  refine le_trans ?_ (Comp.sum_outProb_le_halt
    (Comp.meas_untilLoop (meas_latPropU prim C.P _ _ _ _ _)) (C.LNR R))
  have hcard : ((C.LNR R).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (PolyCtx.LNR_card_pos hP hL hH hR).ne'
  rw [Finset.sum_congr rfl fun c hc => by
    rw [← latDrawU_outProb prim C hs R, latDrawU_law prim C hP hL hH R c, ite_eq_left hc],
    Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)]

end Ctx

end Params

/-! ### The uncapped lattice draw's costs -/

namespace Params

variable (prim : Primitives) (P : Params)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

/-- **One uncapped proposal**: expected time `≤ (d+1) C (L+4) + T_det`, space `≤ Sprop` on the
runs that return, results of `≤ 2 + (d+1)(L+2)` bits. -/
theorem latPropU_costs (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ) (r : ℕ) (R : Fin (P.d + 1) → ℕ)
    (η : ℤ) {L E : ℕ} (hN1 : 1 ≤ P.N) (hNL : P.N < 2 ^ L) (hR : ∀ i, R i ≤ P.N + 1)
    (hη0 : 0 ≤ η) (hηN : η ≤ P.N) (hr : r < P.N)
    (hb : ∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L))
    (hA : ∀ j i, (A j i).natAbs < 2 ^ P.Ba prim.C L) (hE : P.EpropOK prim.C L E) :
    (latPropU prim P (latBoundsV P R η) b A r R).expTime ≤
        (((P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (P.d + 1) E : ℕ) : ℝ≥0∞) ∧
      (latPropU prim P (latBoundsV P R η) b A r R).RSpace (P.Sprop prim.C L E : ℕ) ∧
      (latPropU prim P (latBoundsV P R η) b A r R).AllOut fun o =>
        Sized.bits o ≤ 2 + (P.d + 1) * (L + 2) := by
  set K : Fin (P.d + 1) → ℕ := fun i => (latBoundsV P R η i).2
  have hex : ex prim.C L = prim.C * (L + 4) + L + 3 := rfl
  have hC := prim.one_le_C
  have hCL : L + 4 ≤ prim.C * (L + 4) := Nat.le_mul_of_pos_left _ hC
  have hK := P.lgK_le R η hNL hR hη0 hηN
  have hK1 : ∀ i, 1 ≤ K i := fun i => by simp only [K, latBoundsV]; omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hNe : P.N < 2 ^ ex prim.C L := lt_of_lt_of_le hNL (hpow (by omega))
  have hc0 : ∀ s, (c0v P r s).natAbs < 2 ^ ex prim.C L := fun s => by
    unfold c0v; split_ifs
    · exact natAbs_natCast_lt (lt_trans hr hNe)
    · simp
  have hh : ∀ s, ((latBoundsV P R η s).1).natAbs < 2 ^ ex prim.C L := fun s => by
    have := hR s
    have h4 : 2 ^ (L + 2) ≤ 2 ^ ex prim.C L := hpow (by omega)
    have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    simp only [latBoundsV]; omega
  have hRL : ∀ s, R s < 2 ^ (L + 1) := fun s => by
    have := hR s; rw [pow_succ]; omega
  have hu4 : ∀ (u : Fin (P.d + 1) → ℕ), (∀ i, u i < K i) → ∀ s, u s < 2 ^ (L + 4) := fun u hu s =>
    lt_of_lt_of_le (hu s) ((lt_two_pow_lg (K s)).le.trans (hpow (hK s)))
  have hcont : ∀ u : Fin (P.d + 1) → ℕ, (∀ i, u i < K i) →
      ∃ o, DetB (prim.propDetC P.N b A (c0v P r) (fun i => (latBoundsV P R η i).1) R u) o
        (Tdet prim.C (P.d + 1) E) (5 * ((P.d + 1) * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) ∧
        Sized.bits o ≤ 2 + (P.d + 1) * (L + 2) := fun u hu =>
    prim.detB_propDetC P.N b A (c0v P r) _ R u hN1 hNe hb hA hc0 hh
      (fun s => lt_of_lt_of_le (hu4 u hu s) (hpow (by omega))) hE hRL
  have hvec := prim.allOut_drawVecU K hK1
  refine ⟨?_, ?_, ?_⟩
  · unfold latPropU
    refine (Comp.expTime_bind_le (prim.meas_drawVecU _ _)
      (fun u => prim.meas_propDetC _ _ _ _ _ _ _) (prim.expTime_drawVecU_le _ K hK)
      (B := ((Tdet prim.C (P.d + 1) E : ℕ) : ℝ≥0∞)) (fun ω u hu => ?_)).trans
      (by push_cast; rfl)
    obtain ⟨o', hd, -⟩ := hcont u (hvec ω u hu)
    exact (Comp.expTime_le_of_time_le hd.time).trans (by simp)
  · unfold latPropU
    refine Comp.rspace_bind ((prim.rspace_drawVecU _ K hK1 hK).mono ?_) fun ω u hu ω' y hy => ?_
    · have : (P.d + 1) * (L + 4 + 1) ≤ (P.d + 1) * (prim.C * (L + 4) + 1) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      exact_mod_cast (by simp only [Sprop]; omega)
    · obtain ⟨o', hd, -⟩ := hcont u (hvec ω u hu)
      have hbu : Sized.bits u ≤ (P.d + 1) * (L + 5) := by
        have := bits_vec_le (b := L + 5) (v := u) fun s => bits_nat_le (hu4 u (hvec ω u hu) s)
        simpa using this
      have : (P.d + 1) * (L + 5) ≤ 1 + (P.d + 1) * (prim.C * (L + 4) + 1) := by
        have : (P.d + 1) * (L + 5) ≤ (P.d + 1) * (prim.C * (L + 4) + 1) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        omega
      calc (Sized.bits u : ℕ∞) + (prim.propDetC P.N b A (c0v P r)
            (fun i => (latBoundsV P R η i).1) R u).space ω'
          ≤ (((P.d + 1) * (L + 5) : ℕ) : ℕ∞) +
            ((5 * ((P.d + 1) * (E + 1)) + 6 * (E + 1) + prim.C * E + 1 : ℕ) : ℕ∞) :=
            add_le_add (by exact_mod_cast hbu) (hd.space ω')
        _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by simp only [Sprop]; omega)
  · unfold latPropU
    refine Comp.allOut_bind hvec fun u hu => ?_
    obtain ⟨o', hd, hb'⟩ := hcont u hu
    intro ω v hv
    rw [hd.out, Option.some.injEq] at hv
    subst hv; exact hb'

/-- **The uncapped lattice draw's space** on the runs that return: `≤ Slat`, the bound of the
capped draw (`latDraw_costs`). -/
theorem rspace_latDrawU [StatedStepCosts prim.C] (m r : ℕ) (R : Fin (P.d + 1) → ℕ) {L E : ℕ}
    (hN1 : 1 ≤ P.N)
    (hNL : P.N < 2 ^ L) (hL1 : 1 ≤ L) (hd : P.d + 1 ≤ L) (hdN : P.d ≤ P.N) (hG : P.G < 2 ^ L)
    (hE10 : 10 * L + 6 ≤ E) (hR : ∀ i, R i ≤ P.N + 1) (hr : r < P.N)
    (hη0 : 0 ≤ etaV P.d P.G) (hηN : etaV P.d P.G ≤ P.N) (hE : P.EpropOK prim.C L E) :
    (latDrawU prim P m r R).RSpace (P.Slat prim.C L E : ℕ) := by
  have hlg : lg P.N ≤ L := lg_le_of_lt hNL hL1
  have hηL : (etaV P.d P.G).natAbs < 2 ^ L := by omega
  have hS := P.detB_latSetup prim m hN1 hNL hL1 hd hdN hG hE10 hηL
  unfold latDrawU
  refine Comp.rspace_bind ((Comp.rspace_of_space hS.space).mono (by exact_mod_cast (by
    simp only [Slat]; omega))) fun ω st hst ω' y hy => ?_
  rw [hS.out, Option.some.injEq] at hst
  subst hst
  rcases hsv : latSetupV prim P m with _ | ⟨b, A, η⟩
  · rw [hsv] at hy; simp [Comp.out, Comp.diverge] at hy
  obtain ⟨-, -, rfl⟩ := P.latSetupV_some prim hsv
  have hb := P.latSetupV_b_lt prim hlg hsv
  have hA := P.latSetupV_A_lt prim hNL hlg hsv
  have hbb := (prim.lllV_bits P.N _ (P.latSetupV_some prim hsv).1).trans
    (Nat.mul_le_mul_left _ hlg)
  have hBd := P.detB_latBounds prim R (etaV P.d P.G) hNL hR hη0 hηN (E := E) (by omega)
  have hAb : Sized.bits A ≤ (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) :=
    bits_vec_le fun j => bits_vec_le fun i => bits_int_le (hA j i)
  have hηb := bits_int_le hηL
  have hst : Sized.bits (some (b, A, etaV P.d P.G) : Option (LatData P)) ≤
      1 + prim.C * (P.d + 1) ^ 3 * L + (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) +
        (L + 1) := by
    show 1 + (Sized.bits b + (Sized.bits A + Sized.bits (etaV P.d P.G))) ≤ _; omega
  have hKb : Sized.bits (latBoundsV P R (etaV P.d P.G)) ≤ (P.d + 1) * (2 * (E + 1)) := by
    refine bits_vec_le fun i => ?_
    show Sized.bits ((R i : ℤ) + etaV P.d P.G) +
      Sized.bits (2 * ((R i : ℤ) + etaV P.d P.G) + 1).toNat ≤ _
    have := hR i
    have hpE : 2 ^ (L + 4) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
    have h1 := bits_int_le (show ((R i : ℤ) + etaV P.d P.G).natAbs < 2 ^ E by omega)
    have h2 := bits_nat_le (show (2 * ((R i : ℤ) + etaV P.d P.G) + 1).toNat < 2 ^ E by omega)
    omega
  have hlp := P.latPropU_costs prim b A r R _ hN1 hNL hR hη0 hηN hr hb hA hE
  have hloop : (Comp.untilLoop (latPropU prim P (latBoundsV P R (etaV P.d P.G)) b A r R)).RSpace
      ((2 + (P.d + 1) * (L + 2) + P.Sprop prim.C L E : ℕ) : ℕ∞) :=
    Comp.rspace_untilLoop fun T => Comp.rspace_capLoop T (by omega) hlp.2.2 hlp.2.1
  have hcont : (latBounds prim P R (etaV P.d P.G) >>=ᶜ fun hK =>
      Comp.untilLoop (latPropU prim P hK b A r R)).RSpace
      (((P.d + 1) * (2 * (E + 1)) + 1 + (3 * (E + 1) + prim.C * E) +
        (P.d + 1) * (2 * (E + 1)) + ((2 + (P.d + 1) * (L + 2)) + P.Sprop prim.C L E) : ℕ) :
          ℕ∞) := by
    refine Comp.rspace_bind ((Comp.rspace_of_space hBd.space).mono
      (by exact_mod_cast (by omega))) fun ω hK hhK ω'' y hy => ?_
    rw [hBd.out, Option.some.injEq] at hhK
    subst hhK
    calc (Sized.bits (latBoundsV P R (etaV P.d P.G)) : ℕ∞) +
          (Comp.untilLoop (latPropU prim P (latBoundsV P R (etaV P.d P.G)) b A r R)).space ω''
        ≤ (((P.d + 1) * (2 * (E + 1)) : ℕ) : ℕ∞) +
          ((2 + (P.d + 1) * (L + 2) + P.Sprop prim.C L E : ℕ) : ℕ∞) :=
          add_le_add (by exact_mod_cast hKb) (hloop ω'' y hy)
      _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)
  rw [hsv] at hy
  simp only at hy ⊢
  calc (Sized.bits (some (b, A, etaV P.d P.G) : Option (LatData P)) : ℕ∞) +
        (latBounds prim P R (etaV P.d P.G) >>=ᶜ fun hK =>
          Comp.untilLoop (latPropU prim P hK b A r R)).space ω'
      ≤ ((1 + prim.C * (P.d + 1) ^ 3 * L + (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) +
          (L + 1) : ℕ) : ℕ∞) + _ := add_le_add (by exact_mod_cast hst) (hcont ω' y hy)
    _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by simp only [Slat]; omega)

/-- The expected time of the uncapped lattice draw: the set-up, the bounds, and at most two
proposals in expectation. -/
noncomputable abbrev TlatU (C L E : ℕ) : ℕ :=
  P.Tset C L E + ((P.d + 1) * (3 * (C * E ^ 2)) +
    2 * ((P.d + 1) * (C * (L + 4)) + Tdet C (P.d + 1) E))

end Params

namespace Params

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

section Ctx

variable (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)

/-- `∑_{k<T} rᵏ ≤ 2` for `r ≤ 1/4`. -/
theorem geom_le_two {r : ℝ≥0∞} (hr : r ≤ 4⁻¹) (T : ℕ) : ∑ k ∈ Finset.range T, r ^ k ≤ 2 := by
  have h42 : (4 : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 (by norm_num)
  calc ∑ k ∈ Finset.range T, r ^ k ≤ ∑ k ∈ Finset.range T, (2⁻¹ : ℝ≥0∞) ^ k :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ zero_le (hr.trans h42) k
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ k :=
        Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

include hP hL hH in
/-- **The uncapped lattice draw's expected time** (for radii `W_cut ≤ Rᵢ ≤ N + 1`): the set-up,
the bounds, and an expected number of proposals `≤ ∑ rᵏ ≤ 2` (`r ≤ 1/4`, `latPropU_reject`). -/
theorem expTime_latDrawU_le [StatedStepCosts prim.C] (R : Fin (C.d + 1) → ℕ)
    (hRc : ∀ i, C.P.Wcut ≤ R i) {L E : ℕ} (hN1 : 1 ≤ C.P.N) (hNL : C.P.N < 2 ^ L) (hL1 : 1 ≤ L)
    (hd : C.P.d + 1 ≤ L) (hdN : C.P.d ≤ C.P.N) (hG : C.P.G < 2 ^ L) (hE10 : 10 * L + 6 ≤ E)
    (hR : ∀ i, R i ≤ C.P.N + 1) (hr : C.rN < C.P.N) (hη0 : 0 ≤ etaV C.P.d C.P.G)
    (hηN : etaV C.P.d C.P.G ≤ C.P.N) (hE : C.P.EpropOK prim.C L E) :
    (latDrawU prim C.P C.mN C.rN R).expTime ≤ (C.P.TlatU prim.C L E : ℝ≥0∞) := by
  have hlg : lg C.P.N ≤ L := lg_le_of_lt hNL hL1
  have hηL : (etaV C.P.d C.P.G).natAbs < 2 ^ L := by omega
  have hS := C.P.detB_latSetup prim C.mN hN1 hNL hL1 hd hdN hG hE10 hηL
  obtain ⟨b, hs, hg⟩ := lat_setup prim C hP hL hH.1
  have hb := C.P.latSetupV_b_lt prim hlg hs
  have hA := C.P.latSetupV_A_lt prim hNL hlg hs
  have hBd := C.P.detB_latBounds prim R (etaV C.P.d C.P.G) hNL hR hη0 hηN (E := E) (by omega)
  have hlp := C.P.latPropU_costs prim b (aadj C.N b) C.rN R _ hN1 hNL hR hη0 hηN hr hb hA hE
  have hp := meas_latPropU prim C.P (latBoundsV C.P R (etaV C.P.d C.P.G)) b (aadj C.N b) C.rN R
  have hrej := latPropU_reject prim C hP hL hH hg R hRc
  have hloop : (Comp.untilLoop (latPropU prim C.P (latBoundsV C.P R (etaV C.P.d C.P.G)) b
      (aadj C.N b) C.rN R)).expTime ≤
      ((2 * ((C.P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (C.P.d + 1) E) : ℕ) : ℝ≥0∞) := by
    refine Comp.expTime_untilLoop_le hp (halt_untilLoop_latPropU prim C hP hL hH hs R hRc)
      (Filter.Eventually.of_forall fun T => (Comp.expTime_capLoop_props T hp hlp.1).trans ?_)
    calc (((C.P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (C.P.d + 1) E : ℕ) : ℝ≥0∞) *
          ∑ k ∈ Finset.range T, _ ^ k
        ≤ (((C.P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (C.P.d + 1) E : ℕ) : ℝ≥0∞) * 2 := by
          gcongr; exact geom_le_two hrej T
      _ = _ := by push_cast; ring
  unfold latDrawU
  refine (Comp.expTime_bind_le (meas_latSetup prim C.P _) (fun st => by
      rcases st with _ | ⟨b, A, η⟩
      · exact Comp.meas_diverge
      · exact Comp.meas_bind (meas_latBounds prim C.P R η) fun _ =>
          Comp.meas_untilLoop (meas_latPropU prim C.P _ _ _ _ _))
    (Comp.expTime_le_of_time_le hS.time) (B := ((((C.P.d + 1) * (3 * (prim.C * E ^ 2)) +
        2 * ((C.P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (C.P.d + 1) E)) : ℕ) : ℝ≥0∞))
    (fun ω st hst => ?_)).trans (by simp only [TlatU]; push_cast; rfl)
  rw [hS.out, Option.some.injEq] at hst
  subst hst
  rw [hs]
  simp only
  refine (Comp.expTime_bind_le (meas_latBounds prim C.P R _)
    (fun _ => Comp.meas_untilLoop (meas_latPropU prim C.P _ _ _ _ _))
    (Comp.expTime_le_of_time_le hBd.time)
    (B := ((2 * ((C.P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (C.P.d + 1) E) : ℕ) : ℝ≥0∞))
    (fun ω hK hhK => ?_)).trans (by push_cast; rfl)
  rw [hBd.out, Option.some.injEq] at hhK
  subst hhK
  exact hloop

end Ctx

end Params

/-! ### The sampler (PDF p. 30) -/

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost Params

/-- **The uniform zero-error Las Vegas sampler of Lemma 4.2(2)** (PDF pp. 29–30): the radii
`R₀, …, R_d ∼ q̃` (`radiusSampler`), `m_N`, `r_N` (Definition 4.1(2)), then the uncapped lattice
draw (`latDrawU`: the `(3/4)`-LLL set-up and the LLL-box rejection loop run until acceptance, each
coordinate by §2.1's uncapped uniform draw). -/
noncomputable def lapSamplerU [StatedStepCosts prim.C] : Comp C.Vec :=
  C.P.radiusSampler prim >>=ᶜ fun R => C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
    Params.latDrawU prim C.P m r R

theorem meas_lapSamplerU [StatedStepCosts prim.C] : (C.lapSamplerU prim).Meas :=
  Comp.meas_bind (C.P.meas_radiusSampler prim) fun _ => Comp.meas_bind (C.meas_mNC prim) fun _ =>
    Comp.meas_bind (C.meas_rNC prim) fun _ => Params.meas_latDrawU prim C.P _ _ _

variable {C} (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp) (hR : RadiusParams C.P)

include hP hL hH hR in
/-- **The sampler's law is the mixture over the radii** (PDF p. 30). -/
theorem lapSamplerU_outProb [StatedStepCosts prim.C] (Q : C.Vec → Prop) :
    (C.lapSamplerU prim).outProb Q = ∑ R ∈ C.radBox,
      ENNReal.ofReal (C.qR R) * (Params.latDrawU prim C.P C.mN C.rN R).outProb Q := by
  classical
  obtain ⟨hN, hc1, hc3⟩ := ctx_facts hP hL hH
  rw [lapSamplerU, Comp.outProb_bind_out (C.P.meas_radiusSampler prim) fun R =>
    Comp.meas_bind (C.meas_mNC prim) fun _ => Comp.meas_bind (C.meas_rNC prim) fun _ =>
      Params.meas_latDrawU prim C.P _ _ _]
  have hinner : ∀ R, (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDrawU prim C.P m r R).outProb Q =
        (Params.latDrawU prim C.P C.mN C.rN R).outProb Q := fun R => by
    rw [Comp.outProb_det_bind (C.meas_mNC prim) (C.out_mNC prim hN hc1) (fun _ =>
      Comp.meas_bind (C.meas_rNC prim) fun _ => Params.meas_latDrawU prim C.P _ _ _),
      Comp.outProb_det_bind (C.meas_rNC prim) (C.out_rNC prim hN hc3) (fun _ =>
        Params.meas_latDrawU prim C.P _ _ _)]
  simp only [hinner]
  rw [Comp.lintegral_out_eq_sum (C.P.meas_radiusSampler prim) C.radBox (radii_ae prim hR)]
  exact Finset.sum_congr rfl fun R hRb => by rw [radii_law prim hR, ite_eq_left hRb, mul_comm]

include hP hL hH hR in
/-- **The law of the Las Vegas sampler is `P_alg`** (Lemma 4.2(2), PDF p. 29: "outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg`"): `Pr[c̃] = P_alg(c̃)` for every `c̃`. -/
theorem outProb_lapSamplerU [StatedStepCosts prim.C] (c : C.Vec) :
    (C.lapSamplerU prim).outProb (· = c) = ENNReal.ofReal (C.Palg c) := by
  classical
  rw [lapSamplerU_outProb prim hP hL hH hR, Palg, ENNReal.ofReal_sum_of_nonneg fun R hRb =>
    mul_nonneg (qR_nonneg hR hRb) (by split_ifs <;> positivity)]
  refine Finset.sum_congr rfl fun R hRb => ?_
  rw [ENNReal.ofReal_mul (qR_nonneg hR hRb), latDrawU_law prim C hP hL hH R c]
  congr 1
  split_ifs with hc
  · have hn : (0 : ℝ) < (C.LNR R).card := by exact_mod_cast Finset.card_pos.2 ⟨c, hc⟩
    rw [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  · simp

include hP hL hH hR in
/-- **The Las Vegas sampler halts with probability `1`** (Lemma 4.2(2), PDF p. 29: "zero-error
Las Vegas"). -/
theorem halt_lapSamplerU [StatedStepCosts prim.C] :
    (C.lapSamplerU prim).outProb (fun _ => True) = 1 := by
  classical
  refine le_antisymm prob_le_one (le_trans ?_ (Comp.sum_outProb_le_halt
    (C.meas_lapSamplerU prim) C.LNBt))
  rw [Finset.sum_congr rfl fun c _ => outProb_lapSamplerU prim hP hL hH hR c,
    ← ENNReal.ofReal_sum_of_nonneg fun c _ => C.Palg_nonneg hR c, sum_Palg hP hL hH hR,
    ENNReal.ofReal_one]

include hP hL hH in
/-- **The Las Vegas sampler outputs only points of `L̃_N ∩ B̃`** (zero error), on every run that
returns, for `W_max ≤ W`: the radii are `≤ W_max` (`radiusSampler_inv`), the loop accepts only
points of `B_R`, and every proposal lies in the coset of `c̃₀` (`cv_inCoset`). -/
theorem allOut_lapSamplerU [StatedStepCosts prim.C] (hW : C.P.Wm ≤ C.P.W) :
    (C.lapSamplerU prim).AllOut (· ∈ C.LNBt) := by
  classical
  obtain ⟨hN, hc1, hc3⟩ := PolyCtx.ctx_facts hP hL hH
  obtain ⟨b, hs, hg⟩ := Params.lat_setup prim C hP hL hH.1
  unfold lapSamplerU
  refine Comp.allOut_bind (R := fun R => ∀ i, R i ≤ C.P.Wm)
    (fun ω R h => C.P.radiusSampler_inv prim ω R h) fun R hR => ?_
  refine Comp.allOut_det_bind (C.out_mNC prim hN hc1) ?_
  refine Comp.allOut_det_bind (C.out_rNC prim hN hc3) ?_
  unfold Params.latDrawU
  refine Comp.allOut_det_bind (Params.out_latSetup prim C.P _) ?_
  rw [hs]
  refine Comp.allOut_bind_any fun hK => Comp.allOut_untilLoop ?_
  intro ω v hv c hc
  obtain ⟨hcR, u, rfl⟩ := Params.allOut_latPropU prim C.P hK b _ _ R ω v hv c hc
  have hW' : (C.P.Wm : ℤ) ≤ C.P.W := by exact_mod_cast hW
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2
    (abs_le.1 ((hcR i).trans ((by exact_mod_cast hR i : (R i : ℤ) ≤ C.P.Wm).trans hW'))), ?_⟩
  exact (C.InLN_iff_dvd _).2 (LatDraw.cv_inCoset C.N _ _ b _ _ hg.mem (Params.c0_coset C) _)

include hP hL hH hR in
/-- **Lemma 4.2(2), the Las Vegas sampler's expected time** (PDF p. 29: "in expected time …
`(ln N)^{O(1)}`"): `≤ 2^20 (C+1)³ (lg N)^(C+14)`. -/
theorem expTime_lapSamplerU_le [StatedStepCosts prim.C] :
    (C.lapSamplerU prim).expTime ≤
      ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 14) : ℕ) : ℝ≥0∞) := by
  classical
  have hf := lapFacts hP hL hH hR
  obtain ⟨hN, hc1, hc3⟩ := ctx_facts hP hL hH
  have hNL : C.N < 2 ^ lg C.N := lt_two_pow_lg _
  have hL1 : 1 ≤ lg C.N := one_le_lg _
  obtain ⟨c1, c2, c3, c4⟩ := lap_conds prim hf
  have hGL : C.P.G < 2 ^ lg C.N := lt_of_le_of_lt hf.GN hNL
  obtain ⟨m₀, hm, -⟩ := C.detB_mNC prim hf.N1 hNL hL1 hf.g0 hf.g1 c1
  obtain ⟨r₀, hr, hrN⟩ := C.detB_rNC prim hf.N1 hNL hf.g0 hf.g1 hf.hb hf.M hf.W c2
  have hm0 : m₀ = C.mN := Option.some.inj ((hm.out fun _ => false).symm.trans
    (C.out_mNC prim hN hc1 fun _ => false))
  have hr0 : r₀ = C.rN := Option.some.inj ((hr.out fun _ => false).symm.trans
    (C.out_rNC prim hN hc3 fun _ => false))
  subst hm0 hr0
  have hz := C.P.detB_zetaComp prim (L := lg C.N) (E := Ebig prim.C (lg C.N))
    (lt_of_le_of_lt hf.Λ hNL) (lt_of_le_of_lt hf.W hNL) (zeta_cond prim.C hf.p hf.L10)
  have hae : ∀ᵐ ω ∂coinMeasure, ¬ ∀ v ∈ C.radBox, (C.P.radiusSampler prim).out ω ≠ some v :=
    ae_iff.2 (by simpa only [not_not] using radii_ae prim hR)
  unfold lapSamplerU
  refine (Comp.expTime_bind_le_ae (C.P.meas_radiusSampler prim) (fun _ =>
      Comp.meas_bind (C.meas_mNC prim) fun _ => Comp.meas_bind (C.meas_rNC prim) fun _ =>
        Params.meas_latDrawU prim C.P _ _ _)
    (Comp.expTime_le_of_time_le (C.P.time_radiusSampler_le prim hz.time))
    (B := ((3 * (prim.C * Ebig prim.C (lg C.N) ^ 2) : ℕ) : ℝ≥0∞) +
      ((((7 * (prim.C * Ebig prim.C (lg C.N) ^ 2) +
        C.d * (4 * (prim.C * Ebig prim.C (lg C.N) ^ 2)) +
        C.d * (prim.C * Ebig prim.C (lg C.N) ^ 2)) : ℕ) : ℝ≥0∞) +
      (C.P.TlatU prim.C (lg C.N) (Ebig prim.C (lg C.N)) : ℝ≥0∞)))
    (hae.mono fun ω hω R hRo => ?_)).trans ?_
  · have hRb : R ∈ C.radBox := by
      by_contra h
      exact hω fun v hv he => h (Option.some.inj (hRo.symm.trans he) ▸ hv)
    obtain ⟨hRc, hRW⟩ := C.radBox_le hRb
    have hR' : ∀ i, R i ≤ C.N + 1 := fun i => (hRW i).trans (by have := hf.W; omega)
    refine Comp.expTime_bind_le (C.meas_mNC prim) (fun _ => Comp.meas_bind (C.meas_rNC prim)
      fun _ => Params.meas_latDrawU prim C.P _ _ _) ((Comp.expTime_le_of_time_le hm.time).trans
        (by simp)) (fun ω m hmo => ?_)
    rw [hm.out, Option.some.injEq] at hmo
    subst hmo
    refine Comp.expTime_bind_le (C.meas_rNC prim) (fun _ => Params.meas_latDrawU prim C.P _ _ _)
      ((Comp.expTime_le_of_time_le hr.time).trans (by simp)) (fun ω r hro => ?_)
    rw [hr.out, Option.some.injEq] at hro
    subst hro
    exact Params.expTime_latDrawU_le prim C hP hL hH R hRc hf.N1 hNL hL1 hf.dL hf.dN hGL c3 hR'
      hrN hf.η0 hf.ηN c4
  · have key := time_arith prim.C (lg C.N) (lg C.N ^ prim.C) C.d C.P.prec 2
      (Ebig prim.C (lg C.N)) rfl (by have := hf.dL; omega) hf.p (by nlinarith) hL1
      (Nat.one_le_pow _ _ hL1)
    have hpow : lg C.N ^ (prim.C + 14) = lg C.N ^ 14 * lg C.N ^ prim.C := by ring
    rw [hpow]
    simp only [ENat.toENNReal_coe]
    exact_mod_cast key

/-- **Lemma 4.2(2), the Las Vegas sampler's deterministic space** (PDF p. 29: "deterministic space
`(ln N)^{O(1)}`"): every run that returns has space `≤ 2^20 (C+1)² (lg N)^(C+8)` (the cost model
charges `⊤` to a run that never returns). -/
theorem rspace_lapSamplerU_of [StatedStepCosts prim.C] (hf : C.LapFacts) :
    (C.lapSamplerU prim).RSpace
      ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞) := by
  have hNL : C.N < 2 ^ lg C.N := lt_two_pow_lg _
  have hL1 : 1 ≤ lg C.N := one_le_lg _
  obtain ⟨c1, c2, c3, c4⟩ := lap_conds prim hf
  have hGL : C.P.G < 2 ^ lg C.N := lt_of_le_of_lt hf.GN hNL
  obtain ⟨m₀, hm, hmN⟩ := C.detB_mNC prim hf.N1 hNL hL1 hf.g0 hf.g1 c1
  obtain ⟨r₀, hr, hrN⟩ := C.detB_rNC prim hf.N1 hNL hf.g0 hf.g1 hf.hb hf.M hf.W c2
  have hz := C.P.detB_zetaComp prim (L := lg C.N) (E := Ebig prim.C (lg C.N))
    (lt_of_le_of_lt hf.Λ hNL) (lt_of_le_of_lt hf.W hNL) (zeta_cond prim.C hf.p hf.L10)
  set L := lg C.N
  set E := Ebig prim.C L
  have hWm : lg C.P.Wm ≤ L + 1 := lg_le_of_lt (lt_of_le_of_lt hf.Wm (by rw [pow_succ]; omega))
    (by omega)
  have hbm := bits_nat_le (lt_trans hmN hNL)
  have hbr := bits_nat_le (lt_trans hrN hNL)
  have hCp : prim.C * C.P.prec ≤ prim.C * (9 * L) := Nat.mul_le_mul_left _ hf.p
  have hdw : (C.P.d + 1) * (lg C.P.Wm + 1) ≤ (C.P.d + 1) * (L + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hp : C.P.prec ≤ 9 * L := hf.p
  set Slat := C.P.Slat prim.C L E
  have key : (12 * (E + 1) + prim.C * E) + (9 * L + 1) + (C.P.d + 1) * (L + 2) + (L + 2) +
      (36 * L + 2 + prim.C * (9 * L)) + (C.P.d + 1) * (L + 2) +
      (5 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) +
      Slat ≤ 2 ^ 20 * (prim.C + 1) ^ 2 * (L ^ 8 * L ^ prim.C) :=
    space_arith C.P prim.C L (L ^ prim.C) rfl hf.dL (Nat.one_le_pow _ _ hL1)
  obtain ⟨S, hS⟩ : ∃ S, S = (12 * (E + 1) + prim.C * E) + ((C.P.prec + 1) +
      ((C.P.d + 1) * (lg C.P.Wm + 1) + (lg C.P.Wm + 1) + (4 * C.P.prec + 2 +
        prim.C * C.P.prec))) + (C.P.d + 1) * (L + 2) + (5 * (E + 1) + 2 * (prim.C * E)) +
      (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + Slat := ⟨_, rfl⟩
  have htot : S ≤ 2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) := by
    have hpow : lg C.N ^ (prim.C + 8) = L ^ 8 * L ^ prim.C := by ring
    rw [hpow]
    omega
  refine (Comp.rspace_bind (S := (S : ℕ∞))
    (Comp.rspace_of_space fun ω => (C.P.space_radiusSampler_le prim hz.space hf.z ω).trans
    (by exact_mod_cast (by omega))) fun ω R hRo ω' y hy => ?_).mono (by exact_mod_cast htot)
  have hR' : ∀ i, R i ≤ C.N + 1 := fun i => (C.P.radiusSampler_inv prim ω R hRo i).trans hf.Wm
  have hbR : Sized.bits R ≤ (C.P.d + 1) * (L + 2) := bits_vec_le fun i =>
    bits_nat_le (lt_of_le_of_lt (hR' i) (by rw [pow_succ]; omega))
  have hlat := Params.rspace_latDrawU prim C.P m₀ r₀ R hf.N1 hNL hL1 hf.dL hf.dN hGL c3 hR' hrN
    hf.η0 hf.ηN c4
  have hrest : (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDrawU prim C.P m r R).RSpace
      (((5 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) +
        (L + 1) + Slat : ℕ) : ℕ∞) := by
    refine Comp.rspace_bind ((Comp.rspace_of_space hm.space).mono (by exact_mod_cast (by omega)))
      fun ω m hmo ω₁ y₁ hy₁ => ?_
    rw [hm.out, Option.some.injEq] at hmo
    subst hmo
    have hr2 : (C.rNC prim >>=ᶜ fun r => Params.latDrawU prim C.P m₀ r R).RSpace
        (((9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + Slat : ℕ) : ℕ∞) := by
      refine Comp.rspace_bind ((Comp.rspace_of_space hr.space).mono
        (by exact_mod_cast (by omega))) fun ω r hro ω₃ y₃ hy₃ => ?_
      rw [hr.out, Option.some.injEq] at hro
      subst hro
      calc (Sized.bits r₀ : ℕ∞) + (Params.latDrawU prim C.P m₀ r₀ R).space ω₃
          ≤ ((L + 1 : ℕ) : ℕ∞) + (Slat : ℕ∞) :=
            add_le_add (by exact_mod_cast hbr) (hlat ω₃ y₃ hy₃)
        _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)
    calc (Sized.bits m₀ : ℕ∞) + (C.rNC prim >>=ᶜ fun r =>
          Params.latDrawU prim C.P m₀ r R).space ω₁
        ≤ ((L + 1 : ℕ) : ℕ∞) + _ := add_le_add (by exact_mod_cast hbm) (hr2 ω₁ y₁ hy₁)
      _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)
  calc (Sized.bits R : ℕ∞) + (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
        Params.latDrawU prim C.P m r R).space ω'
      ≤ (((C.P.d + 1) * (L + 2) : ℕ) : ℕ∞) + _ :=
        add_le_add (by exact_mod_cast hbR) (hrest ω' y hy)
    _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)

end PolyCtx

end IntegerFactorization
