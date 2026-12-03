import IntegerFactorization.Capped

/-!
# Steps built from the §2.1 primitives (PDF pp. 7–8)

Helpers that the non-skewness test and the box sampler of Lemma 3.6(2) (`Sec3/Lemma362.lean`)
and the later algorithms share, placed before Lemma 3.6 so that the lemma can be stated about
its programs:

* `Comp.Ok`: measurable and returning a value on every coin sequence;
* `Primitives.drawU`: the §2.1 uniform draw on `{0, …, K − 1}` capped at `T` attempts (§2.1,
  PDF p. 8), its law (`outProb_drawU_bind`), expected time (`expTime_drawU_bind_le`) and space
  (`drawU_space_le`);
* `Primitives.divC` (division with remainder), `Primitives.csqrtC` (`⌈√X⌉` by binary search),
  `Primitives.fsqrtC` (`⌊√X⌋`), with their values.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### `Ok`: measurable and returning a value -/

namespace Comp

/-- A computation that is measurable and returns a value on every coin sequence. -/
def Ok {α : Type} (c : Comp α) : Prop := c.Meas ∧ c.Returns

theorem Ok.meas {α : Type} {c : Comp α} (h : c.Ok) : c.Meas := h.1

theorem ok_pure {α : Type} (a : α) : (Comp.pure a).Ok := ⟨meas_pure a, fun _ => rfl⟩

theorem ok_charge {α : Type} (t s : ℕ∞) (a : α) : (Comp.charge t s a).Ok :=
  ⟨meas_charge _ _ _, fun _ => rfl⟩

theorem ok_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Ok)
    (hf : ∀ x, (f x).Ok) : (c >>=ᶜ f).Ok :=
  ⟨meas_bind hc.1 fun x => (hf x).1, returns_bind hc.2 fun x => (hf x).2⟩

end Comp

theorem DetCost.ok_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) : k.run.Ok :=
  ⟨k.meas_run, k.returns_run⟩

namespace LatDraw

/-! ### `⌈√X⌉` by binary search (pure values) -/

/-- Binary search for the least `k` with `X ≤ k²` in `(lo, hi]` (`fuel` only for termination). -/
def csqrtV (X : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, hi => hi
  | f + 1, lo, hi => if hi ≤ lo + 1 then hi else
      if X ≤ ((lo + hi) / 2) * ((lo + hi) / 2) then csqrtV X f lo ((lo + hi) / 2)
      else csqrtV X f ((lo + hi) / 2) hi

theorem csqrtV_spec (X : ℤ) : ∀ (f : ℕ) (lo hi : ℤ), 0 ≤ lo → lo < hi → lo * lo < X →
    X ≤ hi * hi → hi - lo ≤ f + 1 →
    1 ≤ csqrtV X f lo hi ∧ (csqrtV X f lo hi - 1) * (csqrtV X f lo hi - 1) < X ∧
      X ≤ csqrtV X f lo hi * csqrtV X f lo hi
  | 0, lo, hi, h0, hlt, hlo, hhi, hf => by
    simp only [csqrtV]
    have : hi = lo + 1 := by omega
    subst this
    refine ⟨by omega, by simpa using hlo, hhi⟩
  | f + 1, lo, hi, h0, hlt, hlo, hhi, hf => by
    simp only [csqrtV]
    split_ifs with h1 h2
    · have : hi = lo + 1 := by omega
      subst this
      refine ⟨by omega, by simpa using hlo, hhi⟩
    · exact csqrtV_spec X f lo _ h0 (by omega) hlo h2 (by omega)
    · exact csqrtV_spec X f _ hi (by omega) (by omega) (by exact lt_of_not_ge h2) hhi
        (by omega)

/-- One step of the binary search on the bracket `(lo, hi)` (kept once `hi ≤ lo + 1`). -/
def csqrtStep (X : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.2 ≤ s.1 + 1 then s else
    if X ≤ ((s.1 + s.2) / 2) * ((s.1 + s.2) / 2) then (s.1, (s.1 + s.2) / 2)
    else ((s.1 + s.2) / 2, s.2)

theorem foldl_csqrtStep_fixed (X : ℤ) {s : ℤ × ℤ} (hs : s.2 ≤ s.1 + 1) :
    ∀ f : ℕ, (List.replicate f ()).foldl (fun s _ => csqrtStep X s) s = s
  | 0 => rfl
  | f + 1 => by
    rw [List.replicate_succ, List.foldl_cons]
    rw [show csqrtStep X s = s from ite_eq_left hs]
    exact foldl_csqrtStep_fixed X hs f

/-- `f` steps of the binary search compute `csqrtV`. -/
theorem csqrtV_foldl (X : ℤ) : ∀ (f : ℕ) (lo hi : ℤ),
    ((List.replicate f ()).foldl (fun s _ => csqrtStep X s) (lo, hi)).2 = csqrtV X f lo hi
  | 0, _, _ => rfl
  | f + 1, lo, hi => by
    rw [List.replicate_succ, List.foldl_cons, csqrtV]
    by_cases h1 : hi ≤ lo + 1
    · rw [ite_eq_left h1, show csqrtStep X (lo, hi) = (lo, hi) from ite_eq_left h1,
        foldl_csqrtStep_fixed X h1]
    · rw [ite_eq_right h1]
      by_cases h2 : X ≤ (lo + hi) / 2 * ((lo + hi) / 2)
      · rw [ite_eq_left h2, show csqrtStep X (lo, hi) = (lo, (lo + hi) / 2) by
          simp only [csqrtStep]; rw [ite_eq_right h1, ite_eq_left h2]]
        exact csqrtV_foldl X f _ _
      · rw [ite_eq_right h2, show csqrtStep X (lo, hi) = ((lo + hi) / 2, hi) by
          simp only [csqrtStep]; rw [ite_eq_right h1, ite_eq_right h2]]
        exact csqrtV_foldl X f _ _

end LatDraw

namespace Primitives

variable (prim : Primitives)

open LatDraw

/-- A capped uniform draw on `{0, …, K − 1}` (`T ≥ 1` attempts; a `T = 0` cap times out). -/
noncomputable def drawU (K T : ℕ) : Comp (Option ℕ) :=
  if h : 1 ≤ K ∧ 1 ≤ T then (prim.uniformCapped K T h.1 h.2).1 else Comp.pure none

theorem meas_drawU (K T : ℕ) : (prim.drawU K T).Meas := by
  unfold drawU
  split_ifs with h
  · exact (prim.uniformCapped K T h.1 h.2).2.1.1
  · exact Comp.meas_pure _

theorem drawU_eq (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    prim.drawU K T = (prim.uniformCapped K T hK hT).1 := by
  unfold drawU; rw [dite_eq_left_of_eq_true (eq_true ⟨hK, hT⟩)]

theorem returns_drawU (K T : ℕ) : (prim.drawU K T).Returns := by
  unfold drawU
  split_ifs with h
  · intro ω
    obtain ⟨v, hv, -⟩ := (prim.uniformCapped K T h.1 h.2).2.1.2.2 ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · intro ω; rfl

/-- **A capped uniform draw on `{0, …, K − 1}` returns only values `< K`**, on every coin
sequence (§2.1, PDF p. 8: "repeat until `u < K`"; the support clause of
`Primitives.uniformCapped`). -/
theorem drawU_lt (K T : ℕ) : ∀ ω u, (prim.drawU K T).out ω = some (some u) → u < K := by
  intro ω u ho
  unfold drawU at ho
  split_ifs at ho with h
  · exact (prim.uniformCapped K T h.1 h.2).2.2.2.2.1 ω u ho
  · cases ho

/-- Binding the capped uniform draw: average the continuation over `none` (probability `f`) and
`some k`, `k < K` (probability `(1 − f)/K` each). -/
theorem outProb_drawU_bind {β : Type} (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) (Q : β → Prop) :
    (prim.drawU K T >>=ᶜ g).outProb Q =
      (g none).outProb Q * failProb (prim.uniformCapped K T hK hT).1 +
        ∑ k ∈ Finset.range K, (g (some k)).outProb Q *
          ((1 - failProb (prim.uniformCapped K T hK hT).1) / K) := by
  rw [drawU_eq prim K T hK hT, Comp.outProb_bind_out (prim.uniformCapped K T hK hT).2.1.1 hg,
    prim.lintegral_uniform K T hK hT]

/-- Expected time across the capped uniform draw: the draw's `C lg K` plus a bound `B` on the
continuation at a timeout and at every value `k < K`. -/
theorem expTime_drawU_bind_le {β : Type} (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) {B : ℝ≥0∞}
    (hB : ∀ o, (∀ k, o = some k → k < K) → (g o).expTime ≤ B) :
    (prim.drawU K T >>=ᶜ g).expTime ≤ ((prim.C * lg K : ℕ) : ℝ≥0∞) + B := by
  obtain ⟨⟨hm, he, -⟩, -, -⟩ := (prim.uniformCapped K T hK hT).2
  rw [drawU_eq prim K T hK hT, Comp.expTime_bind hm hg]
  refine add_le_add he ?_
  rw [Comp.lintegral_elim_fst _ (fun o => (g o).expTime), prim.lintegral_uniform K T hK hT]
  set f := failProb (prim.uniformCapped K T hK hT).1
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  calc (g none).expTime * f + ∑ k ∈ Finset.range K, (g (some k)).expTime * ((1 - f) / K)
      ≤ B * f + ∑ _k ∈ Finset.range K, B * ((1 - f) / K) := by
        gcongr with k hk
        · exact hB none (fun _ h => by cases h)
        · exact hB (some k) (fun j h => by cases h; exact Finset.mem_range.1 hk)
    _ = B * (f + (1 - f)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
          ENNReal.mul_div_cancel hK0 (ENNReal.natCast_ne_top K), mul_add]
    _ ≤ B := by
        have hf : f ≤ 1 := prob_le_one
        rw [add_tsub_cancel_of_le hf, mul_one]

theorem ok_subC (a b : ℤ) : (prim.subC a b).Ok := DetCost.ok_run _

theorem ok_drawU (K T : ℕ) : (prim.drawU K T).Ok := ⟨prim.meas_drawU K T, prim.returns_drawU K T⟩

/-- The capped uniform draw's space and its value's size are `≤ C lg K`. -/
theorem drawU_space_le {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (ω : ℕ → Bool) :
    (prim.drawU K T).space ω ≤ ((prim.C * lg K : ℕ) : ℕ∞) ∧
      ∀ v, (prim.drawU K T).out ω = some v → Sized.bits v ≤ prim.C * lg K := by
  rw [prim.drawU_eq K T hK hT]
  obtain ⟨v, hv, hb, hs⟩ := (prim.uniformCapped K T hK hT).2.1.2.2 ω
  exact ⟨hs, fun v' hv' => by rw [hv] at hv'; cases hv'; exact hb⟩

/-- `(a div b, a mod b)` (`Int.ediv`, `Int.emod`) by the §2.1 `divmod` (§2.1, PDF p. 7:
"division with remainder … in `O(n²)` bit operations and `O(n)` space"); `b = 0` returns
`(0, a)` (Lean's `a / 0`, `a % 0`). The zero test of `b` is not charged. -/
noncomputable def divC (a b : ℤ) : Comp (ℤ × ℤ) :=
  if h : b = 0 then Comp.pure (0, a) else (prim.divmod a b h).run

theorem ok_divC (a b : ℤ) : (prim.divC a b).Ok := by
  unfold divC
  split
  · exact Comp.ok_pure _
  · exact DetCost.ok_run _

theorem out_divC (a b : ℤ) (ω : ℕ → Bool) : (prim.divC a b).out ω = some (a / b, a % b) := by
  unfold divC
  by_cases h : b = 0
  · subst h; simp [Comp.out, Comp.pure]
  · simp [h, DetCost.out_run]

/-- One pass of the binary search for `⌈√X⌉` on the bracket `(lo, hi)`: `mid = (lo + hi) div 2`
by `add` and `divmod`, `mid²` by `mul` (§2.1), and the bracket becomes `(lo, mid)` or `(mid, hi)`;
a finished bracket (`hi ≤ lo + 1`) is kept, at no cost. The comparisons `hi ≤ lo + 1` and
`X ≤ mid²` are not charged (the paper charges no comparison). -/
noncomputable def csqrtPass (X : ℤ) (_ : Unit) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  if s.2 ≤ s.1 + 1 then Comp.pure s else
  (prim.add s.1 s.2).run >>=ᶜ fun t => (prim.divmod t 2 (by norm_num)).run >>=ᶜ fun qr =>
  (prim.mul qr.1 qr.1).run >>=ᶜ fun sq =>
    Comp.pure (if X ≤ sq then (s.1, qr.1) else (qr.1, s.2))

/-- The binary search for `⌈√X⌉` with at most `f` passes, as an overwrite loop (`Comp.iterate`)
whose state, the bracket `(lo, hi)`, is overwritten at each pass (`csqrtPass`); the result is the
final `hi`. The loop counter is not charged. -/
noncomputable def csqrtC (X : ℤ) (f : ℕ) (lo hi : ℤ) : Comp ℤ :=
  Comp.iterate (prim.csqrtPass X) (List.replicate f ()) (lo, hi) >>=ᶜ fun s => Comp.pure s.2

theorem out_csqrtPass (X : ℤ) (u : Unit) (s : ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.csqrtPass X u s).out ω = some (csqrtStep X s) := by
  unfold csqrtPass csqrtStep
  by_cases h1 : s.2 ≤ s.1 + 1
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rfl

theorem meas_csqrtPass (X : ℤ) (u : Unit) (s : ℤ × ℤ) : (prim.csqrtPass X u s).Meas := by
  unfold csqrtPass
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _)
      fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem out_csqrtC (X : ℤ) : ∀ (f : ℕ) (lo hi : ℤ) (ω : ℕ → Bool),
    (prim.csqrtC X f lo hi).out ω = some (csqrtV X f lo hi) := by
  intro f lo hi ω
  rw [csqrtC, Comp.out_bind,
    Comp.out_iterate_foldl _ (fun _ s => csqrtStep X s) (prim.out_csqrtPass X), Option.bind_some,
    ← csqrtV_foldl X f lo hi]
  rfl

theorem meas_csqrtC (X : ℤ) : ∀ (f : ℕ) (lo hi : ℤ), (prim.csqrtC X f lo hi).Meas :=
  fun _ _ _ => Comp.meas_bind (Comp.meas_iterate _ (prim.meas_csqrtPass X) _ _) fun _ =>
    Comp.meas_pure _

/-- `⌊√X⌋` for `X ≥ 1`: `c = ⌈√X⌉` by the binary search `csqrtC` (lower end `0`), then `c²`
(`mul`) and, if `c² > X`, `c − 1` (subtraction); `X ≤ 0` gives `0`. The comparisons are not
charged. The paper states no cost for this step. -/
noncomputable def fsqrtC (X : ℤ) : Comp ℤ :=
  if X ≤ 0 then Comp.pure 0 else
    prim.csqrtC X X.toNat 0 X >>=ᶜ fun c => (prim.mul c c).run >>=ᶜ fun c2 =>
      if c2 ≤ X then Comp.pure c else prim.subC c 1

theorem ok_fsqrtC (X : ℤ) : (prim.fsqrtC X).Ok := by
  unfold fsqrtC
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind ⟨prim.meas_csqrtC _ _ _ _,
      Comp.returns_of_out (prim.out_csqrtC _ _ _ _)⟩ fun _ => ?_
    refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact prim.ok_subC _ _

/-- `⌊√X⌋` (`0` for `X ≤ 0`). -/
theorem out_fsqrtC (X : ℤ) (ω : ℕ → Bool) :
    (prim.fsqrtC X).out ω = some (Nat.sqrt X.toNat : ℤ) := by
  unfold fsqrtC
  split_ifs with h0
  · have : X.toNat = 0 := Int.toNat_eq_zero.2 h0
    simp [Comp.out, Comp.pure, this]
  push Not at h0
  obtain ⟨h1, h2, h3⟩ := LatDraw.csqrtV_spec X X.toNat 0 X le_rfl h0 (by simpa using h0)
    (by nlinarith) (by omega)
  set c := LatDraw.csqrtV X X.toNat 0 X with hc
  simp only [Comp.out_bind, prim.out_csqrtC, ← hc, Option.bind_some, DetCost.out_run]
  -- the value `r` satisfies `r² ≤ X < (r+1)²`
  have key : ∀ r : ℤ, 0 ≤ r → r * r ≤ X → X < (r + 1) * (r + 1) →
      r = (Nat.sqrt X.toNat : ℤ) := by
    intro r hr0 hr1 hr2
    have hX : (X.toNat : ℤ) = X := Int.toNat_of_nonneg h0.le
    have e1 : r.toNat * r.toNat ≤ X.toNat := by
      have : ((r.toNat * r.toNat : ℕ) : ℤ) ≤ (X.toNat : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hr0, hX]; exact hr1
      exact_mod_cast this
    have e2 : X.toNat < (r.toNat + 1) * (r.toNat + 1) := by
      have : (X.toNat : ℤ) < ((((r.toNat + 1) * (r.toNat + 1)) : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hr0, hX]; exact hr2
      exact_mod_cast this
    have := Nat.eq_sqrt.2 ⟨e1, e2⟩
    rw [← this, Int.toNat_of_nonneg hr0]
  split_ifs with h4
  · simp only [Comp.out, Comp.pure, Option.map_some]
    congr 1
    exact key c (by omega) h4 (by nlinarith)
  · simp only [out_subC]
    congr 1
    exact key (c - 1) (by nlinarith) (by nlinarith) (by simp; omega)

/-- Integrating against the output of the uncapped §2.1 uniform draw on `{0, …, K − 1}`
(`uniformUncapped`): it returns some `k < K` almost surely, each with probability `1/K`. -/
theorem lintegral_uniformUncapped (K : ℕ) (hK : 1 ≤ K) (h : ℕ → ℝ≥0∞) :
    ∫⁻ ω, ((prim.uniformUncapped K hK).1.out ω).elim 0 h ∂coinMeasure =
      ∑ k ∈ Finset.range K, h k * (K : ℝ≥0∞)⁻¹ := by
  obtain ⟨hm, -, -, -, hs⟩ := (prim.uniformUncapped K hK).2
  have hsum : ∑ k ∈ Finset.range K, (prim.uniformUncapped K hK).1.outProb (· = k) = 1 := by
    rw [Finset.sum_congr rfl fun k hk => hs k (Finset.mem_range.1 hk), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (show K ≠ 0 by omega))
      (ENNReal.natCast_ne_top K)
  rw [Comp.lintegral_out_eq_sum hm _ (Comp.ae_mem_of_sum hm _ hsum)]
  exact Finset.sum_congr rfl fun k hk => by rw [hs k (Finset.mem_range.1 hk)]

/-- Binding the uncapped uniform draw: average the continuation over `k < K`, weight `1/K`. -/
theorem outProb_uniformUncapped_bind {β : Type} (K : ℕ) (hK : 1 ≤ K) {g : ℕ → Comp β}
    (hg : ∀ k, (g k).Meas) (Q : β → Prop) :
    ((prim.uniformUncapped K hK).1 >>=ᶜ g).outProb Q =
      ∑ k ∈ Finset.range K, (g k).outProb Q * (K : ℝ≥0∞)⁻¹ := by
  rw [Comp.outProb_bind_out (prim.uniformUncapped K hK).2.1 hg,
    prim.lintegral_uniformUncapped K hK]

end Primitives

end IntegerFactorization
