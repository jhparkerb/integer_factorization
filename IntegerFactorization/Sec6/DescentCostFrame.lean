import IntegerFactorization.Sec6.CostFrameC
import IntegerFactorization.Sec6.BoxCost
import IntegerFactorization.Sec6.LapSamplerCost

/-!
# Counted cost bounds for `DescentTree` (Lemma 4.6(1); PDF pp. 40, 47, 49)

Step 4 of the proof of Theorem 1.1 (PDF p. 49) bounds the expected time of the descent trees by
counting: "each visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at most
`T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N`
integers in `[2, N^{1/10}]` per trial"; Step 2 (PDF p. 47) bounds the workspace by the stack:
"Each `DescentTree` call uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame".

The judgment `Comp.Cst V S₂ T c a k n Q` records such counts: `c` is measurable, its expected time
is at most `a` units `V` plus `k` calls of expected time `S₂` (the recursive `Factor` on
`[2, N^{1/10}]`), and on every coin sequence it halts with an output satisfying `Q` in space at
most `n` units `V` plus the space `T` of one `Factor` call. Counts add along `bind` (time) and
take the maximum of the held values plus the continuation (space), as `Comp.bind` charges; the
overwrite loop `Comp.iterate` multiplies the time counts by the number of passes and takes the
maximum of the space counts (`cst_iterate`).

The output property `Q` holds on **every** coin sequence (`Comp.SB`), so a continuation is only
ever run on outputs satisfying `Q`; this is what lets `Cst.bind` need the continuation's bounds
(and its measurability) only there (`bind_congr_allOut`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-! ### Continuations only matter on the outputs -/

theorem bind_congr_allOut [Sized α] {c : Comp α} {f f' : α → Comp β} {Q : α → Prop}
    (hQ : c.AllOut Q) (h : ∀ x, Q x → f x = f' x) : (c >>=ᶜ f) = (c >>=ᶜ f') := by
  funext ω
  simp only [Comp.bind]
  rcases hc : c (evens ω) with _ | ⟨x, q⟩
  · rfl
  · have hx : Q x := hQ (evens ω) x (by simp [Comp.out, hc])
    simp only [Option.bind_some, h x hx]

theorem seqWith_congr_allOut {k : α → Cost → Cost → Cost} {c : Comp α} {f f' : α → Comp β}
    {Q : α → Prop} (hQ : c.AllOut Q) (h : ∀ x, Q x → f x = f' x) :
    seqWith k c f = seqWith k c f' := by
  funext ω
  simp only [seqWith_eq, seqRest]
  rcases hc : c (evens ω) with _ | ⟨x, q⟩
  · rfl
  · have hx : Q x := hQ (evens ω) x (by simp [Comp.out, hc])
    simp only [Option.bind_some, h x hx]

theorem expTime_congr_time {c c' : Comp α} (h : ∀ ω, c.time ω = c'.time ω) :
    c.expTime = c'.expTime := by
  unfold expTime; simp_rw [h]

/-- The computation that diverges everywhere (used only to complete a continuation off the
outputs). -/
def never : Comp α := fun _ => none

theorem meas_never : (never : Comp α).Meas := meas_of_const _

/-! ### The judgment -/

/-- **Counted cost bound.** `c` is measurable; its expected time is at most `a · V + k · S₂`; on
every coin sequence it halts with an output satisfying `Q` in space at most `n · V + T`. -/
def Cst (V : ℕ) (S₂ : ℝ≥0∞) (T : ℕ∞) (c : Comp α) (a k n : ℕ) (Q : α → Prop) : Prop :=
  c.Meas ∧ c.expTime ≤ ((a * V : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) * S₂ ∧
    c.SB (((n * V : ℕ) : ℕ∞) + T) Q

variable {V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

theorem Cst.meas {c : Comp α} {a k n : ℕ} {Q : α → Prop} (h : c.Cst V S₂ T a k n Q) : c.Meas :=
  h.1

theorem Cst.allOut {c : Comp α} {a k n : ℕ} {Q : α → Prop} (h : c.Cst V S₂ T a k n Q) :
    c.AllOut Q := h.2.2.allOut

theorem Cst.tb {c : Comp α} {a k n : ℕ} {Q : α → Prop} (h : c.Cst V S₂ T a k n Q) :
    c.TB (((a * V : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) * S₂) Q :=
  ⟨h.1, h.2.1, aeOut_of_allOut h.allOut⟩

theorem Cst.sb {c : Comp α} {a k n : ℕ} {Q : α → Prop} (h : c.Cst V S₂ T a k n Q) :
    c.SB (((n * V : ℕ) : ℕ∞) + T) Q := h.2.2

theorem Cst.mono {c : Comp α} {a k n a' k' n' : ℕ} {Q Q' : α → Prop}
    (h : c.Cst V S₂ T a k n Q) (ha : a ≤ a') (hk : k ≤ k') (hn : n ≤ n')
    (hQ : ∀ x, Q x → Q' x) : c.Cst V S₂ T a' k' n' Q' := by
  refine ⟨h.1, h.2.1.trans ?_, h.2.2.mono ?_ hQ⟩
  · gcongr
  · gcongr

theorem Cst.weaken {c : Comp α} {a k n : ℕ} {Q Q' : α → Prop} (h : c.Cst V S₂ T a k n Q)
    (hQ : ∀ x, Q x → Q' x) : c.Cst V S₂ T a k n Q' := h.mono le_rfl le_rfl le_rfl hQ

theorem Cst.and_allOut {c : Comp α} {a k n : ℕ} {Q Q' : α → Prop} (h : c.Cst V S₂ T a k n Q)
    (h' : c.AllOut Q') : c.Cst V S₂ T a k n fun x => Q x ∧ Q' x :=
  ⟨h.1, h.2.1, h.2.2.and_allOut h'⟩

/-- An output property known on every coin sequence, added to a bound proved without it. -/
theorem Cst.of_allOut {c : Comp α} {a k n : ℕ} {Q : α → Prop} (h' : c.AllOut Q)
    (h : c.Cst V S₂ T a k n fun _ => True) : c.Cst V S₂ T a k n Q :=
  (h.and_allOut h').weaken fun _ h => h.2

theorem cst_pure {x : α} {Q : α → Prop} (h : Q x) : (Comp.pure x).Cst V S₂ T 0 0 0 Q := by
  refine ⟨meas_pure x, by rw [expTime_pure]; exact zero_le, fun ω => ⟨x, ⟨0, 0⟩, rfl, h, ?_⟩⟩
  exact zero_le

theorem cst_pure_any {x : α} {Q : α → Prop} (h : Q x) {a k n : ℕ} :
    (Comp.pure x).Cst V S₂ T a k n Q :=
  (cst_pure h).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) fun _ h => h

theorem cst_pure_eq {x : α} {a k n : ℕ} : (Comp.pure x).Cst V S₂ T a k n (· = x) :=
  cst_pure_any (Q := (· = x)) rfl

theorem cst_charge (t s : ℕ) (x : α) {a n : ℕ} (ht : t ≤ a * V) (hs : s ≤ n * V) :
    (Comp.charge t s x).Cst V S₂ T a 0 n (· = x) := by
  refine ⟨meas_charge _ _ _, ?_, fun ω => ⟨x, ⟨t, s⟩, rfl, rfl, ?_⟩⟩
  · simp only [expTime, time, charge, Option.elim_some, lintegral_const, measure_univ, mul_one,
      Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast ht
  · show ((s : ℕ) : ℕ∞) ≤ ((n * V : ℕ) : ℕ∞) + T
    exact le_add_right (by exact_mod_cast hs)

theorem DetCost.cst {v : α} [Sized α] {t s : ℕ} (k : DetCost v t s) {a n : ℕ} (ht : t ≤ a * V)
    (hs : s ≤ n * V) : k.run.Cst V S₂ T a 0 n (· = v) :=
  cst_charge _ _ _ (k.time_le.trans ht) (k.space_le.trans hs)

/-- A deterministic step with every-ω bounds (`DetB`, Sec6/LapSamplerCost.lean). -/
theorem DetB.cst {c : Comp α} {v : α} {t s : ℕ} (hm : c.Meas) (h : DetB c v t s) {a n : ℕ}
    (ht : t ≤ a * V) (hs : s ≤ n * V) : c.Cst V S₂ T a 0 n (· = v) := by
  refine ⟨hm, ?_, fun ω => ?_⟩
  · refine (expTime_le_of_time_le (t := (t : ℕ∞)) h.time).trans ?_
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact_mod_cast ht
  · obtain ⟨q, hq, -, hqs⟩ := h.eq_some ω
    exact ⟨v, q, hq, rfl, le_add_right (hqs.trans (by exact_mod_cast hs))⟩

/-- **Across a bind**: times add; the space is the maximum of the first part's and (held value
plus continuation). The continuation is needed only on the outputs. -/
theorem Cst.bind [Sized α] {c : Comp α} {f : α → Comp β} {a₁ k₁ n₁ a₂ k₂ n₂ m : ℕ}
    {Q : α → Prop} {R : β → Prop} (hc : c.Cst V S₂ T a₁ k₁ n₁ Q)
    (hb : ∀ x, Q x → Sized.bits x ≤ m * V) (hf : ∀ x, Q x → (f x).Cst V S₂ T a₂ k₂ n₂ R) :
    (c >>=ᶜ f).Cst V S₂ T (a₁ + a₂) (k₁ + k₂) (max n₁ (m + n₂)) R := by
  classical
  set f' : α → Comp β := fun x => if Q x then f x else never with hf'
  have hff : (c >>=ᶜ f) = (c >>=ᶜ f') :=
    bind_congr_allOut hc.allOut fun x hx => by simp [f', hx]
  have hfm : ∀ x, (f' x).Meas := fun x => by
    by_cases hx : Q x
    · rw [show f' x = f x from ite_eq_left hx]; exact (hf x hx).1
    · rw [show f' x = never from ite_eq_right hx]; exact meas_never
  have htb := TB.bind hc.tb hfm (fun x hx => by
    rw [show f' x = f x from ite_eq_left hx]; exact (hf x hx).tb)
  refine ⟨hff ▸ htb.1, hff ▸ htb.2.1.trans (le_of_eq ?_), ?_⟩
  · push_cast; ring
  · refine SB.bind hc.sb ?_ fun x hx => ⟨_, ?_, (hf x hx).sb⟩
    · gcongr; exact le_max_left _ _
    · rw [← add_assoc]
      gcongr
      have h1 := hb x hx
      have h2 : m * V + n₂ * V ≤ max n₁ (m + n₂) * V := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (le_max_right _ _)
      exact_mod_cast (show Sized.bits x + n₂ * V ≤ max n₁ (m + n₂) * V by omega)

/-- `Cst.bind` with the counts stated by the caller. -/
theorem Cst.bind_le [Sized α] {c : Comp α} {f : α → Comp β} {a₁ k₁ n₁ a₂ k₂ n₂ m a k n : ℕ}
    {Q : α → Prop} {R : β → Prop} (hc : c.Cst V S₂ T a₁ k₁ n₁ Q)
    (hb : ∀ x, Q x → Sized.bits x ≤ m * V) (hf : ∀ x, Q x → (f x).Cst V S₂ T a₂ k₂ n₂ R)
    (ha : a₁ + a₂ ≤ a) (hk : k₁ + k₂ ≤ k) (hn : n₁ ≤ n) (hn' : m + n₂ ≤ n) :
    (c >>=ᶜ f).Cst V S₂ T a k n R :=
  (hc.bind hb hf).mono ha hk (max_le hn hn') fun _ h => h

/-- `Cst.bind` in budget form: the continuation gets what is left of the counts `(a, k, n)`. -/
theorem Cst.bind_sub [Sized α] {c : Comp α} {f : α → Comp β} {a₁ k₁ n₁ m a k n : ℕ}
    {Q : α → Prop} {R : β → Prop} (hc : c.Cst V S₂ T a₁ k₁ n₁ Q)
    (hb : ∀ x, Q x → Sized.bits x ≤ m * V)
    (hf : ∀ x, Q x → (f x).Cst V S₂ T (a - a₁) (k - k₁) (n - m) R)
    (ha : a₁ ≤ a) (hk : k₁ ≤ k) (hn : n₁ ≤ n) (hm : m ≤ n) : (c >>=ᶜ f).Cst V S₂ T a k n R :=
  (hc.bind hb hf).mono (by omega) (by omega) (max_le hn (by omega)) fun _ h => h

/-- `Cst.bind_sub` on a deterministic first part. -/
theorem Cst.bind_det_sub [Sized α] {c : Comp α} {f : α → Comp β} {v : α} {a₁ n₁ m a k n : ℕ}
    {R : β → Prop} (hc : c.Cst V S₂ T a₁ 0 n₁ (· = v)) (hb : Sized.bits v ≤ m * V)
    (hf : (f v).Cst V S₂ T (a - a₁) k (n - m) R) (ha : a₁ ≤ a) (hn : n₁ ≤ n) (hm : m ≤ n) :
    (c >>=ᶜ f).Cst V S₂ T a k n R :=
  hc.bind_sub (fun x hx => hx ▸ hb) (fun x hx => hx ▸ by simpa using hf) ha (Nat.zero_le _) hn hm

/-- A bind on a deterministic first part: the continuation at its value. -/
theorem Cst.bind_det [Sized α] {c : Comp α} {f : α → Comp β} {v : α} {a₁ n₁ a₂ k₂ n₂ m : ℕ}
    {R : β → Prop} (hc : c.Cst V S₂ T a₁ 0 n₁ (· = v)) (hb : Sized.bits v ≤ m * V)
    (hf : (f v).Cst V S₂ T a₂ k₂ n₂ R) :
    (c >>=ᶜ f).Cst V S₂ T (a₁ + a₂) k₂ (max n₁ (m + n₂)) R := by
  have := hc.bind (fun x hx => hx ▸ hb) (fun x hx => hx ▸ hf)
  simpa using this

/-! ### The overwrite loop -/

/-- One pass of the overwrite loop, then the rest: the state `s` is held during the pass, the
pass's result is overwritten by the rest. -/
theorem Cst.iter_cons {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} {x : γ} {xs : List γ}
    {s : σ} {a₁ k₁ n₁ a₂ k₂ n₂ m : ℕ} {Q R : σ → Prop} (hc : (step x s).Cst V S₂ T a₁ k₁ n₁ Q)
    (hb : Sized.bits s ≤ m * V) (hf : ∀ s', Q s' → (iterate step xs s').Cst V S₂ T a₂ k₂ n₂ R) :
    (iterate step (x :: xs) s).Cst V S₂ T (a₁ + a₂) (k₁ + k₂) (max (m + n₁) n₂) R := by
  classical
  set f' : σ → Comp σ := fun s' => if Q s' then iterate step xs s' else never
  have hfm : ∀ s', (f' s').Meas := fun s' => by
    by_cases h' : Q s'
    · rw [show f' s' = iterate step xs s' from ite_eq_left h']; exact (hf s' h').1
    · rw [show f' s' = never from ite_eq_right h']; exact meas_never
  have hm : (iterate step (x :: xs) s).Meas := by
    rw [iterate_cons, seqWith_congr_allOut hc.allOut (f' := f') fun s' h' => by simp [f', h']]
    exact meas_seqWith _ hc.1 hfm
  have hff : (step x s >>=ᶜ iterate step xs) = (step x s >>=ᶜ f') :=
    bind_congr_allOut hc.allOut fun s' h' => by simp [f', h']
  have htb := TB.bind hc.tb hfm (fun s' h' => by
    rw [show f' s' = iterate step xs s' from ite_eq_left h']; exact (hf s' h').tb)
  refine ⟨hm, ?_, fun ω => ?_⟩
  · rw [expTime_congr_time (time_iterate_eq_bind step x xs s), hff]
    refine htb.2.1.trans (le_of_eq ?_)
    push_cast; ring
  · obtain ⟨s', q, h1, h2, h3⟩ := hc.sb (evens ω)
    obtain ⟨s'', q', g1, g2, g3⟩ := (hf s' h2).sb (odds ω)
    refine ⟨s'', overCost s s' q q', ?_, g2, ?_⟩
    · simp [iterate_cons, seqWith_eq, seqRest, h1, g1]
    · refine max_le ?_ (g3.trans ?_)
      · calc (Sized.bits s : ℕ∞) + q.space ≤ ((m * V : ℕ) : ℕ∞) + (((n₁ * V : ℕ) : ℕ∞) + T) :=
              add_le_add (by exact_mod_cast hb) h3
          _ = (((m + n₁) * V : ℕ) : ℕ∞) + T := by push_cast; ring
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · gcongr; exact le_max_right _ _

/-- **The overwrite loop, invariant indexed by the remaining passes**: a pass on `x` from a state
satisfying `I (x :: xs)` lands in `I xs`, with counts `(a, k, n)`; states satisfying any `I xs`
fit in `m` units. -/
theorem cst_iterate_gen {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (I : List γ → σ → Prop) {a k n m : ℕ} (hb : ∀ xs s, I xs s → Sized.bits s ≤ m * V)
    (h : ∀ x xs s, I (x :: xs) s → (step x s).Cst V S₂ T a k n (I xs)) :
    ∀ (xs : List γ) (s : σ), I xs s →
      (iterate step xs s).Cst V S₂ T (xs.length * a) (xs.length * k) (m + n) (I []) := by
  classical
  intro xs
  induction xs with
  | nil =>
    intro s hs
    rw [iterate_nil]
    exact (cst_pure hs).mono (by simp) (by simp) (Nat.zero_le _) fun _ h => h
  | cons x xs ih =>
    intro s hs
    have hc := h x xs s hs
    set f' : σ → Comp σ := fun s' => if I xs s' then iterate step xs s' else never
    have hfm : ∀ s', (f' s').Meas := fun s' => by
      by_cases h' : I xs s'
      · rw [show f' s' = iterate step xs s' from ite_eq_left h']; exact (ih s' h').1
      · rw [show f' s' = never from ite_eq_right h']; exact meas_never
    have hm : (iterate step (x :: xs) s).Meas := by
      rw [iterate_cons, seqWith_congr_allOut hc.allOut (f' := f') fun s' h' => by
        simp [f', h']]
      exact meas_seqWith _ hc.1 hfm
    have hb' := hc.bind (fun s' h' => hb xs s' h') (fun s' h' => ih s' h')
    refine ⟨hm, ?_, fun ω => ?_⟩
    · rw [expTime_congr_time (time_iterate_eq_bind step x xs s)]
      refine hb'.2.1.trans (le_of_eq ?_)
      simp only [List.length_cons]
      push_cast; ring
    · obtain ⟨s', q, h1, h2, h3⟩ := hc.sb (evens ω)
      obtain ⟨s'', q', g1, g2, g3⟩ := (ih s' h2).sb (odds ω)
      refine ⟨s'', overCost s s' q q', ?_, g2, ?_⟩
      · simp [iterate_cons, seqWith_eq, seqRest, h1, g1]
      · refine max_le ?_ g3
        calc (Sized.bits s : ℕ∞) + q.space ≤ ((m * V : ℕ) : ℕ∞) + (((n * V : ℕ) : ℕ∞) + T) :=
              add_le_add (by exact_mod_cast hb _ s hs) h3
          _ = (((m + n) * V : ℕ) : ℕ∞) + T := by push_cast; ring

/-- **The overwrite loop**: passes from states satisfying `I` keep `I`, with counts `(a, k, n)`,
and states fit in `m` units: the loop has counts `(|xs| a, |xs| k, m + n)`. -/
theorem cst_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (I : σ → Prop)
    {a k n m : ℕ} (hb : ∀ s, I s → Sized.bits s ≤ m * V)
    (h : ∀ x s, I s → (step x s).Cst V S₂ T a k n I) :
    ∀ (xs : List γ) (s : σ), I s →
      (iterate step xs s).Cst V S₂ T (xs.length * a) (xs.length * k) (m + n) I :=
  cst_iterate_gen (fun _ s => I s) (fun _ s hs => hb s hs) (fun x _ s hs => h x s hs)

/-! ### `Factor` calls -/

/-- One call of the recursive `Factor` with expected time `≤ S₂` and space `≤ T`. -/
theorem cst_fac {c : Comp α} {v : α} (hc : c.Meas ∧ c.Halts) (ht : c.expTime ≤ S₂)
    (hs : c.worstSpace ≤ T) (hv : c.AllOut (· = v)) : c.Cst V S₂ T 0 1 0 (· = v) := by
  refine ⟨hc.1, by simpa using ht, fun ω => ?_⟩
  obtain ⟨⟨x, q⟩, hx⟩ := Option.isSome_iff_exists.1 (hc.2 ω)
  refine ⟨x, q, hx, hv ω x (by simp [Comp.out, hx]), ?_⟩
  have : c.space ω ≤ T := (le_iSup (fun ω => c.space ω) ω).trans hs
  simp only [Comp.space, hx, Option.elim_some] at this
  simpa using this

/-! ### The combinators of `DescentTree` -/

/-- **The capped loop** (`capLoop`, §2.1 and PDF p. 45): `T_c` proposals at most. -/
theorem cst_capLoop [Sized α] (Tc : ℕ) {prop : Comp (Option (Option α))} {a k n m : ℕ}
    (I : Option (Option α) → Prop) (hI : I (some none))
    (hb : ∀ s, I s → Sized.bits s ≤ m * V) (hp : prop.Cst V S₂ T a k n I) :
    (capLoop Tc prop).Cst V S₂ T (Tc * a) (Tc * k) (m + n)
      (fun o => ∀ x, o = some x → I (some (some x))) := by
  unfold capLoop
  have hit := cst_iterate (V := V) (S₂ := S₂) (T := T) (step := capPass prop) I (a := a) (k := k)
    (n := n) hb (fun _ s hs => by
      rcases s with _ | _ | x
      · exact cst_pure_any hs
      · exact hp
      · exact cst_pure_any hs) (List.replicate Tc ()) _ hI
  simp only [List.length_replicate] at hit
  refine (hit.bind hb (fun s hs => cst_pure (Q := fun o => ∀ x, o = some x → I (some (some x)))
    ?_)).mono (by simp) (by simp) (max_le le_rfl (by omega)) fun _ h => h
  intro x hx
  rcases s with _ | _ | y
  · cases hx
  · cases hx
  · cases hx; exact hs

/-- **The trial loop** (`trialLoopC`, Definition 4.5): `T_t` trials at most. -/
theorem cst_trialLoopC [Sized α] {trial : Comp (TrialStep α)} (Tt : ℕ) {a k n m : ℕ}
    (I : TrialStep α → Prop) (hI : I .skip) (hb : ∀ s, I s → Sized.bits s ≤ m * V)
    (ht : trial.Cst V S₂ T a k n I) :
    (trialLoopC trial Tt).Cst V S₂ T (Tt * a) (Tt * k) (m + n)
      (fun o => ∃ s, I s ∧ o = s.toDOut) := by
  unfold trialLoopC
  have hit := cst_iterate (V := V) (S₂ := S₂) (T := T) (step := trialPass trial) I (a := a)
    (k := k) (n := n) hb (fun _ s hs => by
      rcases s with _ | _ | g | x
      · exact ht
      · exact cst_pure_any hs
      · exact cst_pure_any hs
      · exact cst_pure_any hs) (List.replicate Tt ()) _ hI
  simp only [List.length_replicate] at hit
  exact (hit.bind hb (fun s hs => cst_pure (Q := fun o => ∃ s, I s ∧ o = s.toDOut)
    ⟨s, hs, rfl⟩)).mono (by simp) (by simp) (max_le le_rfl (by omega)) fun _ h => h

/-- **Continue on success** (`bindDC`): `FAIL` and `SPLIT` are passed on at no cost. -/
theorem Cst.bindDC [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    {a₁ k₁ n₁ a₂ k₂ n₂ m : ℕ} {Q : DOut α → Prop} {R : DOut β → Prop}
    (hc : c.Cst V S₂ T a₁ k₁ n₁ Q) (hb : ∀ o, Q o → Sized.bits o ≤ m * V)
    (hfail : Q .fail → R .fail) (hsplit : ∀ g, Q (.split g) → R (.split g))
    (hf : ∀ x, Q (.ok x) → (f x).Cst V S₂ T a₂ k₂ n₂ R) :
    (Comp.bindDC c f).Cst V S₂ T (a₁ + a₂) (k₁ + k₂) (max n₁ (m + n₂)) R := by
  unfold Comp.bindDC
  refine hc.bind hb fun o ho => ?_
  rcases o with _ | g | x
  · exact cst_pure_any (hfail ho)
  · exact cst_pure_any (hsplit g ho)
  · exact hf x ho

/-- The `gcd` gate (`gateC`): its two exits are free. -/
theorem cst_gateC {N g : ℕ} {mk : ℕ → α} {onN : α} {k : Comp α} {a k' n : ℕ} {R : α → Prop}
    (hk : k.Cst V S₂ T a k' n R) (h1 : 1 < g ∧ g < N → R (mk g)) (h2 : g = N → R onN) :
    (gateC N g mk onN k).Cst V S₂ T a k' n R := by
  unfold gateC
  split_ifs with ha hb
  · exact cst_pure_any (h1 ha)
  · exact cst_pure_any (h2 hb)
  · exact hk

theorem cst_ite {p : Prop} [Decidable p] {c₁ c₂ : Comp α} {a k n : ℕ} {R : α → Prop}
    (h₁ : p → c₁.Cst V S₂ T a k n R) (h₂ : ¬ p → c₂.Cst V S₂ T a k n R) :
    (if p then c₁ else c₂).Cst V S₂ T a k n R := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

/-- `if p then c else pure x`, with `R x`. -/
theorem cst_ite_pure {p : Prop} [Decidable p] {c : Comp α} {x : α} {a k n : ℕ} {R : α → Prop}
    (h : p → c.Cst V S₂ T a k n R) (hx : R x) :
    (if p then c else Comp.pure x).Cst V S₂ T a k n R :=
  cst_ite h fun _ => cst_pure_any hx

/-- `allC` (stop at the first failed test). -/
theorem cst_allC {γ : Type} {test : γ → Comp Bool} {a k n : ℕ} (hV : 1 ≤ V) (l : List γ)
    (ht : ∀ x ∈ l, (test x).Cst V S₂ T a k n fun _ => True) :
    (allC test l).Cst V S₂ T (l.length * a) (l.length * k) (1 + n) fun _ => True := by
  unfold allC
  exact cst_iterate_gen (fun xs _ => ∀ x ∈ xs, x ∈ l) (m := 1)
    (fun _ s _ => by show 1 ≤ 1 * V; omega)
    (fun x xs b hb => by
      unfold allPass
      split
      · exact (ht x (hb x (List.mem_cons_self))).weaken fun _ _ y hy =>
          hb y (List.mem_cons_of_mem _ hy)
      · exact cst_pure_any fun y hy => hb y (List.mem_cons_of_mem _ hy)) l true (fun _ h => h)
    |>.weaken fun _ _ => trivial

/-- `anyC` (stop at the first passed test). -/
theorem cst_anyC {γ : Type} {test : γ → Comp Bool} {a k n : ℕ} (hV : 1 ≤ V) (l : List γ)
    (ht : ∀ x ∈ l, (test x).Cst V S₂ T a k n fun _ => True) :
    (anyC test l).Cst V S₂ T (l.length * a) (l.length * k) (1 + n) fun _ => True := by
  unfold anyC
  exact cst_iterate_gen (fun xs _ => ∀ x ∈ xs, x ∈ l) (m := 1)
    (fun _ s _ => by show 1 ≤ 1 * V; omega)
    (fun x xs b hb => by
      unfold anyPass
      split
      · exact cst_pure_any fun y hy => hb y (List.mem_cons_of_mem _ hy)
      · exact (ht x (hb x (List.mem_cons_self))).weaken fun _ _ y hy =>
          hb y (List.mem_cons_of_mem _ hy)) l false (fun _ h => h)
    |>.weaken fun _ _ => trivial

/-- `anyPairC` (over the pairs `t₁ < t₂`, stop at the first passed test). -/
theorem cst_anyPairC {γ : Type} {test : γ → γ → Comp Bool} {a k n : ℕ} (hV : 1 ≤ V)
    (l : List γ) (ht : ∀ x ∈ l, ∀ y ∈ l, (test x y).Cst V S₂ T a k n fun _ => True) :
    (anyPairC test l).Cst V S₂ T ((l.length + 1) * (l.length * a))
      ((l.length + 1) * (l.length * k)) (1 + (1 + n)) fun _ => True := by
  unfold anyPairC
  have hlen : l.tails.length = l.length + 1 := List.length_tails l
  rw [← hlen]
  refine cst_iterate_gen (fun ts _ => ∀ t ∈ ts, t ∈ l.tails) (m := 1)
    (fun _ s _ => by show 1 ≤ 1 * V; omega)
    (fun t ts b hb => ?_) l.tails false (fun _ h => h) |>.weaken fun _ _ => trivial
  have ht' : t ∈ l.tails := hb t List.mem_cons_self
  have hrest : ∀ t' ∈ ts, t' ∈ l.tails := fun t' h => hb t' (List.mem_cons_of_mem _ h)
  unfold anyPairPass
  split
  · exact cst_pure_any hrest
  · rcases t with _ | ⟨x, xs⟩
    · exact cst_pure_any hrest
    · have hsub : x :: xs <:+ l := (List.mem_tails _ _).1 ht'
      have hx : x ∈ l := hsub.subset List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ l := fun y hy => hsub.subset (List.mem_cons_of_mem _ hy)
      have hlen' : xs.length ≤ l.length := by
        have := hsub.length_le; simp at this; omega
      exact (cst_anyC hV xs fun y hy => ht x hx y (hxs y hy)).mono
        (Nat.mul_le_mul_right _ hlen') (Nat.mul_le_mul_right _ hlen') le_rfl fun _ _ => hrest

end Comp

end IntegerFactorization
