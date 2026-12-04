module

public import IntegerFactorization.Sec6.LatticeDraw
public import IntegerFactorization.Sec6.RadiusDraw
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Step 2's `L_ch` i.i.d. character draws, and their coupling bound (PDF pp. 41, 45, 47)

Definition 6.1 Step 2 (PDF p. 45): "Sample `2L_ch` character pairs `(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)`
(`ι ∈ {1, 2}`, `1 ≤ j ≤ L_ch`) via Lemma 5.1(3) (capped at `⌈exp(2Λ̂_{1/3})⌉` proposals and
`⌈20d(L̂₁+1)²⌉` Cantor–Zassenhaus splits; restart on timeout)."

Lemma 5.1(3) (PDF p. 41): "Sampling `L_ch := 4⌈(L̂₁+1)²⌉ + 40` i.i.d. uniform elements
`(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)` (`ι ∈ {1, 2}`) takes expected bit operations `≤ L_N(1/3, 7)` and
deterministic space `≤ L_N(1/3, 4)` (capping outer proposals at `⌈exp(2Λ̂_{1/3})⌉` and
Cantor–Zassenhaus splits at `⌈20d(L̂₁+1)²⌉` couples identically to the uncapped sampler off
probability `≤ L_N(1/3, −1)`). With probability at least `99/100`, the joint kernel
`E₁ × E₂ ⊆ H₁′ × H₂′` of all `2L_ch` homomorphisms satisfies `dim_{𝔽₂}(E₁ × E₂) ≤ 2`."

Proof of Theorem 1.1, Step 3 (PDF p. 47): "By Lemma 5.1(3), Step 2 finishes without timeout and
yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`."

This file is the part that does not depend on how one element is drawn:
* `Comp.iidDraw s L`: `L` draws from a capped sampler `s`, in order, stopping with
  `none` at the first timeout ("restart on timeout"); an overwrite loop whose state is the list of
  draws so far (`none` after a timeout); the loop counter is not charged (the paper charges none).
* `iidDraw_law`: `Pr[iidDraw = some t] = ∏ⱼ Pr[s = some tⱼ]` (the draws are independent).
* `iid_expect_ge`, `iid_pair_expect_ge`: if one capped draw puts at most the uniform mass
  `1/|I|` on each point of `I` and times out with probability `f` (the capped draw "couples
  identically to the uncapped sampler off probability" `f`), then for every `[0, 1]`-valued `Φ`
  the capped tuples lose at most `L f` (one `ι`) and `L f₁ + L f₂` (both) against the uniform
  tuples.
* `iid_pair_cert_ge`: with the count form of Lemma 5.1(3)'s `99/100` (proved as
  `jointKernel_card_le_four_frac_ge`), Step 2 finishes without timeout with good characters with
  probability
  `≥ 99/100 − L(f₁ + f₂)`, hence `≥ 98/100` once `L(f₁ + f₂) ≤ 1/100` (PDF p. 47).
-/

namespace IntegerFactorization

open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type} [Sized α]

/-- One pass of `iidDraw` from the state `st`: on `some l` (the draws so far), run the capped
sampler `s` and overwrite the state by `some (l ++ [a])` on a draw `a`, by `none` on a timeout;
a timed-out state `none` is kept, at no cost (fail fast). Nothing else is charged. -/
@[glue_allow HAppend.hAppend@List rMove, glue_allow Option.map rMove]
noncomputable def iidPass (s : Comp (Option α)) (_ : Unit) :
    Option (List α) → Comp (Option (List α))
  | none => Comp.pure none
  | some l => s >>=ᶜ fun o => Comp.pure (o.map fun a => l ++ [a])

/-- A list of length `L` as a vector `Fin L → α` (`none` for any other length). -/
def listToFin (L : ℕ) (l : List α) : Option (Fin L → α) :=
  if h : l.length = L then some fun j => l[j.1]'(h ▸ j.2) else none

omit [Sized α] in
theorem listToFin_eq_some (L : ℕ) (l : List α) (t : Fin L → α) :
    listToFin L l = some t ↔ l = List.ofFn t := by
  unfold listToFin
  constructor
  · intro h
    split at h
    · rename_i hl
      subst hl
      rw [← Option.some.inj h, List.ofFn_getElem]
    · exact absurd h (by simp)
  · rintro rfl
    rw [dite_eq_left_of_eq_true (eq_true List.length_ofFn)]
    congr 1
    funext j
    simp

/-- `L` i.i.d. draws from the capped sampler `s`, stopping with `none` at the first timeout
(PDF p. 45, "restart on timeout"). An overwrite loop (`Comp.iterate`, `iidPass`): the state is
the list of the draws so far (or `none` after a timeout), each pass overwriting it; the vector
is read off the final state. The loop counter is not charged (the paper charges none). -/
@[glue_allow Comp.listToFin rMove, glue_allow Option.bind rMove]
noncomputable def iidDraw (s : Comp (Option α)) (L : ℕ) : Comp (Option (Fin L → α)) :=
  Comp.iterate (iidPass s) (List.replicate L ()) (some []) >>=ᶜ fun st =>
    Comp.pure (st.bind (listToFin L))

theorem meas_iidPass {s : Comp (Option α)} (hs : s.Meas) (x : Unit) (st : Option (List α)) :
    (iidPass s x st).Meas := by
  rcases st with _ | l
  · exact Comp.meas_pure _
  · exact Comp.meas_bind hs fun _ => Comp.meas_pure _

theorem returns_iidPass {s : Comp (Option α)} (hs : s.Returns) (x : Unit) (st : Option (List α)) :
    (iidPass s x st).Returns := by
  rcases st with _ | l
  · exact fun _ => rfl
  · exact Comp.returns_bind hs fun _ => Comp.returns_pure _

theorem meas_iidDraw {s : Comp (Option α)} (hs : s.Meas) (L : ℕ) : (iidDraw s L).Meas :=
  Comp.meas_bind (Comp.meas_iterate _ (meas_iidPass hs) _ _) fun _ => Comp.meas_pure _

theorem returns_iidDraw {s : Comp (Option α)} (hs : s.Returns) (L : ℕ) : (iidDraw s L).Returns :=
  Comp.returns_bind (Comp.returns_iterate _ (returns_iidPass hs) _ _) fun _ => Comp.returns_pure _

/-- A timed-out state is kept by the remaining passes. -/
theorem out_iterate_iidPass_none (s : Comp (Option α)) :
    ∀ (k : ℕ) (ω : ℕ → Bool),
      (Comp.iterate (iidPass s) (List.replicate k ()) none).out ω = some none
  | 0, _ => rfl
  | k + 1, ω => by
    rw [List.replicate_succ, Comp.out_iterate_cons]
    exact out_iterate_iidPass_none s k (odds ω)

/-- One pass from `some l` returns `none` or `some (l ++ [a])`. -/
theorem out_iidPass_some (s : Comp (Option α)) (l : List α) (ω : ℕ → Bool)
    {st : Option (List α)} (h : (iidPass s () (some l)).out ω = some st) :
    st = none ∨ ∃ a, st = some (l ++ [a]) := by
  rw [iidPass, Comp.out_bind] at h
  obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
  rcases o with _ | a
  · exact Or.inl h.symm
  · exact Or.inr ⟨a, h.symm⟩

/-- `k` passes from `some l` that finish return `l` extended by `k` draws. -/
theorem out_iterate_iidPass (s : Comp (Option α)) :
    ∀ (k : ℕ) (l : List α) (ω : ℕ → Bool) (l' : List α),
      (Comp.iterate (iidPass s) (List.replicate k ()) (some l)).out ω = some (some l') →
        ∃ m, l' = l ++ m ∧ m.length = k
  | 0, l, ω, l', h => by
    rw [List.replicate_zero, Comp.iterate_nil] at h
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | k + 1, l, ω, l', h => by
    rw [List.replicate_succ, Comp.out_iterate_cons] at h
    obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.1 h
    rcases out_iidPass_some s l _ hst with rfl | ⟨a, rfl⟩
    · rw [out_iterate_iidPass_none] at h
      cases h
    · obtain ⟨m, rfl, hm⟩ := out_iterate_iidPass s k (l ++ [a]) _ l' h
      exact ⟨a :: m, by simp, by simp [hm]⟩

open Classical in
/-- **`k` passes from `some l`** return `some (l ++ m)` with probability `∏ⱼ Pr[s = some mⱼ]`
if `m` has length `k`, else `0`. -/
theorem iterate_iidPass_law {s : Comp (Option α)} (hs : s.Meas) :
    ∀ (k : ℕ) (l m : List α),
      (Comp.iterate (iidPass s) (List.replicate k ()) (some l)).outProb (· = some (l ++ m)) =
        if m.length = k then (m.map fun a => s.outProb (· = some a)).prod else 0
  | 0, l, m => by
    rw [List.replicate_zero, Comp.iterate_nil, Comp.outProb_pure]
    rcases m with _ | ⟨a, m⟩
    · simp
    · simp
  | k + 1, l, [] => by
    rw [ite_eq_right (by simp)]
    refine Comp.outProb_eq_zero_of_never fun ω v h hv => ?_
    subst hv
    obtain ⟨m, hm, hk⟩ := out_iterate_iidPass s (k + 1) l ω _ h
    have := congrArg List.length hm
    simp [hk] at this
  | k + 1, l, a :: m => by
    set K : ℝ≥0∞ := if m.length = k then (m.map fun a => s.outProb (· = some a)).prod else 0
    rw [List.replicate_succ, Comp.outProb_iterate_cons _ (meas_iidPass hs)]
    have hF : ∀ ω, ((iidPass s () (some l)).out ω).elim 0 (fun st =>
        (Comp.iterate (iidPass s) (List.replicate k ()) st).outProb (· = some (l ++ a :: m))) =
        ((iidPass s () (some l)).out ω).elim 0
          (fun st => if st = some (l ++ [a]) then K else 0) := by
      intro ω
      rcases h : (iidPass s () (some l)).out ω with _ | st
      · rfl
      · simp only [Option.elim_some]
        rcases out_iidPass_some s l ω h with rfl | ⟨b, rfl⟩
        · rw [Comp.outProb_of_out (out_iterate_iidPass_none s k)]
          simp
        · by_cases hb : b = a
          · subst hb
            rw [ite_eq_left rfl, show l ++ b :: m = (l ++ [b]) ++ m by simp,
              iterate_iidPass_law hs k (l ++ [b]) m]
          · rw [ite_eq_right (by simp [hb])]
            refine Comp.outProb_eq_zero_of_never fun ω' v h' hv => ?_
            subst hv
            obtain ⟨m', hm', -⟩ := out_iterate_iidPass s k (l ++ [b]) ω' _ h'
            simp at hm'
            exact hb hm'.1.symm
    rw [MeasureTheory.lintegral_congr hF,
      Comp.lintegral_out_ite_prop (meas_iidPass hs () (some l)), iidPass,
      Comp.outProb_bind_pure hs]
    have hev : (fun o : Option α => o.map (fun x => l ++ [x]) = some (l ++ [a])) =
        (· = some a) := by
      funext o
      rcases o with _ | b
      · simp
      · simp [eq_comm]
    rw [hev, List.map_cons, List.prod_cons, List.length_cons]
    by_cases hm : m.length = k
    · simp only [K, hm, ite_true]
      exact mul_comm _ _
    · simp [K, hm]

open Classical in
/-- **The draws are independent**: `Pr[iidDraw = some t] = ∏ⱼ Pr[s = some tⱼ]`. -/
theorem iidDraw_law {s : Comp (Option α)} (hs : s.Meas) : ∀ (L : ℕ) (t : Fin L → α),
    (iidDraw s L).outProb (· = some t) = ∏ j, s.outProb (· = some (t j)) := by
  intro L t
  rw [iidDraw, Comp.outProb_bind_pure (Comp.meas_iterate _ (meas_iidPass hs) _ _)]
  have hev : (fun st : Option (List α) => st.bind (listToFin L) = some t) =
      (· = some ([] ++ List.ofFn t)) := by
    funext st
    rcases st with _ | l
    · simp
    · simp [listToFin_eq_some]
  rw [hev, iterate_iidPass_law hs, ite_eq_left (List.length_ofFn), List.map_ofFn, List.prod_ofFn]
  rfl

end Comp

/-! ### The coupling bound (real arithmetic) -/

section Coupling

open Finset

variable {α : Type}

/-- `∑_{t ∈ Iᴸ} ∏ⱼ p(tⱼ) = (∑_{x ∈ I} p(x))ᴸ`. -/
theorem sum_piFinset_prod (I : Finset α) (p : α → ℝ) (L : ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin L => I), ∏ j, p (t j) = (∑ x ∈ I, p x) ^ L := by
  rw [← Finset.prod_univ_sum (fun _ : Fin L => I) (fun _ x => p x)]
  simp

/-- `∑_{t ∈ Iᴸ} |I|^{−L} ≤ 1` (`= 1` unless `I = ∅` and `L ≥ 1`). -/
theorem sum_piFinset_unif_le (I : Finset α) (L : ℕ) :
    ∑ _t ∈ Fintype.piFinset (fun _ : Fin L => I), (1 / I.card : ℝ) ^ L ≤ 1 := by
  rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
  rcases Nat.eq_zero_or_pos I.card with h | h
  · rw [h]; rcases L with _ | L <;> simp
  · rw [mul_one_div_cancel (by exact_mod_cast h.ne'), one_pow]

/-- **One `ι`** (PDF p. 41, "couples identically to the uncapped sampler off probability"): if
one capped draw puts mass `p(x) ≤ 1/|I|` on each `x ∈ I`, `0 ≤ p`, and times out with probability
`f = 1 − ∑_{x ∈ I} p(x)`, then for every `[0, 1]`-valued `Φ` on `Iᴸ`,
`∑_{t ∈ Iᴸ} ∏ⱼ p(tⱼ) Φ(t) ≥ E_{Unif(Iᴸ)}[Φ] − L f`. -/
theorem iid_expect_ge (I : Finset α) (p : α → ℝ) (f : ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hpu : ∀ x ∈ I, p x ≤ 1 / I.card) (hmass : f + ∑ x ∈ I, p x = 1) (L : ℕ)
    (Φ : (Fin L → α) → ℝ) (hΦ : ∀ t, Φ t ∈ Set.Icc (0 : ℝ) 1) :
    (∑ t ∈ Fintype.piFinset (fun _ : Fin L => I), (1 / I.card : ℝ) ^ L * Φ t) - L * f ≤
      ∑ t ∈ Fintype.piFinset (fun _ : Fin L => I), (∏ j, p (t j)) * Φ t := by
  set A := Fintype.piFinset (fun _ : Fin L => I)
  set U : ℝ := (1 / I.card : ℝ) ^ L
  have hle : ∀ t ∈ A, ∏ j, p (t j) ≤ U := by
    intro t ht
    rw [show U = ∏ _j : Fin L, (1 / I.card : ℝ) by simp [U]]
    exact Finset.prod_le_prod₀ (fun j _ => hp0 _) fun j _ =>
      hpu _ (Fintype.mem_piFinset.1 ht j)
  have hP : ∑ t ∈ A, ∏ j, p (t j) = (1 - f) ^ L := by
    rw [sum_piFinset_prod]; congr 1; linarith
  have hU1 : ∑ _t ∈ A, U ≤ 1 := sum_piFinset_unif_le I L
  have key : ∑ t ∈ A, (U - ∏ j, p (t j)) * Φ t ≤ ∑ t ∈ A, (U - ∏ j, p (t j)) :=
    Finset.sum_le_sum fun t ht => by
      have := hle t ht
      nlinarith [(hΦ t).1, (hΦ t).2]
  have e1 : ∑ t ∈ A, (U - ∏ j, p (t j)) * Φ t =
      ∑ t ∈ A, U * Φ t - ∑ t ∈ A, (∏ j, p (t j)) * Φ t := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ A, (U - ∏ j, p (t j)) = ∑ _t ∈ A, U - ∑ t ∈ A, ∏ j, p (t j) :=
    Finset.sum_sub_distrib _ _
  -- Bernoulli: `(1 − f)ᴸ ≥ 1 − L f`
  have hB : 1 - L * f ≤ (1 - f) ^ L := by
    have hf1 : f ≤ 1 := by
      have : 0 ≤ ∑ x ∈ I, p x := Finset.sum_nonneg fun x _ => hp0 x
      linarith
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -f by linarith) L
    simpa [sub_eq_add_neg, mul_neg] using this
  rw [e1, e2, hP] at key
  linarith

/-- **Both `ι`** (PDF p. 45: `2L_ch` draws, `ι ∈ {1, 2}`, independent): for every `[0, 1]`-valued
`Φ`, the capped pair of tuples loses at most `L f₁ + L f₂` against the uniform pair. -/
theorem iid_pair_expect_ge (I₁ I₂ : Finset α) (p₁ p₂ : α → ℝ) (f₁ f₂ : ℝ)
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x)
    (hu₁ : ∀ x ∈ I₁, p₁ x ≤ 1 / I₁.card) (hu₂ : ∀ x ∈ I₂, p₂ x ≤ 1 / I₂.card)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hm₁ : f₁ + ∑ x ∈ I₁, p₁ x = 1)
    (hm₂ : f₂ + ∑ x ∈ I₂, p₂ x = 1) (L : ℕ)
    (Φ : (Fin L → α) → (Fin L → α) → ℝ) (hΦ : ∀ t u, Φ t u ∈ Set.Icc (0 : ℝ) 1) :
    (∑ t ∈ Fintype.piFinset (fun _ : Fin L => I₁), ∑ u ∈ Fintype.piFinset (fun _ : Fin L => I₂),
        (1 / I₁.card : ℝ) ^ L * (1 / I₂.card : ℝ) ^ L * Φ t u) - (L * f₁ + L * f₂) ≤
      ∑ t ∈ Fintype.piFinset (fun _ : Fin L => I₁), ∑ u ∈ Fintype.piFinset (fun _ : Fin L => I₂),
        (∏ j, p₁ (t j)) * (∏ j, p₂ (u j)) * Φ t u := by
  set A₁ := Fintype.piFinset (fun _ : Fin L => I₁)
  set A₂ := Fintype.piFinset (fun _ : Fin L => I₂)
  set U₁ : ℝ := (1 / I₁.card : ℝ) ^ L
  set U₂ : ℝ := (1 / I₂.card : ℝ) ^ L
  have hU₂0 : 0 ≤ U₂ := by positivity
  -- the inner uniform average `t ↦ E_u Φ(t, ·)` lies in `[0, 1]`
  have hU2 : ∀ t : Fin L → α, (∑ u ∈ A₂, U₂ * Φ t u) ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg hU₂0 (hΦ t u).1, ?_⟩
    calc ∑ u ∈ A₂, U₂ * Φ t u ≤ ∑ _u ∈ A₂, U₂ :=
          Finset.sum_le_sum fun u _ => by nlinarith [(hΦ t u).1, (hΦ t u).2]
      _ ≤ 1 := sum_piFinset_unif_le I₂ L
  -- inner: for each `t`, `∑_u ∏p₂ Φ(t, u) ≥ E_u Φ(t, ·) − L f₂`
  have hin : ∀ t : Fin L → α, (∑ u ∈ A₂, U₂ * Φ t u) - L * f₂ ≤
      ∑ u ∈ A₂, (∏ j, p₂ (u j)) * Φ t u := fun t =>
    iid_expect_ge I₂ p₂ f₂ hp₂ hu₂ hm₂ L (Φ t) (hΦ t)
  -- outer: the one-`ι` bound for `t ↦ E_u Φ(t, ·)`
  have hout := iid_expect_ge I₁ p₁ f₁ hp₁ hu₁ hm₁ L (fun t => ∑ u ∈ A₂, U₂ * Φ t u) hU2
  have hP1le : ∑ t ∈ A₁, ∏ j, p₁ (t j) ≤ 1 := by
    rw [sum_piFinset_prod]
    have : 0 ≤ ∑ x ∈ I₁, p₁ x := Finset.sum_nonneg fun x _ => hp₁ x
    exact pow_le_one₀ this (by linarith)
  have hprod0 : ∀ t : Fin L → α, 0 ≤ ∏ j, p₁ (t j) := fun t =>
    Finset.prod_nonneg fun j _ => hp₁ _
  have step : ∑ t ∈ A₁, (∏ j, p₁ (t j)) * ((∑ u ∈ A₂, U₂ * Φ t u) - L * f₂) ≤
      ∑ t ∈ A₁, ∑ u ∈ A₂, (∏ j, p₁ (t j)) * (∏ j, p₂ (u j)) * Φ t u := by
    refine Finset.sum_le_sum fun t _ => ?_
    calc (∏ j, p₁ (t j)) * ((∑ u ∈ A₂, U₂ * Φ t u) - L * f₂)
        ≤ (∏ j, p₁ (t j)) * ∑ u ∈ A₂, (∏ j, p₂ (u j)) * Φ t u :=
          mul_le_mul_of_nonneg_left (hin t) (hprod0 t)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  have hsplit : ∑ t ∈ A₁, (∏ j, p₁ (t j)) * ((∑ u ∈ A₂, U₂ * Φ t u) - L * f₂) =
      ∑ t ∈ A₁, (∏ j, p₁ (t j)) * (∑ u ∈ A₂, U₂ * Φ t u) -
        (∑ t ∈ A₁, ∏ j, p₁ (t j)) * (L * f₂) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hLf : (∑ t ∈ A₁, ∏ j, p₁ (t j)) * (L * f₂) ≤ L * f₂ := by
    have : 0 ≤ (L : ℝ) * f₂ := by positivity
    nlinarith
  have hE : ∑ t ∈ A₁, ∑ u ∈ A₂, U₁ * U₂ * Φ t u = ∑ t ∈ A₁, U₁ * ∑ u ∈ A₂, U₂ * Φ t u := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [hE]
  linarith

end Coupling

/-! ### Step 2's `98/100` (PDF p. 47) -/

/-- **Step 2 finishes without timeout with good characters with probability `≥ 99/100 −
L(f₁ + f₂)`** (PDF p. 47, "By Lemma 5.1(3), Step 2 finishes without timeout and yields
`dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`"): from the count form of Lemma 5.1(3)'s
`99/100` for uniform tuples (`hcert`, the form of `jointKernel_card_le_four_frac_ge`) and the
coupling bound
`iid_pair_expect_ge`. The second conclusion is the `98/100` once `L(f₁ + f₂) ≤ 1/100`. -/
theorem iid_pair_cert_ge {α : Type} [DecidableEq α] (I₁ I₂ : Finset α) (hI₁ : I₁.Nonempty)
    (hI₂ : I₂.Nonempty) (p₁ p₂ : α → ℝ) (f₁ f₂ : ℝ)
    (hp₁ : ∀ x, 0 ≤ p₁ x) (hp₂ : ∀ x, 0 ≤ p₂ x)
    (hu₁ : ∀ x ∈ I₁, p₁ x ≤ 1 / I₁.card) (hu₂ : ∀ x ∈ I₂, p₂ x ≤ 1 / I₂.card)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hm₁ : f₁ + ∑ x ∈ I₁, p₁ x = 1)
    (hm₂ : f₂ + ∑ x ∈ I₂, p₂ x = 1) (L : ℕ) (E : (Fin L → α) × (Fin L → α) → Prop)
    [DecidablePred E]
    (hcert : (99 / 100 : ℝ) * ((I₁.card : ℝ) ^ L * (I₂.card : ℝ) ^ L) ≤
      (((Fintype.piFinset fun _ : Fin L => I₁) ×ˢ (Fintype.piFinset fun _ : Fin L => I₂)).filter
        E).card) :
    (99 / 100 : ℝ) - L * (f₁ + f₂) ≤
        ∑ t ∈ Fintype.piFinset (fun _ : Fin L => I₁),
          ∑ u ∈ Fintype.piFinset (fun _ : Fin L => I₂),
            (∏ j, p₁ (t j)) * (∏ j, p₂ (u j)) * (if E (t, u) then 1 else 0) ∧
      (L * (f₁ + f₂) ≤ 1 / 100 →
        (98 / 100 : ℝ) ≤
          ∑ t ∈ Fintype.piFinset (fun _ : Fin L => I₁),
            ∑ u ∈ Fintype.piFinset (fun _ : Fin L => I₂),
              (∏ j, p₁ (t j)) * (∏ j, p₂ (u j)) * (if E (t, u) then 1 else 0)) := by
  set A₁ := Fintype.piFinset (fun _ : Fin L => I₁)
  set A₂ := Fintype.piFinset (fun _ : Fin L => I₂)
  have h := iid_pair_expect_ge I₁ I₂ p₁ p₂ f₁ f₂ hp₁ hp₂ hu₁ hu₂ hf₁ hf₂ hm₁ hm₂ L
    (fun t u => if E (t, u) then 1 else 0) (fun t u => by split_ifs <;> norm_num)
  have hc₁ : (0 : ℝ) < I₁.card := by exact_mod_cast hI₁.card_pos
  have hc₂ : (0 : ℝ) < I₂.card := by exact_mod_cast hI₂.card_pos
  -- the uniform side is the count over `|I₁|ᴸ |I₂|ᴸ`
  have hcount : ∑ t ∈ A₁, ∑ u ∈ A₂,
      (1 / I₁.card : ℝ) ^ L * (1 / I₂.card : ℝ) ^ L * (if E (t, u) then 1 else 0) =
      (1 / I₁.card : ℝ) ^ L * (1 / I₂.card : ℝ) ^ L * ((A₁ ×ˢ A₂).filter E).card := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have hge : (99 / 100 : ℝ) ≤
      (1 / I₁.card : ℝ) ^ L * (1 / I₂.card : ℝ) ^ L * ((A₁ ×ˢ A₂).filter E).card := by
    have hpos : (0 : ℝ) < (I₁.card : ℝ) ^ L * (I₂.card : ℝ) ^ L := by positivity
    have e : (1 / I₁.card : ℝ) ^ L * (1 / I₂.card : ℝ) ^ L * ((A₁ ×ˢ A₂).filter E).card =
        ((A₁ ×ˢ A₂).filter E).card / ((I₁.card : ℝ) ^ L * (I₂.card : ℝ) ^ L) := by
      rw [eq_div_iff hpos.ne']
      have h1 : (1 / I₁.card : ℝ) ^ L * (I₁.card : ℝ) ^ L = 1 := by
        rw [← mul_pow, one_div_mul_cancel hc₁.ne', one_pow]
      have h2 : (1 / I₂.card : ℝ) ^ L * (I₂.card : ℝ) ^ L = 1 := by
        rw [← mul_pow, one_div_mul_cancel hc₂.ne', one_pow]
      calc _ = ((1 / I₁.card : ℝ) ^ L * (I₁.card : ℝ) ^ L) *
            ((1 / I₂.card : ℝ) ^ L * (I₂.card : ℝ) ^ L) * ((A₁ ×ˢ A₂).filter E).card := by ring
        _ = _ := by rw [h1, h2]; ring
    rw [e, le_div_iff₀ hpos]
    exact hcert
  rw [hcount] at h
  constructor
  · linarith
  · intro hs; linarith

end IntegerFactorization
