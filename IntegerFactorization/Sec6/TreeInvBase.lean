import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec6.Lemma46Tree

/-!
# Support-wise invariants of the descent programs: combinators

`OkAll` / `TAcc` (a predicate on every successful / accepted outcome) and the corresponding
bind, seqList and trial-loop lemmas, used by `Sec6/TreeBal.lean` and `Sec6/Step3.lean`.
-/

namespace IntegerFactorization
open Real Phase

/-- `Q` holds on every success. -/
def OkAll {α : Type} (Q : α → Prop) : DOut α → Prop
  | .ok a => Q a
  | _ => True

/-- `Q` holds on every accept. -/
def TAcc {α : Type} (Q : α → Prop) : TrialStep α → Prop
  | .accept a => Q a
  | _ => True

theorem DOut.all_bindD' {α β : Type} {Q : α → Prop} {R : β → Prop} {d : Dist (DOut α)}
    {f : α → Dist (DOut β)} (hd : d.All (OkAll Q)) (hf : ∀ a, Q a → (f a).All (OkAll R)) :
    (DOut.bindD d f).All (OkAll R) := by
  intro z hz
  unfold DOut.bindD Dist.bind at hz
  simp only [List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have := hd x hx
  revert hy this
  cases x.2 with
  | fail => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
  | split g => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
  | ok a => intro hy h; exact hf a h y hy

theorem DOut.all_seqList' {β γ : Type} {R : β → Prop} (l : List γ)
    {f : γ → Dist (DOut (List β))}
    (hf : ∀ x ∈ l, (f x).All (OkAll (fun r => ∀ y ∈ r, R y))) :
    (DOut.seqList l f).All (OkAll (fun r => ∀ y ∈ r, R y)) := by
  induction l with
  | nil =>
    refine Dist.all_pure ?_
    show ∀ y ∈ ([] : List β), R y
    intro y hy; simp at hy
  | cons x xs ih =>
    refine DOut.all_bindD' (hf x List.mem_cons_self) fun r hr =>
      DOut.all_bindD' (ih fun y hy => hf y (List.mem_cons_of_mem _ hy)) fun rs hrs =>
        Dist.all_pure ?_
    show ∀ y ∈ r ++ rs, R y
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hr y h
    · exact hrs y h

theorem all_trialLoop' {α : Type} {Q : α → Prop} (T : ℕ) {tr : Dist (TrialStep α)}
    (h : tr.All (TAcc Q)) : (trialLoop T tr).All (OkAll Q) := by
  induction T with
  | zero => exact Dist.all_pure trivial
  | succ T ih =>
    intro z hz
    unfold trialLoop Dist.bind at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have := h x hx
    revert hy this
    cases x.2 with
    | skip => intro hy _; exact ih y hy
    | fail => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
    | split g => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
    | accept a => intro hy hq; simp [Dist.pure] at hy; subst hy; exact hq

theorem Dist.all_bind_uniform {α β : Type} {Q : β → Prop} {s : Finset α} {f : α → Dist β}
    (h : ∀ a ∈ s, (f a).All Q) : (Dist.bind (Dist.uniform s) f).All Q := by
  intro z hz
  simp only [Dist.bind, Dist.uniform, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, ⟨a, ha, rfl⟩, y, hy, rfl⟩ := hz
  exact h a (Finset.mem_toList.1 ha) y hy

theorem int_gcd_eq_one_of {x : ℤ} {N : ℕ} (hN : 0 < N)
    (h1 : ¬ (1 < Int.gcd x N ∧ Int.gcd x N < N)) (h2 : ¬ Int.gcd x N = N) :
    Int.gcd x N = 1 := by
  have hd : Int.gcd x N ∣ N := Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
  have hle : Int.gcd x N ≤ N := Nat.le_of_dvd hN hd
  have hpos : 0 < Int.gcd x N := by
    rcases Nat.eq_zero_or_pos (Int.gcd x N) with h0 | h0
    · rw [h0] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
    · exact h0
  omega


namespace DescCtx
variable (X : DescCtx)

theorem inv_childGate {β : Type} {R : β → Prop} (p : ℕ) (w : ℤ × ℤ) {call : Dist (DOut β)}
    (h : call.All (OkAll R)) : (X.childGate p w call).All (OkAll R) := by
  classical
  unfold childGate
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure trivial) fun _ => ?_
  refine Dist.all_ite (fun _ => Dist.all_pure trivial) fun _ => ?_
  refine Dist.all_ite (fun _ => Dist.all_pure trivial) fun _ => ?_
  exact h

end DescCtx

end IntegerFactorization
