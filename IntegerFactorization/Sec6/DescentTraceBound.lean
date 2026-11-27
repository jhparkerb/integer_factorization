import IntegerFactorization.Sec6.DescentTrace

/-!
# Lemma 4.6(1): the trace bookkeeping

Generic lemmas for proving statements of the form "every atom of a traced law has at most `n`
nodes and all its `Factor` arguments lie in `[2, T]`" by structural recursion over the
combinators of `Sec6/DescentTrace.lean`.
-/

namespace IntegerFactorization

open Real

namespace DTrace

/-- `Ok T n t`: the trace `t` visits at most `n` nodes and every `Factor` argument lies in
`[2, T]`. -/
def Ok (T : ℝ) (n : ℕ) (t : DTrace) : Prop :=
  t.nodes ≤ n ∧ ∀ m ∈ t.fargs, 2 ≤ m ∧ (m : ℝ) ≤ T

variable {T : ℝ} {a b : ℕ} {s t : DTrace}

theorem Ok.mono (h : Ok T a t) (hab : a ≤ b) : Ok T b t := ⟨h.1.trans hab, h.2⟩

theorem ok_nil : Ok T 0 nil := ⟨le_rfl, fun m hm => by simp [DTrace.nil] at hm⟩

theorem ok_node : Ok T 1 node := ⟨le_rfl, fun m hm => by simp [DTrace.node] at hm⟩

theorem Ok.app (hs : Ok T a s) (ht : Ok T b t) : Ok T (a + b) (s.app t) := by
  have h1 := hs.1
  have h2 := ht.1
  refine ⟨by simp only [DTrace.app]; omega, ?_⟩
  intro m hm
  simp only [DTrace.app, List.mem_append] at hm
  exact hm.elim (hs.2 m) (ht.2 m)

theorem ok_fpos {m : ℤ} (h : 2 ≤ m → (m : ℝ) ≤ T) : Ok T 0 (fpos m) := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  by_cases h2 : 2 ≤ m
  · simp only [fpos, h2, ite_true, List.mem_singleton] at hk
    subst hk
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    have h' := h h2
    rw [← this] at h'
    exact_mod_cast h'
  · simp [fpos, h2] at hk

theorem ok_fposList {l : List ℤ} (h : ∀ m ∈ l, 2 ≤ m → (m : ℝ) ≤ T) : Ok T 0 (fposList l) := by
  induction l with
  | nil => exact ok_nil
  | cons x xs ih =>
    have := (ok_fpos (h x (by simp))).app (ih fun m hm => h m (by simp [hm]))
    simpa [fposList] using this

end DTrace

namespace DistT

variable {α β : Type} {T : ℝ} {a b : ℕ}

/-- Every atom of `d` has an `Ok T n` trace and a value satisfying `Q`. -/
def OkAll (T : ℝ) (n : ℕ) (Q : α → Prop) (d : DistT α) : Prop :=
  d.All fun x => DTrace.Ok T n x.2 ∧ Q x.1

theorem OkAll.mono {Q Q' : α → Prop} {d : DistT α} (h : OkAll T a Q d) (hab : a ≤ b)
    (hQ : ∀ x, Q x → Q' x) : OkAll T b Q' d :=
  fun x hx => ⟨(h x hx).1.mono hab, hQ _ (h x hx).2⟩

theorem okAll_ret {Q : α → Prop} {x : α} (h : Q x) : OkAll T 0 Q (ret x) :=
  Dist.all_pure ⟨DTrace.ok_nil, h⟩

theorem OkAll.log {Q : α → Prop} {d : DistT α} {t : DTrace} (ht : DTrace.Ok T a t)
    (h : OkAll T b Q d) : OkAll T (a + b) Q (log t d) := by
  intro z hz
  simp only [DistT.log, Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨ht.app (h x hx).1, (h x hx).2⟩

theorem okAll_lift {Q : α → Prop} {d : Dist α} (h : d.All Q) : OkAll T 0 Q (lift d) := by
  intro z hz
  simp only [DistT.lift, Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨DTrace.ok_nil, h x hx⟩

theorem OkAll.ite {c : Prop} [Decidable c] {Q : α → Prop} {d₁ d₂ : DistT α}
    (h₁ : c → OkAll T a Q d₁) (h₂ : ¬ c → OkAll T a Q d₂) :
    OkAll T a Q (if c then d₁ else d₂) := Dist.all_ite h₁ h₂

theorem OkAll.bind {P : α → Prop} {Q : β → Prop} {d : DistT α} {f : α → DistT β}
    (hd : OkAll T a P d) (hf : ∀ y, P y → OkAll T b Q (f y)) :
    OkAll T (a + b) Q (DistT.bind d f) := by
  intro z hz
  simp only [DistT.bind, DistT.log, Dist.bind, Dist.map, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, ⟨y', hy', rfl⟩, rfl⟩ := hz
  have h1 := hd x hx
  have h2 := hf x.2.1 h1.2 y' hy'
  exact ⟨h1.1.app h2.1, h2.2⟩

theorem okAll_ret' {Q : α → Prop} {x : α} (h : Q x) : OkAll T a Q (ret x) :=
  (okAll_ret h).mono (Nat.zero_le _) fun _ h => h

end DistT

namespace DOut

variable {α β : Type} {T : ℝ} {a b : ℕ}

theorem okAll_bindDT {P : α → Prop} {Q : DOut β → Prop} {d : DistT (DOut α)}
    {f : α → DistT (DOut β)} (hQ : Q .fail ∧ ∀ g, Q (.split g))
    (hd : DistT.OkAll T a (fun r => ∀ v, r = .ok v → P v) d)
    (hf : ∀ v, P v → DistT.OkAll T b Q (f v)) : DistT.OkAll T (a + b) Q (bindDT d f) := by
  refine DistT.OkAll.bind hd fun y hy => ?_
  cases y with
  | fail => exact DistT.okAll_ret' hQ.1
  | split g => exact DistT.okAll_ret' (hQ.2 g)
  | ok v => exact hf v (hy v rfl)

theorem okAll_okTrue {γ : Type} {d : DistT (DOut γ)} (h : DistT.OkAll T a (fun _ => True) d) :
    DistT.OkAll T a (fun r => ∀ v, r = .ok v → True) d :=
  h.mono le_rfl fun _ _ _ _ => trivial

theorem okAll_seqListT {γ : Type} {l : List γ} {f : γ → DistT (DOut (List β))}
    (h : ∀ x ∈ l, DistT.OkAll T b (fun _ => True) (f x)) :
    DistT.OkAll T (l.length * b) (fun _ => True) (seqListT l f) := by
  induction l with
  | nil => exact DistT.okAll_ret' trivial
  | cons x xs ih =>
    have h1 := okAll_okTrue (h x (by simp))
    have h2 := okAll_okTrue (ih fun y hy => h y (by simp [hy]))
    have : DistT.OkAll T (b + (xs.length * b + 0)) (fun _ => True) (seqListT (x :: xs) f) := by
      unfold seqListT
      exact okAll_bindDT (P := fun _ => True) (Q := fun _ => True) ⟨trivial, fun _ => trivial⟩ h1
        fun r _ => okAll_bindDT (P := fun _ => True) (Q := fun _ => True)
          ⟨trivial, fun _ => trivial⟩ h2 fun rs _ => DistT.okAll_ret' trivial
    refine (this.mono ?_ fun _ h => h)
    simp [List.length_cons, Nat.add_mul]
    omega

end DOut

theorem okAll_trialLoopT {α : Type} {T : ℝ} {P : α → Prop} {tr : DistT (TrialStep α)}
    (h : DistT.OkAll T 0 (fun s => ∀ w, s = .accept w → P w) tr) (n : ℕ) :
    DistT.OkAll T 0 (fun r => ∀ w, r = .ok w → P w) (trialLoopT n tr) := by
  induction n with
  | zero => exact DistT.okAll_ret' (fun w hw => by cases hw)
  | succ n ih =>
    have := DistT.OkAll.bind (Q := fun r : DOut α => ∀ w, r = .ok w → P w) (b := 0) h
      (f := fun y => match y with
        | .skip => trialLoopT n tr
        | .fail => DistT.ret .fail
        | .split g => DistT.ret (.split g)
        | .accept a => DistT.ret (.ok a))
      fun y hy => by
        cases y with
        | skip => exact ih
        | fail => exact DistT.okAll_ret' (fun w hw => by cases hw)
        | split g => exact DistT.okAll_ret' (fun w hw => by cases hw)
        | accept a => exact DistT.okAll_ret' (fun w hw => by cases hw; exact hy a rfl)
    exact this

namespace DescCtx

variable (X : DescCtx) {T : ℝ} {a : ℕ}

theorem okAll_childGateT {β : Type} {p : ℕ} {w : ℤ × ℤ} {call : DistT (DOut β)}
    {Q : DOut β → Prop} (hQ : Q .fail ∧ ∀ g, Q (.split g)) (h : DistT.OkAll T a Q call) :
    DistT.OkAll T a Q (X.childGateT p w call) := by
  unfold childGateT
  dsimp only
  refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' (hQ.2 _)) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' hQ.1) fun _ => ?_
  exact DistT.OkAll.ite (fun _ => DistT.okAll_ret' hQ.1) fun _ => h

end DescCtx

end IntegerFactorization
