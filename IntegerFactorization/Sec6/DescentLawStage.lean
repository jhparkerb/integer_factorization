import IntegerFactorization.Sec6.DescentLawWhile

/-!
# The `Stage` calculus (program-semantics work, Sec. 6)

`Stage procs s fr J view L` says: from the frame `fr`, the statement `s` realizes (as a `LawEx`)
some finitely supported law `d` on final frames such that every final frame satisfies the
invariant `J` and the `view`-image of `d` is the abstract law `L` (equal expectations).

The point is to avoid writing out the final frames of long statements: junk registers (loop
counters, scratch arrays) stay inside the existentially quantified `d`; the later statements only
ask for `J` (the registers they read) and the abstract view (what the law mentions). Sequencing,
`ite`, deterministic statements and `while` have rules; the whole of `algNodeS` is composed of
`Stage`s (`Sec6/DescentLawNode.lean`).
-/

namespace IntegerFactorization.Model

open scoped ENNReal

/-- Equality of laws by expectations. -/
def Dist.EqE {α : Type} (d d' : Dist α) : Prop := ∀ φ : α → ℝ, d.expect φ = d'.expect φ

theorem Dist.EqE.refl {α : Type} (d : Dist α) : Dist.EqE d d := fun _ => rfl

theorem Dist.EqE.symm {α : Type} {d d' : Dist α} (h : Dist.EqE d d') : Dist.EqE d' d :=
  fun φ => (h φ).symm

theorem Dist.EqE.trans {α : Type} {d d' d'' : Dist α} (h : Dist.EqE d d') (h' : Dist.EqE d' d'') :
    Dist.EqE d d'' := fun φ => (h φ).trans (h' φ)

theorem Dist.EqE.prob {α : Type} {d d' : Dist α} (h : Dist.EqE d d') (P : α → Prop) :
    d'.prob P = d.prob P := (h _).symm

theorem Dist.all_bind_supp {α β : Type} {d : Dist α} {f : α → Dist β} {Q : β → Prop}
    (h : ∀ a, d.Supp a → (f a).All Q) : (d.bind f).All Q := by
  intro z hz
  simp only [Dist.bind, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact h x.2 ⟨x.1, hx⟩ y hy

theorem Dist.all_mono {α : Type} {d : Dist α} {Q Q' : α → Prop} (h : d.All Q)
    (hQ : ∀ a, Q a → Q' a) : d.All Q' := fun x hx => hQ _ (h x hx)

/-- **Stage.** See the module docstring. -/
def Stage {V : Type} (procs : List Stmt) (s : Stmt) (fr : Frame) (J : Frame → Prop)
    (view : Frame → V) (L : Dist V) : Prop :=
  ∃ d : Dist Frame, LawEx procs s fr (fun o => o.fr) d ∧ d.All J ∧ L.Valid ∧
    Dist.EqE (d.map view) L

namespace Stage

variable {V W : Type} {procs : List Stmt}

theorem mono {s : Stmt} {fr : Frame} {J J' : Frame → Prop} {view : Frame → V} {L : Dist V}
    (h : Stage procs s fr J view L) (hJ : ∀ f, J f → J' f) : Stage procs s fr J' view L := by
  obtain ⟨d, hd, hA, hv, he⟩ := h
  exact ⟨d, hd, Dist.all_mono hA hJ, hv, he⟩

theorem congr {s : Stmt} {fr : Frame} {J : Frame → Prop} {view : Frame → V} {L L' : Dist V}
    (h : Stage procs s fr J view L) (hv : L'.Valid) (he : Dist.EqE L L') :
    Stage procs s fr J view L' := by
  obtain ⟨d, hd, hA, -, he'⟩ := h
  exact ⟨d, hd, hA, hv, he'.trans he⟩

/-- A deterministic statement. -/
theorem det {s : Stmt} {fr fr' : Frame} {J : Frame → Prop} (view : Frame → V)
    (h : LawEx procs s fr (fun o => o.fr) (Dist.pure fr')) (hJ : J fr') :
    Stage procs s fr J view (Dist.pure (view fr')) :=
  ⟨Dist.pure fr', h, Dist.all_pure hJ, Dist.valid_pure _, by
    intro φ; simp [Dist.expect_map]⟩

/-- Sequencing. -/
theorem seq {s t : Stmt} {fr : Frame} {J₁ J₂ : Frame → Prop} {view₁ : Frame → V}
    {view₂ : Frame → W} {L₁ : Dist V} {K : V → Dist W}
    (hK : ∀ v, (K v).Valid) (hs : Stage procs s fr J₁ view₁ L₁)
    (ht : ∀ f, J₁ f → Stage procs t f J₂ view₂ (K (view₁ f))) :
    Stage procs (.seq s t) fr J₂ view₂ (L₁.bind K) := by
  classical
  obtain ⟨d, hd, hA, hv, he⟩ := hs
  let dt : Frame → Dist Frame := fun f =>
    if h : J₁ f then Classical.choose (ht f h) else Dist.pure f
  have hdt : ∀ f, J₁ f → LawEx procs t f (fun o => o.fr) (dt f) ∧ (dt f).All J₂ ∧
      Dist.EqE ((dt f).map view₂) (K (view₁ f)) ∧ (K (view₁ f)).Valid := fun f hf => by
    have := Classical.choose_spec (ht f hf)
    simp only [dt, hf, ↓reduceDIte]
    exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩
  have hJ : ∀ f, d.Supp f → J₁ f := fun f hf => Dist.all_iff_supp.1 hA f hf
  refine ⟨d.bind dt, ?_, ?_, ?_, ?_⟩
  · have := lawEx_seq (d := d) (projf := fun a => a) (k := dt) frameProj_fr
      (by simpa using hd) (fun a ha => (hdt a (hJ a ha)).1)
    exact this
  · exact Dist.all_bind_supp fun a ha => (hdt a (hJ a ha)).2.1
  · exact Dist.valid_bind hv fun a _ => hK a
  · intro φ
    rw [Dist.expect_map, Dist.expect_bind]
    have h1 : (L₁.bind K).expect φ = L₁.expect fun v => (K v).expect φ := Dist.expect_bind _ _ _
    rw [h1, ← he (fun v => (K v).expect φ), Dist.expect_map]
    refine Dist.expect_congr fun a ha => ?_
    have := (hdt a (hJ a ha)).2.2.1 φ
    rw [Dist.expect_map] at this
    exact this

/-- A deterministic prefix. -/
theorem seq_det {s t : Stmt} {fr fr' : Frame} {J : Frame → Prop} {view : Frame → V}
    {L : Dist V} (hs : LawEx procs s fr (fun o => o.fr) (Dist.pure fr'))
    (ht : Stage procs t fr' J view L) : Stage procs (.seq s t) fr J view L := by
  obtain ⟨d, hd, hA, hv, he⟩ := ht
  exact ⟨d, lawEx_seq_dl frameProj_fr hs hd, hA, hv, he⟩

/-- `ite` with a guard decided by the invariant on the input frame. -/
theorem ite {c : Expr} {s t : Stmt} {fr : Frame} {J : Frame → Prop} {view : Frame → V}
    {L : Dist V} (h : Stage procs (if evalE fr c ≠ 0 then s else t) fr J view L) :
    Stage procs (.ite c s t) fr J view L := by
  obtain ⟨d, hd, hA, hv, he⟩ := h
  exact ⟨d, lawEx_ite frameProj_fr hd, hA, hv, he⟩

/-- Unfold one iteration of a `while` whose guard is true. -/
theorem while_step {c : Expr} {body : Stmt} {fr : Frame} {J : Frame → Prop} {view : Frame → V}
    {L : Dist V} (hc : evalE fr c ≠ 0)
    (h : Stage procs (.seq body (.while c body)) fr J view L) :
    Stage procs (.while c body) fr J view L := by
  obtain ⟨d, ⟨T, S, hd⟩, hA, hv, he⟩ := h
  refine ⟨d, ⟨_, max fr.size S, (lawSpec_while_step frameProj_fr hc hd).mono le_rfl ?_⟩, hA, hv,
    he⟩
  rw [natCast_max]

/-- `while` with a guard exit. -/
theorem while_exit {c : Expr} {body : Stmt} {fr : Frame} {J : Frame → Prop} (view : Frame → V)
    (hc : evalE fr c = 0) (hJ : J fr) :
    Stage procs (.while c body) fr J view (Dist.pure (view fr)) :=
  Stage.det view ⟨_, _, lawSpec_while_exit hc⟩ hJ

theorem valid_iter' {α : Type} {step : α → Dist α} (cont : α → Prop)
    (hstep : ∀ a, cont a → (step a).Valid) (n : ℕ) : ∀ a, (Dist.iter step cont n a).Valid := by
  classical
  induction n with
  | zero => intro a; exact Dist.valid_pure a
  | succ n ih =>
    intro a
    by_cases h : cont a
    · rw [Dist.iter_succ_of_cont h]; exact Dist.valid_bind_all (hstep a h) ih
    · rw [Dist.iter_of_not_cont h]; exact Dist.valid_pure a

/-- **The `while` rule.** `view` determines the guard (`cont`) on invariant frames; the body is a
`Stage` realizing the one-step law `step`, with the variant `μ` strictly decreasing and
vanishing only when the guard is false. The loop realizes the bounded iterate of `step`. -/
theorem while_ind {c : Expr} {body : Stmt} {J : Frame → Prop} {view : Frame → V}
    (μ : Frame → ℕ) (step : V → Dist V) (cont : V → Prop)
    (hstep : ∀ v, cont v → (step v).Valid)
    (hc : ∀ f, J f → (evalE f c ≠ 0 ↔ cont (view f)))
    (hμ0 : ∀ f, J f → μ f = 0 → evalE f c = 0)
    (hbody : ∀ f, J f → evalE f c ≠ 0 →
      Stage procs body f (fun f' => J f' ∧ μ f' < μ f) view (step (view f))) :
    ∀ (n : ℕ) (f : Frame), J f → μ f ≤ n →
      Stage procs (.while c body) f J view (Dist.iter step cont n (view f)) := by
  intro n
  induction n with
  | zero =>
    intro f hJ hμ
    have h0 := hμ0 f hJ (Nat.le_zero.1 hμ)
    simpa using Stage.while_exit (procs := procs) (body := body) view h0 hJ
  | succ n ih =>
    intro f hJ hμ
    by_cases h0 : evalE f c = 0
    · rw [Dist.iter_of_not_cont (fun h => (hc f hJ).2 h h0)]
      exact Stage.while_exit view h0 hJ
    · have hcont := (hc f hJ).1 h0
      rw [Dist.iter_succ_of_cont hcont]
      refine Stage.while_step h0 (Stage.seq (K := Dist.iter step cont n)
        (fun v => valid_iter' cont hstep n v) (hbody f hJ h0) fun f' hf' => ?_)
      exact ih f' hf'.1 (by omega)

end Stage

/-- A deterministic run of a list of statements, from `f` to `f'`. -/
def DetRun (procs : List Stmt) : List Stmt → Frame → Frame → Prop
  | [], f, f' => f = f'
  | s :: ss, f, f' => ∃ f₁, LawEx procs s f (fun o => o.fr) (Dist.pure f₁) ∧ DetRun procs ss f₁ f'

theorem FP_seqs_cons_ne (s : Stmt) (rest : List Stmt) (h : rest ≠ []) :
    FP.seqs (s :: rest) = .seq s (FP.seqs rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons r rs => rfl

/-- A deterministic prefix of a `seqs` list. -/
theorem Stage.seqs_det {V : Type} {procs : List Stmt} {J : Frame → Prop} {view : Frame → V}
    {L : Dist V} (tl : List Stmt) (htl : tl ≠ []) :
    ∀ (l : List Stmt) {f f' : Frame}, DetRun procs l f f' →
      Stage procs (FP.seqs tl) f' J view L → Stage procs (FP.seqs (l ++ tl)) f J view L := by
  intro l
  induction l with
  | nil => intro f f' h ht; subst h; simpa using ht
  | cons s ss ih =>
    intro f f' h ht
    obtain ⟨f₁, hs, hrest⟩ := h
    have hne : ss ++ tl ≠ [] := fun h0 => htl (List.append_eq_nil_iff.1 h0).2
    rw [List.cons_append, FP_seqs_cons_ne s _ hne]
    exact Stage.seq_det hs (ih hrest ht)

/-- The final conversion: a `Stage` whose view is a frame projection gives a `LawEx`. -/
theorem Stage.toLawEx {V : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {J : Frame → Prop} (proj : Frame → V) {L : Dist V} (h : Stage procs s fr J proj L) :
    LawEx procs s fr (fun o => proj o.fr) L := by
  obtain ⟨d, hd, -, hv, he⟩ := h
  exact (hd.map proj).congr_prob hv fun P => (he.prob P)

end IntegerFactorization.Model
