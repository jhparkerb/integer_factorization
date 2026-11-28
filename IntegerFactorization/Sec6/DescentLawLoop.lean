import IntegerFactorization.Sec6.DescentLawClose

/-!
# Closeness of the trial loops and of `bindD`/`seqList` (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Real Polynomial Prob

theorem close_trans {α : Type} {d₁ d₂ d₃ : Dist α} {ε ε' : ℝ} (h : Close d₁ d₂ ε)
    (h' : Close d₂ d₃ ε') : Close d₁ d₃ (ε + ε') := fun ψ hψ =>
  (abs_sub_le _ (d₂.expect ψ) _).trans (add_le_add (h ψ hψ) (h' ψ hψ))

theorem valid_bindCap {α β : Type} {d : Dist α} (hd : d.Valid) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    {dflt : Dist β} (hdf : dflt.Valid) {F : α → Dist β} (hF : ∀ a, (F a).Valid) :
    (Dist.bindCap τ d dflt F).Valid :=
  Dist.valid_bind_all (Dist.valid_timeout h0 h1 hd) fun o => by
    cases o
    · exact hdf
    · exact hF _

/-- A capped draw followed by a continuation `δ'`-close to the exact one. -/
theorem close_bindCap {α β : Type} {d : Dist α} (hd : d.Valid) {τ δ' : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) (hδ : 0 ≤ δ') {dflt : Dist β} (hdf : dflt.Valid) {F' F : α → Dist β}
    (hF' : ∀ a, (F' a).Valid) (hF : ∀ a, (F a).Valid) (hc : ∀ a, Close (F' a) (F a) δ') :
    Close (Dist.bindCap τ d dflt F') (d.bind F) (τ + δ') := by
  have hT := Dist.valid_timeout h0 h1 hd
  have hA : Close (Dist.bindCap τ d dflt F') (Dist.bindCap τ d dflt F) (0 + δ') :=
    close_bind_supp hT hT (fun o => by
      cases o
      · exact ⟨hdf, hdf⟩
      · exact ⟨hF' _, hF _⟩) (close_refl _) (fun o _ => by
      cases o
      · exact close_mono (close_refl _) hδ
      · exact hc _)
  have hB : Close (Dist.bindCap τ d dflt F) (d.bind F) τ :=
    close_timeout_bind hd h0 h1 (fun o => by cases o; exact hdf; exact hF _) hF
      (fun _ => rfl)
  exact close_mono (close_trans hA hB) (by linarith)

/-- A capped coin against the exact coin. -/
theorem close_bindCap_map {α β : Type} {d : Dist α} (hd : d.Valid) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) {dflt : Dist β} (hdf : dflt.Valid) (G : α → β) :
    Close (Dist.bindCap τ d dflt fun a => Dist.pure (G a)) (d.map G) τ :=
  close_timeout_map hd h0 h1 (fun o => by cases o; exact hdf; exact Dist.valid_pure _)
    (fun _ => rfl)

theorem close_ite_gen {α : Type} {c : Prop} [Decidable c] {a a' b b' : Dist α} {ε : ℝ}
    (h1 : c → Close a a' ε) (h2 : ¬ c → Close b b' ε) :
    Close (if c then a else b) (if c then a' else b') ε := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h2 hc

/-! ### The trial loop, `bindD`, `seqList`, `childGate` -/

theorem close_trialLoop {α : Type} {tr' tr : Dist (TrialStep α)} {δ : ℝ} (hv' : tr'.Valid)
    (hv : tr.Valid) (h : Close tr' tr δ) :
    ∀ T : ℕ, Close (trialLoop T tr') (trialLoop T tr) (T * δ) := by
  intro T
  induction T with
  | zero => simpa [trialLoop] using close_refl (Dist.pure (DOut.fail : DOut α))
  | succ T ih =>
    have hδ := close_nonneg h
    have hT : 0 ≤ (T : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
    have key := close_bind_supp (d := tr') (d' := tr) (ε := δ) (δ := (T : ℝ) * δ)
      (f := fun x => match x with
        | .skip => trialLoop T tr' | .fail => Dist.pure .fail
        | .split g => Dist.pure (.split g) | .accept a => Dist.pure (.ok a))
      (g := fun x => match x with
        | .skip => trialLoop T tr | .fail => Dist.pure .fail
        | .split g => Dist.pure (.split g) | .accept a => Dist.pure (.ok a))
      hv' hv (fun x => by
        cases x
        · exact ⟨valid_trialLoop T hv', valid_trialLoop T hv⟩
        all_goals exact ⟨Dist.valid_pure _, Dist.valid_pure _⟩) h
      (fun x _ => by
        cases x
        · exact ih
        all_goals exact close_mono (close_refl _) hT)
    have e : ((T + 1 : ℕ) : ℝ) * δ = δ + (T : ℝ) * δ := by push_cast; ring
    rw [e]
    exact key

theorem close_bindD {α β : Type} {d d' : Dist (DOut α)} {f g : α → Dist (DOut β)} {ε δ : ℝ}
    (hd : d.Valid) (hd' : d'.Valid) (hf : ∀ a, (f a).Valid) (hg : ∀ a, (g a).Valid)
    (hδ : 0 ≤ δ) (he : Close d d' ε) (hc : ∀ a, d'.Supp (.ok a) → Close (f a) (g a) δ) :
    Close (DOut.bindD d f) (DOut.bindD d' g) (ε + δ) := by
  unfold DOut.bindD
  refine close_bind_supp hd hd' (fun x => ?_) he (fun x hx => ?_)
  · cases x
    · exact ⟨Dist.valid_pure _, Dist.valid_pure _⟩
    · exact ⟨Dist.valid_pure _, Dist.valid_pure _⟩
    · exact ⟨hf _, hg _⟩
  · cases x
    · exact close_mono (close_refl _) hδ
    · exact close_mono (close_refl _) hδ
    · exact hc _ hx

theorem close_seqList {β γ : Type} (l : List γ) {f g : γ → Dist (DOut (List β))} {e : ℝ}
    (he : 0 ≤ e) (hf : ∀ x, (f x).Valid) (hg : ∀ x, (g x).Valid)
    (h : ∀ x ∈ l, Close (f x) (g x) e) :
    Close (DOut.seqList l f) (DOut.seqList l g) (l.length * e) := by
  induction l with
  | nil => simpa [DOut.seqList] using close_refl (Dist.pure (DOut.ok ([] : List β)))
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hxs : 0 ≤ (xs.length : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he
    have key := close_bindD (d := f x) (d' := g x) (ε := e) (δ := (xs.length : ℝ) * e)
      (f := fun r => DOut.bindD (DOut.seqList xs f) fun rs => Dist.pure (.ok (r ++ rs)))
      (g := fun r => DOut.bindD (DOut.seqList xs g) fun rs => Dist.pure (.ok (r ++ rs)))
      (hf x) (hg x)
      (fun r => DOut.valid_bindD (DOut.valid_seqList xs hf) fun _ => Dist.valid_pure _)
      (fun r => DOut.valid_bindD (DOut.valid_seqList xs hg) fun _ => Dist.valid_pure _)
      hxs (h x (List.mem_cons_self ..)) (fun r _ => by
        have := close_bindD (d := DOut.seqList xs f) (d' := DOut.seqList xs g)
          (ε := (xs.length : ℝ) * e) (δ := 0)
          (f := fun rs => Dist.pure (.ok (r ++ rs))) (g := fun rs => Dist.pure (.ok (r ++ rs)))
          (DOut.valid_seqList xs hf) (DOut.valid_seqList xs hg)
          (fun _ => Dist.valid_pure _) (fun _ => Dist.valid_pure _) le_rfl ih'
          (fun _ _ => close_refl _)
        simpa using this)
    have e' : ((x :: xs).length : ℝ) * e = e + (xs.length : ℝ) * e := by
      simp only [List.length_cons]; push_cast; ring
    rw [e']
    exact key

namespace DescCtx

variable (X : DescCtx)

theorem close_childGate {β : Type} (p : ℕ) (w : ℤ × ℤ) {c c' : Dist (DOut β)} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Close c c' ε) : Close (X.childGate p w c) (X.childGate p w c') ε := by
  unfold childGate
  dsimp only
  split_ifs
  · exact close_mono (close_refl _) hε
  · exact close_mono (close_refl _) hε
  · exact close_mono (close_refl _) hε
  · exact h

end DescCtx

end IntegerFactorization
