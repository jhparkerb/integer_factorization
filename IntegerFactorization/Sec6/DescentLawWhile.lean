import IntegerFactorization.Sec6.DescentLawLink
import IntegerFactorization.Sec6.DescentLawUtil

/-!
# Existential `LawSpec` calculus (program-semantics work, Sec. 6)

The program laws of Sec. 6 need the cost bounds of a `LawSpec` only up to "some finite space":
`LawEx` packages `∃ T S, LawSpec ... T S` with `S : ℕ`. Its rules (`lawEx_seq`, `lawEx_ite`,
`lawEx_call_out`, `lawEx_while_fin`) hide all the time/space bookkeeping: the loop rule takes a
loop whose reachable states form a finite set, so that the uniform time and space bounds of
`lawSpec_while_capped` are suprema over a finite set.
-/

namespace IntegerFactorization.Model

open scoped ENNReal

/-- A `LawSpec` with some bounds, the space bound finite. -/
def LawEx {α : Type} (procs : List Stmt) (s : Stmt) (fr : Frame) (proj : Outcome → α)
    (d : Dist α) : Prop :=
  ∃ (T : ℝ≥0∞) (S : ℕ), LawSpec procs s fr proj d T (S : ℝ≥0∞)

theorem LawEx.congr_prob {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d d' : Dist α} (h : LawEx procs s fr proj d) (hv : d'.Valid)
    (hp : ∀ P, d'.prob P = d.prob P) : LawEx procs s fr proj d' := by
  obtain ⟨T, S, h⟩ := h
  exact ⟨T, S, h.congr_prob hv hp⟩

theorem exists_supp_le {α : Type} (d : Dist α) (f : α → ℝ≥0∞) :
    ∃ B, ∀ a, d.Supp a → f a ≤ B :=
  ⟨(d.atoms.map fun x => f x.2).sum, fun a ⟨w, hw⟩ =>
    List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.2 ⟨(w, a), hw, rfl⟩)⟩

theorem exists_supp_le_nat {α : Type} (d : Dist α) (f : α → ℕ) :
    ∃ B : ℕ, ∀ a, d.Supp a → f a ≤ B :=
  ⟨(d.atoms.map fun x => f x.2).sum, fun a ⟨w, hw⟩ =>
    List.single_le_sum (fun _ _ => (Nat.zero_le _)) _ (List.mem_map.2 ⟨(w, a), hw, rfl⟩)⟩

theorem lawEx_assign (procs : List Stmt) (x : ℕ) (e : Expr) (fr : Frame) :
    LawEx procs (.assign x e) fr (fun o => o.fr) (Dist.pure (fr.setSc x (evalE fr e))) :=
  ⟨_, _, lawSpec_det (procs := procs) (s := .assign x e) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr.setSc x (evalE fr e), 0, fr.size + 1 + costE fr e,
      max fr.size (fr.setSc x (evalE fr e)).size⟩) (f := 1) (fun ω => by simp [exec])⟩

theorem lawEx_clear (procs : List Stmt) (a : ℕ) (fr : Frame) :
    LawEx procs (.clear a) fr (fun o => o.fr) (Dist.pure (fr.setAr a [])) :=
  ⟨_, _, lawSpec_det (procs := procs) (s := .clear a) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr.setAr a [], 0, fr.size + 1, max fr.size (fr.setAr a []).size⟩) (f := 1)
    (fun ω => by simp [exec])⟩

theorem lawEx_push (procs : List Stmt) (a : ℕ) (e : Expr) (fr : Frame) :
    LawEx procs (.push a e) fr (fun o => o.fr)
      (Dist.pure (fr.setAr a (fr.getAr a ++ [evalE fr e]))) :=
  ⟨_, _, lawSpec_det (procs := procs) (s := .push a e) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr.setAr a (fr.getAr a ++ [evalE fr e]), 0, fr.size + 1 + costE fr e,
      max fr.size (fr.setAr a (fr.getAr a ++ [evalE fr e])).size⟩) (f := 1)
    (fun ω => by simp [exec])⟩

theorem lawEx_skip (procs : List Stmt) (fr : Frame) :
    LawEx procs .skip fr (fun o => o.fr) (Dist.pure fr) :=
  ⟨_, _, lawSpec_det (procs := procs) (s := .skip) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr, 0, fr.size + 1, fr.size⟩) (f := 1) (fun ω => by simp [exec])⟩

theorem lawEx_coin (procs : List Stmt) (x : ℕ) (fr : Frame) :
    LawEx procs (.coin x) fr (fun o => o.fr)
      ((Dist.bernoulli (1 / 2)).map fun b => fr.setSc x (if b then 1 else 0)) :=
  ⟨_, _, (lawSpec_coin_fr procs x fr).mono le_rfl (by
    rw [natCast_max])⟩

theorem lawEx_seq {α β : Type} {procs : List Stmt} {s t : Stmt} {fr : Frame} {d : Dist α}
    {projf : α → Frame} {projt : Outcome → β} {k : α → Dist β} (hproj : FrameProj projt)
    (hs : LawEx procs s fr (fun o => o.fr) (d.map projf))
    (ht : ∀ a, d.Supp a → LawEx procs t (projf a) projt (k a)) :
    LawEx procs (.seq s t) fr projt (d.bind k) := by
  classical
  obtain ⟨Ts, Ss, hs⟩ := hs
  choose! Tf Sf hf using ht
  obtain ⟨TB, hTB⟩ := exists_supp_le d Tf
  obtain ⟨SB, hSB⟩ := exists_supp_le_nat d Sf
  refine ⟨Ts + TB, max Ss SB, ?_⟩
  have := lawSpec_seq hproj hs (Tt := TB) (St := (SB : ℝ≥0∞)) (fun a ha =>
    (hf a ha).mono (hTB a ha) (Nat.cast_le.2 (hSB a ha)))
  refine this.mono le_rfl ?_
  rw [natCast_max]

theorem supp_pure_eq {α : Type} {a b : α} (h : (Dist.pure a).Supp b) : b = a := by
  obtain ⟨w, hw⟩ := h
  simp only [Dist.pure, List.mem_singleton, Prod.mk.injEq] at hw
  exact hw.2

/-- `seq` with a deterministic first statement. -/
theorem lawEx_seq_dl {β : Type} {procs : List Stmt} {s t : Stmt} {fr fr₁ : Frame}
    {projt : Outcome → β} {d : Dist β} (hproj : FrameProj projt)
    (hs : LawEx procs s fr (fun o => o.fr) (Dist.pure fr₁)) (ht : LawEx procs t fr₁ projt d) :
    LawEx procs (.seq s t) fr projt d := by
  have hv : d.Valid := by obtain ⟨_, _, h⟩ := ht; exact h.valid
  have := lawEx_seq (d := Dist.pure fr₁) (projf := fun a => a) (k := fun _ => d) hproj
    (by simpa using hs) (fun a ha => by rw [supp_pure_eq ha]; exact ht)
  exact this.congr_prob hv fun P => (Dist.prob_pure_bind fr₁ (fun _ => d) P).symm

/-- `assign; t` with the frame after the assignment spelled out. -/
theorem lawEx_assign_seq {β : Type} {procs : List Stmt} {x : ℕ} {e : Expr} {t : Stmt}
    {fr fr' : Frame} {projt : Outcome → β} {d : Dist β} (hproj : FrameProj projt)
    (h : fr.setSc x (evalE fr e) = fr') (ht : LawEx procs t fr' projt d) :
    LawEx procs (.seq (.assign x e) t) fr projt d :=
  lawEx_seq_dl hproj (by rw [← h]; exact lawEx_assign procs x e fr) ht

/-- `seq` with a deterministic second statement. -/
theorem lawEx_seq_dr {α : Type} {procs : List Stmt} {s t : Stmt} {fr : Frame} {d : Dist α}
    {projf h : α → Frame} (hs : LawEx procs s fr (fun o => o.fr) (d.map projf))
    (ht : ∀ a, LawEx procs t (projf a) (fun o => o.fr) (Dist.pure (h a))) :
    LawEx procs (.seq s t) fr (fun o => o.fr) (d.map h) := by
  have hv : (d.map h).Valid := by
    obtain ⟨_, _, h'⟩ := hs
    exact Dist.valid_map _ (Dist.valid_of_valid_map h'.valid)
  have := lawEx_seq (d := d) (projf := projf) (k := fun a => Dist.pure (h a)) frameProj_fr hs
    (fun a _ => ht a)
  refine this.congr_prob hv fun P => ?_
  simp [Dist.prob, Dist.expect_bind, Dist.expect_map, Dist.expect_pure, Function.comp_def]

/-- `seq` with a deterministic second statement, general projection. -/
theorem lawEx_seq_dr' {α β : Type} {procs : List Stmt} {s t : Stmt} {fr : Frame} {d : Dist α}
    {projt : Outcome → β} (hproj : FrameProj projt) {projf : α → Frame} {h : α → β}
    (hs : LawEx procs s fr (fun o => o.fr) (d.map projf))
    (ht : ∀ a, LawEx procs t (projf a) projt (Dist.pure (h a))) :
    LawEx procs (.seq s t) fr projt (d.map h) := by
  have hv : (d.map h).Valid := by
    obtain ⟨_, _, h'⟩ := hs
    exact Dist.valid_map _ (Dist.valid_of_valid_map h'.valid)
  have := lawEx_seq (d := d) (projf := projf) (k := fun a => Dist.pure (h a)) hproj hs
    (fun a _ => ht a)
  refine this.congr_prob hv fun P => ?_
  simp [Dist.prob, Dist.expect_bind, Dist.expect_map, Dist.expect_pure, Function.comp_def]

theorem LawEx.map {β : Type} {procs : List Stmt} {s : Stmt} {fr : Frame} {d : Dist Frame}
    (h : LawEx procs s fr (fun o => o.fr) d) (g : Frame → β) :
    LawEx procs s fr (fun o => g o.fr) (d.map g) := by
  obtain ⟨T, S, h⟩ := h
  exact ⟨T, S, h.map g⟩

theorem lawEx_ite {α : Type} {procs : List Stmt} {c : Expr} {s t : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} (hproj : FrameProj proj)
    (h : LawEx procs (if evalE fr c ≠ 0 then s else t) fr proj d) :
    LawEx procs (.ite c s t) fr proj d := by
  obtain ⟨T, S, h⟩ := h
  exact ⟨_, max fr.size S, (lawSpec_ite hproj h).mono le_rfl (by rw [natCast_max])⟩

theorem lawEx_call_out {α β : Type} {procs : List Stmt} {p : ℕ}
    {args arrArgs rets arrRets : List ℕ} {fr : Frame} {g : Frame → β} {ρ : β → Frame}
    (hρ : ∀ c : Frame, retFrame fr c rets arrRets = ρ (g c)) {proj : Frame → α}
    {dg : Dist β}
    (hcallee : LawEx procs (procs.getD p .skip) (calleeFrame fr args arrArgs)
      (fun o => g o.fr) dg) :
    LawEx procs (.call p args arrArgs rets arrRets) fr (fun o => proj o.fr)
      (dg.map fun b => proj (ρ b)) := by
  obtain ⟨Tc, Sc, h⟩ := hcallee
  obtain ⟨Fr, hFr⟩ := Dist.exists_all_le dg fun b => (ρ b).size
  exact ⟨_, max (fr.size + Sc) Fr, (lawSpec_call_out hρ h (Fo := Sc) le_rfl hFr).mono le_rfl
    (by rw [natCast_max, Nat.cast_add])⟩

/-- **The `while` rule with a finite reachable state set.** If all states reachable in the loop
(`I k a` for some `k`) form a finite set, the cost bounds of the body law are uniform. -/
theorem lawEx_while_fin {procs : List Stmt} {σ : Type} {c : Expr} {body : Stmt}
    (repr : σ → Frame) (step : σ → Dist σ) (I : ℕ → σ → Prop)
    (hfin : {a | ∃ k, I k a}.Finite)
    (hstop : ∀ a, I 0 a → evalE (repr a) c = 0)
    (hbody : ∀ a, (∃ k, I (k + 1) a) → evalE (repr a) c ≠ 0 →
      LawEx procs body (repr a) (fun o => o.fr) ((step a).map repr))
    (hall : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 → (step a).All (I k)) :
    ∀ k a, I k a → LawEx procs (.while c body) (repr a) (fun o => o.fr)
      ((Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a).map repr) := by
  classical
  choose! Tb Sb hb using hbody
  have hmem : ∀ k a, I k a → a ∈ hfin.toFinset := fun k a h => hfin.mem_toFinset.2 ⟨k, h⟩
  have key := lawSpec_while_capped (procs := procs) (c := c) (body := body)
    (Tb := hfin.toFinset.sup Tb)
    (Tc := ((hfin.toFinset.sup fun a => (repr a).size + 1 + costE (repr a) c : ℕ) : ℝ≥0∞))
    (S := ((max (hfin.toFinset.sup Sb) (hfin.toFinset.sup fun a => (repr a).size) : ℕ) : ℝ≥0∞))
    repr step I hstop
    (fun k a hI hc => ⟨(hb a ⟨k, hI⟩ hc).mono (Finset.le_sup (f := Tb) (hmem _ a hI))
      (Nat.cast_le.2 ((Finset.le_sup (f := Sb) (hmem _ a hI)).trans (le_max_left _ _))),
      hall k a hI hc⟩)
    (fun k a hI => ⟨Nat.cast_le.2
      (Finset.le_sup (f := fun a => (repr a).size + 1 + costE (repr a) c) (hmem _ a hI)),
      Nat.cast_le.2 ((Finset.le_sup (f := fun a => (repr a).size) (hmem _ a hI)).trans
        (le_max_right _ _))⟩)
  intro k a hI
  exact ⟨_, _, key k a hI⟩

end IntegerFactorization.Model
