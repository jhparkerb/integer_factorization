import IntegerFactorization.Sec6.ProgLawDet
import IntegerFactorization.Sec6.DescentLawStage

/-!
# `LawEx` with a support postcondition (program-semantics work, Sec. 6)

`LawP procs s fr P`: `s` run from `fr` realizes some law on frames with finite space, all of whose
atoms satisfy `P`. Rules: `lawP_seq`, `lawP_ite`, `lawP_call_ret` (a call whose callee law is a
distribution), `lawP_while` (a loop with an invariant and a strict `ℕ` variant: the reachable
states are finite because the layer of states reachable in `n` steps is finite and the variant
bounds the depth, so no register bounds are needed).

`LawP` is `Stage` (Sec6/DescentLawStage.lean) with the trivial view (`lawP_iff_stage`): every
`LawEx` law is valid, so the abstract-law conjuncts of `Stage` are vacuous. It is kept as its own
definition (flat `∃ d, _ ∧ _` shape, destructured by its users); the `Stage` rules apply through
`lawP_iff_stage`.

**Why there are five loop rules.** They have different outputs and do not collapse:
* `lawEx_while_nat` / `lawEx_forS_nat` and the `_iter` forms (Sec6/ProgLawDet.lean): deterministic
  loop with a known round count, output a `pure` final frame;
* `DetE.while_` / `DetE.for_` (Sec6/DescentLawDet.lean): deterministic loop with an `ℕ` variant,
  output `∃` an exit frame;
* `Stage.while_ind` (Sec6/DescentLawStage.lean): probabilistic loop, output an abstract
  `Dist.iter` law through a view;
* `lawP_while` (this file): probabilistic loop with invariant and variant, output only a support
  postcondition (finite reachable layers, no abstract law needed).
-/

namespace IntegerFactorization.Dist

open Classical in
theorem finite_supp_atoms {α : Type} (d : Dist α) : Set.Finite {a | d.Supp a} :=
  (Finset.finite_toSet (d.atoms.map Prod.snd).toFinset).subset fun a ⟨w, hw⟩ => by
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨(w, a), hw, rfl⟩

open Classical in
theorem prob_bind_const {α β : Type} {d : Dist α} (hd : d.Valid) (o : β) (P : β → Prop) :
    (d.bind fun _ => pure o).prob P = (pure o : Dist β).prob P := by
  unfold prob
  rw [expect_bind]
  simp only [expect_pure]
  have h := expect_const_mul d (if P o then (1 : ℝ) else 0) (fun _ => (1 : ℝ))
  have hm : d.expect (fun _ => (1 : ℝ)) = 1 := hd.2
  simp only [mul_one] at h
  rw [h, hm, mul_one]

end IntegerFactorization.Dist

namespace IntegerFactorization.Model

open scoped ENNReal

/-- Some law of `s` from `fr`, with finite space, supported on frames satisfying `P`. -/
def LawP (procs : List Stmt) (s : Stmt) (fr : Frame) (P : Frame → Prop) : Prop :=
  ∃ d : Dist Frame, LawEx procs s fr (fun o => o.fr) d ∧ d.All P

/-- `LawP` is `Stage` with the trivial view. -/
theorem lawP_iff_stage {procs : List Stmt} {s : Stmt} {fr : Frame} {P : Frame → Prop} :
    LawP procs s fr P ↔ Stage procs s fr P (fun _ => PUnit.unit) (Dist.pure PUnit.unit) := by
  constructor
  · rintro ⟨d, hd, hA⟩
    have hv : d.Valid := by obtain ⟨_, _, h⟩ := hd; exact h.valid
    refine ⟨d, hd, hA, Dist.valid_pure _, fun φ => ?_⟩
    have h := Dist.expect_const_mul d (φ PUnit.unit) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [Dist.expect_map, Dist.expect_pure]
    have hm : d.expect (fun _ => (1 : ℝ)) = 1 := hv.2
    exact h.trans (by rw [hm, mul_one])
  · rintro ⟨d, hd, hA, -, -⟩
    exact ⟨d, hd, hA⟩

theorem LawP.mono {procs : List Stmt} {s : Stmt} {fr : Frame} {P Q : Frame → Prop}
    (h : LawP procs s fr P) (hPQ : ∀ f, P f → Q f) : LawP procs s fr Q := by
  obtain ⟨d, hd, hA⟩ := h
  exact ⟨d, hd, fun x hx => hPQ _ (hA x hx)⟩

theorem lawP_of_pure {procs : List Stmt} {s : Stmt} {fr fr' : Frame} {P : Frame → Prop}
    (h : LawEx procs s fr (fun o => o.fr) (Dist.pure fr')) (hP : P fr') : LawP procs s fr P :=
  ⟨_, h, Dist.all_pure hP⟩

theorem lawP_seq {procs : List Stmt} {s t : Stmt} {fr : Frame} {P1 P2 : Frame → Prop}
    (hs : LawP procs s fr P1) (ht : ∀ a, P1 a → LawP procs t a P2) :
    LawP procs (.seq s t) fr P2 := by
  obtain ⟨d, hd, hA⟩ := hs
  choose! k hk using ht
  have hd' : LawEx procs s fr (fun o => o.fr) (d.map fun a => a) := by
    rwa [Dist.map_id']
  have := lawEx_seq (projf := fun a => a) (projt := fun o => o.fr) frameProj_fr hd' (k := k)
    (fun a ha => (hk a (Dist.all_iff_supp.1 hA a ha)).1)
  exact ⟨_, this, Dist.all_bind_supp fun a ha =>
    (hk a (Dist.all_iff_supp.1 hA a ha)).2⟩

theorem lawP_ite {procs : List Stmt} {c : Expr} {s t : Stmt} {fr : Frame} {P : Frame → Prop}
    (h : LawP procs (if evalE fr c ≠ 0 then s else t) fr P) : LawP procs (.ite c s t) fr P := by
  obtain ⟨d, hd, hA⟩ := h
  exact ⟨d, lawEx_ite frameProj_fr hd, hA⟩

/-- A `call` returning into one array: the callee law (of its array `0`) is a distribution `dl`. -/
theorem lawP_call_ret {procs : List Stmt} {p : ℕ} {args arrArgs : List ℕ} {o : ℕ} {fr : Frame}
    {dl : Dist (List ℤ)}
    (h : LawEx procs (procs.getD p .skip) (calleeFrame fr args arrArgs)
      (fun o => o.fr.getAr 0) dl) :
    LawP procs (.call p args arrArgs [] [o]) fr (fun f => ∃ l, dl.Supp l ∧ f = fr.setAr o l) := by
  have := lawEx_call_out (procs := procs) (p := p) (args := args) (arrArgs := arrArgs)
    (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f) h
  exact ⟨_, this, Dist.all_map_of_supp fun l hl => ⟨l, hl, rfl⟩⟩

theorem lawP_assign_seq {procs : List Stmt} {x : ℕ} {e : Expr} {t : Stmt} {fr : Frame}
    {Q : Frame → Prop} (ht : LawP procs t (fr.setSc x (evalE fr e)) Q) :
    LawP procs (.seq (.assign x e) t) fr Q :=
  lawP_seq (lawP_of_pure (P := fun a => a = fr.setSc x (evalE fr e)) (lawEx_assign procs x e fr)
    rfl) fun _ ha => ha ▸ ht

theorem lawP_assign {procs : List Stmt} {x : ℕ} {e : Expr} {fr : Frame} {Q : Frame → Prop}
    (h : Q (fr.setSc x (evalE fr e))) : LawP procs (.assign x e) fr Q :=
  lawP_of_pure (lawEx_assign procs x e fr) h

theorem lawP_push_seq {procs : List Stmt} {a : ℕ} {e : Expr} {t : Stmt} {fr : Frame}
    {Q : Frame → Prop} (ht : LawP procs t (fr.setAr a (fr.getAr a ++ [evalE fr e])) Q) :
    LawP procs (.seq (.push a e) t) fr Q :=
  lawP_seq (lawP_of_pure (P := fun f => f = fr.setAr a (fr.getAr a ++ [evalE fr e]))
    (lawEx_push procs a e fr) rfl) fun _ ha => ha ▸ ht

theorem lawP_push {procs : List Stmt} {a : ℕ} {e : Expr} {fr : Frame} {Q : Frame → Prop}
    (h : Q (fr.setAr a (fr.getAr a ++ [evalE fr e]))) : LawP procs (.push a e) fr Q :=
  lawP_of_pure (lawEx_push procs a e fr) h

theorem lawP_pop_seq_aux {procs : List Stmt} {a : ℕ} {t : Stmt} {fr : Frame}
    {Q : Frame → Prop} (ht : LawP procs t (fr.setAr a (fr.getAr a).dropLast) Q) :
    LawP procs (.seq (.pop a) t) fr Q := by
  have h : LawEx procs (.pop a) fr (fun o => o.fr) (Dist.pure (fr.setAr a (fr.getAr a).dropLast)) :=
    ⟨_, _, lawSpec_det (procs := procs) (s := .pop a) (fr := fr) (fun o => o.fr)
      (o₀ := ⟨fr.setAr a (fr.getAr a).dropLast, 0, fr.size + 1,
        max fr.size (fr.setAr a (fr.getAr a).dropLast).size⟩) (f := 1)
      (fun ω => by simp [exec])⟩
  exact lawP_seq (lawP_of_pure (P := fun f => f = fr.setAr a (fr.getAr a).dropLast) h rfl)
    fun _ ha => ha ▸ ht

theorem lawP_clear_seq {procs : List Stmt} {a : ℕ} {t : Stmt} {fr : Frame} {Q : Frame → Prop}
    (ht : LawP procs t (fr.setAr a []) Q) : LawP procs (.seq (.clear a) t) fr Q :=
  lawP_seq (lawP_of_pure (P := fun f => f = fr.setAr a []) (lawEx_clear procs a fr) rfl)
    fun _ ha => ha ▸ ht

theorem lawP_skip {procs : List Stmt} {fr : Frame} {Q : Frame → Prop} (h : Q fr) :
    LawP procs .skip fr Q :=
  lawP_of_pure (lawEx_skip procs fr) h

theorem lawP_when_pos {procs : List Stmt} {c : Expr} {s : Stmt} {fr : Frame} {Q : Frame → Prop}
    (hc : evalE fr c ≠ 0) (hs : LawP procs s fr Q) : LawP procs (.ite c s .skip) fr Q :=
  lawP_ite (by rw [ite_eq_left hc]; exact hs)

theorem lawP_when_neg {procs : List Stmt} {c : Expr} {s : Stmt} {fr : Frame} {Q : Frame → Prop}
    (hc : ¬ evalE fr c ≠ 0) (hQ : Q fr) : LawP procs (.ite c s .skip) fr Q :=
  lawP_ite (by rw [ite_eq_right hc]; exact lawP_skip hQ)

/-- Layers of the states reachable in `n` loop iterations. -/
def whileLayer (Inv : Frame → Prop) (c : Expr) (D : Frame → Dist Frame) (f0 : Frame) :
    ℕ → Set Frame
  | 0 => {f0}
  | n + 1 => {b | ∃ a ∈ whileLayer Inv c D f0 n, Inv a ∧ evalE a c ≠ 0 ∧ (D a).Supp b}

theorem whileLayer_finite (Inv : Frame → Prop) (c : Expr) (D : Frame → Dist Frame) (f0 : Frame) :
    ∀ n, (whileLayer Inv c D f0 n).Finite := by
  intro n
  induction n with
  | zero => exact Set.finite_singleton f0
  | succ n ih =>
    refine (ih.biUnion fun a _ => Dist.finite_supp_atoms (D a)).subset ?_
    rintro b ⟨a, ha, _, _, hb⟩
    exact Set.mem_biUnion ha hb

/-- **A `while` loop with an invariant and a strict variant.** -/
theorem lawP_while {procs : List Stmt} {c : Expr} {body : Stmt}
    (Inv : Frame → Prop) (var : Frame → ℕ)
    (hstop : ∀ a, Inv a → var a = 0 → evalE a c = 0)
    (hbody : ∀ a, Inv a → evalE a c ≠ 0 →
      LawP procs body a (fun b => Inv b ∧ var b < var a))
    (f0 : Frame) (h0 : Inv f0) :
    LawP procs (.while c body) f0 (fun b => Inv b ∧ evalE b c = 0) := by
  classical
  have hb : ∀ a, ∃ D : Dist Frame, Inv a → evalE a c ≠ 0 →
      LawEx procs body a (fun o => o.fr) D ∧ D.All (fun b => Inv b ∧ var b < var a) := by
    intro a
    by_cases h : Inv a ∧ evalE a c ≠ 0
    · obtain ⟨D, hD, hA⟩ := hbody a h.1 h.2
      exact ⟨D, fun _ _ => ⟨hD, hA⟩⟩
    · exact ⟨Dist.pure a, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hb
  let L := whileLayer Inv c D f0
  let I : ℕ → Frame → Prop := fun k a =>
    ∃ n, a ∈ L n ∧ Inv a ∧ var a + n ≤ var f0 ∧ var a ≤ k
  have hfin : {a | ∃ k, I k a}.Finite := by
    refine (((Finset.range (var f0 + 1)).finite_toSet).biUnion
      fun n _ => whileLayer_finite Inv c D f0 n).subset ?_
    rintro a ⟨k, n, hn, _, hv, _⟩
    exact Set.mem_biUnion (x := n) (by simp; omega) hn
  have key := lawEx_while_fin (procs := procs) (c := c) (body := body) (σ := Frame)
    (fun a => a) D I hfin
    (fun a ⟨n, _, hI, _, hk⟩ => hstop a hI (by omega))
    (fun a ⟨k, n, _, hI, _, _⟩ hc => by
      have := (hD a hI hc).1
      simpa [Dist.map_id'] using this)
    (fun k a ⟨n, hn, hI, hv, hk⟩ hc => by
      refine Dist.all_iff_supp.2 fun b hb => ?_
      have hall := Dist.all_iff_supp.1 (hD a hI hc).2 b hb
      exact ⟨n + 1, ⟨a, hn, hI, hc, hb⟩, hall.1, by omega, by omega⟩)
  have hall : ∀ k a, I k a →
      (Dist.iter D (fun a => evalE a c ≠ 0) k a).All (fun b => Inv b ∧ evalE b c = 0) := by
    intro k
    induction k with
    | zero =>
      intro a ⟨n, _, hI, _, hk⟩
      rw [Dist.iter_zero]
      exact Dist.all_pure ⟨hI, hstop a hI (by omega)⟩
    | succ k ih =>
      intro a hIa
      obtain ⟨n, hn, hI, hv, hk⟩ := hIa
      by_cases hc : evalE a c ≠ 0
      · rw [Dist.iter_succ_of_cont (step := D) (cont := fun a => evalE a c ≠ 0) hc]
        refine Dist.all_bind_supp fun b hb => ih b ?_
        have hall := Dist.all_iff_supp.1 (hD a hI hc).2 b hb
        exact ⟨n + 1, ⟨a, hn, hI, hc, hb⟩, hall.1, by omega, by omega⟩
      · rw [Dist.iter_of_not_cont (step := D) (cont := fun a => evalE a c ≠ 0) hc]
        exact Dist.all_pure ⟨hI, not_not.1 hc⟩
  have h := key (var f0) f0 ⟨0, rfl, h0, by omega, le_rfl⟩
  refine ⟨Dist.iter D (fun a => evalE a c ≠ 0) (var f0) f0, ?_, ?_⟩
  · simpa [Dist.map_id'] using h
  · exact hall _ _ ⟨0, rfl, h0, by omega, le_rfl⟩

/-- Compose a `LawP` first statement with a second statement of point-mass output. -/
theorem lawEx_of_lawP_seq {procs : List Stmt} {s t : Stmt} {fr : Frame} {P : Frame → Prop}
    {β : Type} {projt : Outcome → β} {o : β} (hproj : FrameProj projt)
    (hs : LawP procs s fr P)
    (ht : ∀ a, P a → LawEx procs t a projt (Dist.pure o)) :
    LawEx procs (.seq s t) fr projt (Dist.pure o) := by
  obtain ⟨d, hd, hA⟩ := hs
  have hv : d.Valid := by obtain ⟨_, _, h⟩ := hd; exact h.valid
  have hd' : LawEx procs s fr (fun o => o.fr) (d.map fun a => a) := by
    rwa [Dist.map_id']
  have := lawEx_seq (projf := fun a => a) (projt := projt) hproj hd' (k := fun _ => Dist.pure o)
    (fun a ha => ht a (Dist.all_iff_supp.1 hA a ha))
  exact this.congr_prob (Dist.valid_pure _) fun P => (Dist.prob_bind_const hv o P).symm

end IntegerFactorization.Model
