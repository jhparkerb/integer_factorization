module

public import IntegerFactorization.Sec6.PassCoinsC

@[expose] public section

/-!
# Every `SPLIT` of the capped `DescentTree` is a proper divisor (Definition 4.5)

Definition 4.5 (PDF pp. 38–39): "compute `g* := gcd(a g₁ − b g₀, N)`. If `1 < g* < N`, output
`SPLIT(g*)`" (each trial), "`g* := gcd(q, N)` … If `1 < g* < N` output `SPLIT(g*)`" (each node and
child gate). So every `SPLIT(g*)` that `DescentTree` returns is a proper divisor of `N`, on every
coin sequence (`allOut_descentTreeC_split`). Step 3(c) of Definition 6.1 (PDF p. 45) verifies it
again ("if `SPLIT(g*)` is returned, verify and return `g*`"); this lemma says the verification
always passes, so a descent split counts as a hit of the trial (the proof of Theorem 1.1, Step 3,
PDF p. 48: "each trial `m` succeeds (or splits `N` directly)").
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

/-- Every `SPLIT(d)` is a proper divisor of `N`. -/
def DSplitP (N : ℕ) {α : Type} (o : DOut α) : Prop := ∀ d, o = .split d → Proper N d

/-- Every trial `SPLIT(d)` is a proper divisor of `N`. -/
def TSplitP (N : ℕ) {α : Type} (o : TrialStep α) : Prop := ∀ d, o = .split d → Proper N d

/-- Walk a computation whose remaining outputs are never `SPLIT`. -/
macro "nosplit_tac" : tactic => `(tactic| repeat' first
  | exact Comp.allOut_pure (by intro d hd; cases hd)
  | (refine Comp.allOut_bind_any fun _ => ?_)
  | (refine Comp.allOut_ite (fun _ => ?_) (fun _ => ?_))
  | split)

namespace Comp

/-- The gcd gate: `g = gcd(x, N)`; `SPLIT(g)` only if `1 < g < N` (and `g ∣ N`). -/
theorem allOut_gcd_gate {γ : Type} [Sized γ] (prim : Primitives) {P : γ → Prop} (x : ℤ) (N : ℕ)
    {mk : ℕ → γ} {onN : γ} {k : Comp γ} (h1 : ∀ g, 1 < g ∧ g < N → g ∣ N → P (mk g))
    (h2 : P onN) (hk : k.AllOut P) :
    (prim.gcdC x N >>=ᶜ fun g => gateC N g mk onN k).AllOut P :=
  allOut_bind (PhaseC.allOut_gcdC prim x N) fun g hg => by
    unfold gateC
    exact allOut_ite (fun h => allOut_pure (h1 g h hg)) fun _ => allOut_ite
      (fun _ => allOut_pure h2) fun _ => hk

/-- The trial loop returns only the splits of its trials. -/
theorem allOut_trialLoopC_split {α : Type} [Sized α] {N : ℕ} {trial : Comp (TrialStep α)}
    (h : trial.AllOut (TSplitP N)) (T : ℕ) : (trialLoopC trial T).AllOut (DSplitP N) := by
  unfold trialLoopC
  refine allOut_bind (R := TSplitP N) (allOut_iterate (fun u s hs => ?_) _ _
    (by intro d hd; cases hd)) fun s hs => allOut_pure fun d hd => hs d ?_
  · rcases s with _ | _ | g | a
    · exact h
    · exact allOut_pure hs
    · exact allOut_pure hs
    · exact allOut_pure hs
  · rcases s with _ | _ | g | b <;>
      simp only [TrialStep.toDOut, reduceCtorEq, DOut.split.injEq] at hd
    rw [hd]

/-- `seqC` returns only the splits of its bodies. -/
theorem allOut_seqC_split {β γ : Type} [Sized β] {N : ℕ} {body : γ → Comp (DOut (List β))}
    (h : ∀ x, (body x).AllOut (DSplitP N)) (l : List γ) : (seqC body l).AllOut (DSplitP N) := by
  unfold seqC
  refine allOut_iterate (fun x s hs => ?_) _ _ (by intro d hd; cases hd)
  rcases s with _ | g | acc
  · exact allOut_pure hs
  · exact allOut_pure hs
  · show (bindDC (body x) fun r => Comp.pure (DOut.ok (acc ++ r))).AllOut _
    unfold bindDC
    refine allOut_bind (h x) fun o ho => ?_
    rcases o with _ | g | r
    · exact allOut_pure (by intro d hd; cases hd)
    · exact allOut_pure ho
    · exact allOut_pure (by intro d hd; cases hd)

theorem allOut_bindDC_split {α β : Type} [Sized α] {N : ℕ} {c : Comp (DOut α)}
    {f : α → Comp (DOut β)} (hc : c.AllOut (DSplitP N)) (hf : ∀ a, (f a).AllOut (DSplitP N)) :
    (bindDC c f).AllOut (DSplitP N) := by
  unfold bindDC
  refine allOut_bind hc fun o ho => ?_
  rcases o with _ | g | a
  · exact allOut_pure (by intro d hd; cases hd)
  · exact allOut_pure fun d hd => ho d (by cases hd; rfl)
  · exact hf a

end Comp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

theorem allOut_rootTrialC_split [StatedStepCosts prim.C] (s : ℤ) (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).AllOut (TSplitP X.C.P.N) := by
  unfold rootTrialC
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro d hd; cases hd)
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_gcd_gate prim _ _ (fun g h hd d hd' => by cases hd'; exact ⟨h.1, h.2, hd⟩)
    (by intro d hd; cases hd) ?_
  nosplit_tac

theorem allOut_nodeTrialC_split [StatedStepCosts prim.C] (s : ℤ) (ι : Side) (j q : ℕ) (E : ℤ)
    (bd : BoxData)
    (H : List HEntry) : (X.nodeTrialC prim fac s ι j q E bd H).AllOut (TSplitP X.C.P.N) := by
  unfold nodeTrialC
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro d hd; cases hd)
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_gcd_gate prim _ _ (fun g h hd d hd' => by cases hd'; exact ⟨h.1, h.2, hd⟩)
    (by intro d hd; cases hd) ?_
  nosplit_tac

theorem allOut_kidsC_split {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ)
    (fs : List (ℕ × ℕ)) {call : ℕ → ℕ → Comp (DOut (List β))}
    (h : ∀ p r, (call p r).AllOut (DSplitP X.C.P.N)) :
    (X.kidsC prim y cd w fs call).AllOut (DSplitP X.C.P.N) := by
  unfold kidsC
  refine Comp.allOut_seqC_split (fun pe => ?_) fs
  refine Comp.allOut_bind_any fun t => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
  unfold childGateC
  refine Comp.allOut_gcd_gate prim _ _ (fun g h hd d hd' => by cases hd'; exact ⟨h.1, h.2, hd⟩)
    (by intro d hd; cases hd) ?_
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => Comp.allOut_pure (by intro d hd; cases hd)) fun _ => ?_
  exact Comp.allOut_bind_any fun _ => h _ _

theorem allOut_algNodeC_split [StatedStepCosts prim.C] (s : ℤ) :
    ∀ fuel ι q rq H σ, (X.algNodeC prim fac s fuel ι q rq H σ).AllOut (DSplitP X.C.P.N)
  | 0, _, _, _, _, _ => Comp.allOut_pure (by intro d hd; cases hd)
  | fuel + 1, ι, q, rq, H, σ => by
    rw [algNodeC]
    refine Comp.allOut_gcd_gate prim _ _ (fun g h hd d hd' => by cases hd'; exact ⟨h.1, h.2, hd⟩)
      (by intro d hd; cases hd) ?_
    refine Comp.allOut_bind_any fun _ => ?_
    refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
    refine Comp.allOut_bind_any fun _ => ?_
    refine Comp.allOut_ite (fun _ => Comp.allOut_pure (by intro d hd; cases hd)) fun _ => ?_
    refine Comp.allOut_bind_any fun _ => ?_
    refine Comp.allOut_ite (fun _ => Comp.allOut_pure (by intro d hd; cases hd)) fun _ => ?_
    refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
      Comp.allOut_bind_any fun _ => ?_
    refine Comp.allOut_bindDC_split (Comp.allOut_trialLoopC_split
      (X.allOut_nodeTrialC_split prim fac _ _ _ _ _ _ _) _) fun acc => ?_
    refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
    refine Comp.allOut_bindDC_split (X.allOut_kidsC_split prim _ _ _ _ fun p r =>
      allOut_algNodeC_split s fuel _ _ _ _ _) fun _ => ?_
    refine Comp.allOut_bindDC_split (X.allOut_kidsC_split prim _ _ _ _ fun p r =>
      allOut_algNodeC_split s fuel _ _ _ _ _) fun _ => ?_
    exact Comp.allOut_pure (by intro d hd; cases hd)

/-- **Every `SPLIT` of the capped `DescentTree(q₀)` is a proper divisor of `N`** (on every coin
sequence). -/
theorem allOut_descentTreeC_split [StatedStepCosts prim.C] (q₀ : ℕ) :
    (X.descentTreeC prim fac q₀).AllOut (DSplitP X.C.P.N) := by
  unfold descentTreeC
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro d hd; cases hd))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_bindDC_split (Comp.allOut_trialLoopC_split
    (X.allOut_rootTrialC_split prim fac _ _ _ _) _) fun acc => ?_
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_bindDC_split (X.allOut_kidsC_split prim _ _ _ _ fun p r =>
    X.allOut_algNodeC_split prim fac _ _ _ _ _ _ _) fun _ => ?_
  exact Comp.allOut_pure (by intro d hd; cases hd)

end DescCtx

end IntegerFactorization
