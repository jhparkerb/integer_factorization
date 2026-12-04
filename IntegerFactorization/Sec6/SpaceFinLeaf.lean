module

public import IntegerFactorization.Sec6.SpaceFinBase

@[expose] public section

/-!
# Bounded space with finitely many outputs: the §2.1 samplers and the capped draws

The §2.1 samplers (PDF p. 8: expected time and "deterministic space") return, on every coin
sequence, an output of size `≤ s` in space `≤ s` (`SamplerSpec`); there are finitely many such
outputs (`Comp.finite_bits_*`). The capped draws of Definition 6.1 (PDF p. 45: "capping every
elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts", the caps of Lemma 4.2(2), Lemma 4.3
and Lemma 5.1(3)) are overwrite loops of a bounded number of such draws and §2.1 deterministic
steps, so they are `FinB`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

theorem finB_drawU (K T : ℕ) : (prim.drawU K T).FinB := by
  unfold drawU
  split
  · next h =>
    exact Comp.finB_of_samplerSpec (prim.uniformCapped K T h.1 h.2).2.1
      (Comp.finite_bits_option (Comp.finite_bits_nat _))
  · exact Comp.finB_pure _

theorem finB_drawB (P Q T : ℕ) : (prim.drawB P Q T).FinB := by
  unfold drawB
  split
  · next h =>
    exact Comp.finB_of_samplerSpec (prim.bernoulli P Q T h.1 h.2.1 h.2.2).2.1
      (Comp.finite_bits_option (Comp.finite_bits_bool _))
  · exact Comp.finB_pure _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_drawU _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_drawB _ _ _ _)

theorem finB_modC (p : ℤ) (N : ℕ) : (prim.modC p N).FinB := by unfold modC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_modC _ _ _)

theorem finB_powC (a : ℤ) (k : ℕ) : (prim.powC a k).FinB := by unfold powC powPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_powC _ _ _)

theorem finB_divC (a b : ℤ) : (prim.divC a b).FinB := by unfold divC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_divC _ _ _)

theorem finB_subC (a b : ℤ) : (prim.subC a b).FinB := DetCost.finB_run _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_subC _ _ _)

theorem finB_dvdC (p n : ℤ) : (prim.dvdC p n).FinB := by unfold dvdC; finB_tac
theorem finB_gcdC (a b : ℤ) : (prim.gcdC a b).FinB := by unfold gcdC; finB_tac
theorem finB_resC (a b : ℤ) (p : ℕ) : (prim.resC a b p).FinB := by unfold resC; finB_tac
theorem finB_polyLogC {α : Type} {N : ℕ}
    (k : StatedCost (prim.C * lg N ^ prim.C) (prim.C * lg N ^ prim.C)) (v : α) :
    (prim.polyLogC k v).FinB :=
  Comp.finB_charge _ _ _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_dvdC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_gcdC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_resC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_polyLogC _ _ _)

theorem finB_prodC {γ : Type} {term : γ → Comp ℤ} (h : ∀ x, (term x).FinB) (l : List γ)
    (acc : ℤ) : (prim.prodC term l acc).FinB := by
  unfold prodC prodPass
  exact Comp.finB_iterate (fun x _ => Comp.finB_bind (h x) fun _ => DetCost.finB_run _) l acc

theorem finB_vcapC (p : ℤ) (k : ℕ) (Y : ℤ) (m : ℕ) : (prim.vcapC p k Y m).FinB := by
  unfold vcapC vcapPass; finB_tac

theorem finB_stripC (q : ℤ) (f : ℕ) (x : ℤ) : (prim.stripC q f x).FinB := by
  unfold stripC stripPass; finB_tac

theorem finB_hornerC (cf : ℕ → ℤ) (a b : ℤ) (k : ℕ) (acc bp : ℤ) :
    (prim.hornerC cf a b k acc bp).FinB := by
  unfold hornerC hornerPass; finB_tac

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_vcapC _ _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_stripC _ _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_hornerC _ _ _ _ _ _ _)

/-! ### The vector loop `mapC` (its other branch is never reached) -/

theorem allOut_iterate_mapPass {α : Type} [Sized α] {n : ℕ} (f : Fin n → Comp α) :
    ∀ (xs : List (Fin n)) (l : List α),
      (Comp.iterate (Comp.mapPass f) xs l).AllOut fun r => r.length = l.length + xs.length
  | [], l => Comp.allOut_pure (by simp)
  | x :: xs, l => fun ω r hr => by
    rw [Comp.out_iterate_cons] at hr
    obtain ⟨l', hl', hr⟩ := Option.bind_eq_some_iff.1 hr
    have h1 : l'.length = l.length + 1 :=
      (Comp.allOut_bind_any (P := fun r : List α => r.length = l.length + 1)
        fun a => Comp.allOut_pure (by simp)) _ _ hl'
    have h2 := allOut_iterate_mapPass f xs l' _ _ hr
    simp only [List.length_cons] at h2 ⊢
    omega

theorem _root_.IntegerFactorization.Comp.finB_mapC {α : Type} [Sized α] (n : ℕ)
    {f : Fin n → Comp α} (hf : ∀ i, (f i).FinB) : (Comp.mapC n f).FinB := by
  unfold Comp.mapC
  refine Comp.finB_bind_reach (fun l => l.length = n)
    (Comp.finB_iterate (fun i l => Comp.finB_bind (hf i) fun _ => Comp.finB_pure _) _ _)
    (fun ω r hr => by simpa using allOut_iterate_mapPass f (List.finRange n) [] ω r hr)
    fun l hl => ?_
  rw [dite_eq_left_of_eq_true (eq_true hl)]
  exact Comp.finB_pure _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_mapC)

/-! ### The lattice-point sampler (Lemma 4.2(2), PDF pp. 29–30) -/

theorem finB_drawVec (T n : ℕ) (K : Fin n → ℕ) : (prim.drawVec T n K).FinB := by
  unfold drawVec
  refine Comp.finB_iterate (fun i s => ?_) _ _
  rcases s with _ | v
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (prim.finB_drawU _ _) fun _ => Comp.finB_pure _

theorem finB_dotC (n : ℕ) (a b : Fin n → ℤ) : (prim.dotC n a b).FinB := by
  unfold dotC dotPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_dotC _ _ _ _)

theorem finB_rdC (p : ℤ) (N : ℕ) : (prim.rdC p N).FinB := by unfold rdC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_rdC _ _ _)

theorem finB_detC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (u : Fin n → ℕ) : (prim.detC N b A c0 h u).FinB := by unfold detC; finB_tac

theorem finB_propDetC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (R : Fin n → ℕ) (u : Fin n → ℕ) : (prim.propDetC N b A c0 h R u).FinB :=
  Comp.finB_bind (prim.finB_detC _ _ _ _ _ _) fun _ => Comp.finB_pure _

theorem finB_entC {n : ℕ} (N m : ℕ) (j : Fin n) : (prim.entC N m j).FinB := by
  unfold entC; finB_tac

theorem finB_lllC {n : ℕ} (N : ℕ) (e : Fin n → ℤ) : (prim.lllC N e).FinB := by
  unfold lllC; finB_tac

theorem finB_elimEntryC (D D' a x y : ℤ) : (prim.elimEntryC D D' a x y).FinB := by
  unfold elimEntryC
  split_ifs
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
      fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ =>
        Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_elimRowOpC {n : ℕ} (D D' : ℤ) (u : Fin n → ℤ) (r : Fin n)
    (X : Fin n → Fin n → ℤ) : (prim.elimRowOpC D D' u r X).FinB :=
  Comp.finB_mapC _ fun i => by
    split_ifs
    · exact Comp.finB_pure _
    · exact Comp.finB_mapC _ fun _ => prim.finB_elimEntryC _ _ _ _ _

theorem finB_elimPassC {n : ℕ} (k : ℕ) (s : Option (AdjElim.ElimSt n)) :
    (prim.elimPassC k s).FinB := by
  rcases s with _ | ⟨D, U, V⟩
  · exact Comp.finB_pure _
  · by_cases hk : k < n
    · simp only [elimPassC, hk, ↓reduceDIte]
      rcases AdjElim.pivotRow U k hk with _ | r
      · exact Comp.finB_pure _
      · exact Comp.finB_bind (prim.finB_elimRowOpC _ _ _ _ _) fun _ =>
          Comp.finB_bind (prim.finB_elimRowOpC _ _ _ _ _) fun _ => Comp.finB_pure _
    · simp only [elimPassC, hk, ↓reduceDIte]; exact Comp.finB_pure _

theorem finB_adjReadEntryC (N : ℕ) (ε D v : ℤ) : (prim.adjReadEntryC N ε D v).FinB := by
  unfold adjReadEntryC
  split_ifs
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ =>
      Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_adjReadC {n : ℕ} (N : ℕ) (s : Option (AdjElim.ElimSt n)) :
    (prim.adjReadC N s).FinB := by
  rcases s with _ | ⟨D, U, V⟩
  · exact Comp.finB_pure _
  · refine Comp.finB_mapC _ fun l => ?_
    rcases AdjElim.readRow U l with _ | j
    · exact Comp.finB_pure _
    · exact Comp.finB_mapC _ fun _ => prim.finB_adjReadEntryC _ _ _ _

theorem finB_aadjC {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) : (prim.aadjC N b).FinB :=
  Comp.finB_bind (Comp.finB_iterate (prim.finB_elimPassC) _ _) fun _ => prim.finB_adjReadC _ _

theorem finB_pow2C (k : ℕ) : (prim.pow2C k).FinB := by unfold pow2C pow2Pass; finB_tac

theorem finB_csqrtC (X : ℤ) (f : ℕ) (lo hi : ℤ) : (prim.csqrtC X f lo hi).FinB := by
  unfold csqrtC csqrtPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_entC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_lllC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_aadjC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_pow2C _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_csqrtC _ _ _ _ _)

theorem finB_etaC (d G : ℕ) : (prim.etaC d G).FinB := by unfold etaC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_etaC _ _ _)

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

open Primitives

theorem finB_latSetup
    (m : ℕ) : (latSetup prim P m).FinB := by unfold latSetup; finB_tac

theorem finB_latBounds (R : Fin (P.d + 1) → ℕ) (η : ℤ) : (latBounds prim P R η).FinB := by
  unfold latBounds; finB_tac

theorem finB_latProp (hK : Fin (P.d + 1) → ℤ × ℕ) (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ)
    (r : ℕ) (R : Fin (P.d + 1) → ℕ) : (latProp prim P hK b A r R).FinB := by
  unfold latProp
  refine Comp.finB_bind (prim.finB_drawVec _ _ _) fun o => ?_
  rcases o with _ | u
  · exact Comp.finB_pure _
  · exact prim.finB_propDetC _ _ _ _ _ _ _

theorem finB_latDraw (m r : ℕ)
    (R : Fin (P.d + 1) → ℕ) : (latDraw prim P m r R).FinB := by
  unfold latDraw
  refine Comp.finB_bind (finB_latSetup prim P m) fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (finB_latBounds prim P R η) fun _ =>
      Comp.finB_capLoop (finB_latProp prim P _ _ _ _ _) _

/-! ### The radius sampler (PDF p. 30) -/

theorem finB_zetaComp : (P.zetaComp prim).FinB := by unfold zetaComp zetaPass; finB_tac

theorem finB_radiusSampler : (P.radiusSampler prim).FinB := by
  unfold radiusSampler radiiDraw radiusPass radiusDraw Comp.bitsDraw Comp.bitPass radiusSearchC
    searchPass sTilC Primitives.scaledShatC Primitives.fxPowC Primitives.fxPowPass Primitives.powC
    Primitives.powPass Primitives.divC Primitives.subC
  refine Comp.finB_bind (finB_zetaComp prim P) fun z => ?_
  finB_tac

/-! ### The `G_box` draw (Lemma 4.3, PDF p. 32) -/

theorem finB_gboxDraw : (gboxDraw prim P).FinB := by
  unfold gboxDraw gboxProp gboxPair gboxCheck; finB_tac

end Params

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

theorem finB_mNC : (C.mNC prim).FinB := by unfold mNC; finB_tac

theorem finB_rNC : (C.rNC prim).FinB := by unfold rNC f0C hornC hornPass; finB_tac

/-- **The sampler of Lemma 4.2(2)** (PDF pp. 29–30), capped. -/
theorem finB_lapSampler {_sc : StatedStepCosts prim.C} : (C.lapSampler prim).FinB := by
  unfold lapSampler
  exact Comp.finB_bind (C.P.finB_radiusSampler prim) fun _ =>
    Comp.finB_bind (C.finB_mNC prim) fun _ => Comp.finB_bind (C.finB_rNC prim) fun _ =>
      Params.finB_latDraw prim C.P _ _ _

end PolyCtx

/-! ### Lagrange–Gauss (Proposition 2.3, PDF pp. 9, 50) -/

namespace Primitives

variable (prim : Primitives)

theorem finB_nsqC (w : ℤ × ℤ) : (prim.nsqC w).FinB := by unfold nsqC; finB_tac

theorem finB_ipC (v w : ℤ × ℤ) : (prim.ipC v w).FinB := by unfold ipC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_nsqC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_ipC _ _ _)

theorem finB_lgAuxC (fuel : ℕ) (w₁ w₂ : ℤ × ℤ) : (prim.lgAuxC fuel w₁ w₂).FinB := by
  unfold lgAuxC
  refine Comp.finB_bind (Comp.finB_iterate (fun _ s => ?_) _ _) fun _ => Comp.finB_pure _
  unfold lgPassC
  split
  · exact Comp.finB_pure _
  split
  · exact Comp.finB_pure _
  refine Comp.finB_bind ?_ fun r => ?_
  · unfold lgStepC roundDivC subSmulC
    exact Comp.finB_bind (prim.finB_nsqC _) fun _ => Comp.finB_bind (prim.finB_ipC _ _) fun _ =>
      Comp.finB_bind (by finB_tac) fun _ => Comp.finB_bind (by finB_tac) fun _ =>
        Comp.finB_bind (prim.finB_nsqC _) fun _ => Comp.finB_pure _
  · split
    · exact Comp.finB_pure _
    split
    · exact Comp.finB_pure _
    · exact Comp.finB_pure _

theorem finB_lgC (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).FinB := by
  unfold lgC
  refine Comp.finB_bind (prim.finB_nsqC _) fun _ => Comp.finB_bind (prim.finB_nsqC _) fun _ => ?_
  split
  · exact prim.finB_lgAuxC _ _ _
  · exact prim.finB_lgAuxC _ _ _

theorem finB_lgOutC (N z : ℤ) : (prim.lgOutC N z).FinB :=
  Comp.finB_bind (prim.finB_lgC _ _) fun _ => Comp.finB_pure _

end Primitives

/-! ### i.i.d. draws (Lemma 5.1(3), PDF p. 42) -/

theorem Comp.finB_iidDraw {α : Type} [Sized α] {s : Comp (Option α)} (hs : s.FinB) (L : ℕ) :
    (Comp.iidDraw s L).FinB := by
  unfold Comp.iidDraw
  refine Comp.finB_bind (Comp.finB_iterate (fun _ st => ?_) _ _) fun _ => Comp.finB_pure _
  rcases st with _ | l
  · exact Comp.finB_pure _
  · exact Comp.finB_bind hs fun _ => Comp.finB_pure _

end IntegerFactorization
