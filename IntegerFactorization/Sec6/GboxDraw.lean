import IntegerFactorization.Capped
import IntegerFactorization.Sec6.Caps
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec4.Lemma43.Basic

/-!
# The capped `G_box` draw (Lemma 4.3, PDF p. 32; Definition 6.1 Step 1, PDF p. 45)

Lemma 4.3 (PDF p. 32): "`(g₀, g₁) ∼ Unif(G_box)` (sampled by rejection from `(ℤ ∩ [G, 2G])²` with
acceptance probability `> 1/4`)". Definition 6.1, Step 1 (PDF p. 45): "Draw `(g₀, g₁) ∼
Unif(G_box)` (Lemma 4.3; capped at `⌈10³(L̂₁+1)²⌉` proposals) … restarting the phase on any
timeout", with every elementary uniform-integer draw capped at `⌈10(L̂₁+1)²⌉` attempts.

* `gboxProp`: one proposal — two capped uniform draws `u₀, u₁ ∈ {0, …, G}`, `g_i = G + u_i` (two
  §2.1 additions), and the membership test `gcd(g₀, g₁) = gcd(g₀g₁, 3N) = 1` by the §2.1
  primitives `xgcd` and `mul` and two equality tests `gcd = 1`, each charged as the §2.1
  subtraction (`eqC`; owner rule 2026-11-28: nothing the paper counts is free).
* `gboxDraw = capLoop ⌈10³(L̂₁+1)²⌉ gboxProp`.
* `gboxDraw_some`: every `g ∈ G_box` has the same probability, and `g ∉ G_box` has probability
  `0`: given success the law is `Unif(G_box)`.
* `gboxDraw_none_le`: timeout probability `≤ T_G · 2f + (3/4)^{T_G}`, where `f < 2^{−T_el}` is
  the elementary draw's timeout probability, when `(G + 1)² < 4|G_box|` (acceptance `> 1/4`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- A capped uniform draw on `{0, …, K − 1}` (`T ≥ 1` attempts; a `T = 0` cap times out). -/
noncomputable def drawU (K T : ℕ) : Comp (Option ℕ) :=
  if h : 1 ≤ K ∧ 1 ≤ T then (prim.uniform K T h.1 h.2).1 else Comp.pure none

theorem meas_drawU (K T : ℕ) : (prim.drawU K T).Meas := by
  unfold drawU
  split_ifs with h
  · exact (prim.uniform K T h.1 h.2).2.1.1
  · exact Comp.meas_pure _

theorem drawU_eq (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    prim.drawU K T = (prim.uniform K T hK hT).1 := by
  unfold drawU; rw [dite_eq_left_of_eq_true (eq_true ⟨hK, hT⟩)]

theorem halts_drawU (K T : ℕ) : (prim.drawU K T).Halts := by
  unfold drawU
  split_ifs with h
  · intro ω
    obtain ⟨v, hv, -⟩ := (prim.uniform K T h.1 h.2).2.1.2.2 ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · intro ω; rfl

/-- Binding the capped uniform draw: average the continuation over `none` (probability `f`) and
`some k`, `k < K` (probability `(1 − f)/K` each). -/
theorem outProb_drawU_bind {β : Type} (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) (Q : β → Prop) :
    (prim.drawU K T >>=ᶜ g).outProb Q =
      (g none).outProb Q * failProb (prim.uniform K T hK hT).1 +
        ∑ k ∈ Finset.range K, (g (some k)).outProb Q *
          ((1 - failProb (prim.uniform K T hK hT).1) / K) := by
  rw [drawU_eq prim K T hK hT, Comp.outProb_bind' (prim.uniform K T hK hT).2.1.1 hg,
    prim.lintegral_uniform K T hK hT]

end Primitives

namespace Comp

theorem outProb_of_out {α : Type} {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v)
    (Q : α → Prop) [Decidable (Q v)] : c.outProb Q = if Q v then 1 else 0 := by
  unfold outProb
  by_cases hq : Q v
  · simp [h, hq]
  · simp [h, hq]

end Comp

namespace Params

variable (prim : Primitives) (P : Params)

/-- The membership test `gcd(g₀, g₁) = gcd(g₀ g₁, 3N) = 1`, by `xgcd` and `mul` (§2.1) and the
two charged equality tests `gcd = 1` (`eqC`). Each test's bit is consumed by a branch: the second
gcd is computed only if the first test passes (no free Boolean operation). -/
noncomputable def gboxCheck (g₀ g₁ : ℕ) : Comp (Option (Option (ℕ × ℕ))) :=
  (prim.xgcd g₀ g₁).run >>=ᶜ fun r₁ =>
  prim.eqC r₁.1 1 >>=ᶜ fun t₁ => if t₁ then
    (prim.mul g₀ g₁).run >>=ᶜ fun m =>
    (prim.mul 3 P.N).run >>=ᶜ fun n3 =>
    (prim.xgcd m n3).run >>=ᶜ fun r₂ =>
    prim.eqC r₂.1 1 >>=ᶜ fun t₂ =>
    Comp.pure (if t₂ then some (some (g₀, g₁)) else some none)
  else Comp.pure (some none)

/-- `g_i = G + u_i` (two §2.1 additions), then the membership test. -/
noncomputable def gboxPair (u₀ u₁ : ℕ) : Comp (Option (Option (ℕ × ℕ))) :=
  (prim.add P.G u₀).run >>=ᶜ fun g₀ => (prim.add P.G u₁).run >>=ᶜ fun g₁ =>
    gboxCheck prim P g₀.toNat g₁.toNat

/-- One `G_box` proposal (Lemma 4.3's rejection step). -/
noncomputable def gboxProp : Comp (Option (Option (ℕ × ℕ))) :=
  prim.drawU (P.G + 1) P.Tel >>=ᶜ fun o₀ => match o₀ with
  | none => Comp.pure none
  | some u₀ => prim.drawU (P.G + 1) P.Tel >>=ᶜ fun o₁ => match o₁ with
    | none => Comp.pure none
    | some u₁ => gboxPair prim P u₀ u₁

/-- **The capped `G_box` draw** (Definition 6.1 Step 1, PDF p. 45). -/
noncomputable def gboxDraw : Comp (Option (ℕ × ℕ)) := Comp.capLoop prim P.TGbox (gboxProp prim P)

/-! ### The membership test is deterministic -/

theorem gboxCheck_out (g₀ g₁ : ℕ) (ω : ℕ → Bool) :
    (gboxCheck prim P g₀ g₁).out ω =
      some (if g₀.Coprime g₁ ∧ (g₀ * g₁).Coprime (3 * P.N) then some (some (g₀, g₁))
        else some none) := by
  have h1 := (prim.xgcd g₀ g₁).spec.1
  have h2 := (prim.xgcd ((g₀ : ℤ) * g₁) (3 * (P.N : ℤ))).spec.1
  have h3 : ((g₀ : ℤ) * g₁).gcd (3 * (P.N : ℤ)) = (g₀ * g₁).gcd (3 * P.N) := by
    rw [show ((g₀ : ℤ) * g₁) = ((g₀ * g₁ : ℕ) : ℤ) by push_cast; ring,
      show (3 * (P.N : ℤ)) = ((3 * P.N : ℕ) : ℤ) by push_cast; ring, Int.gcd_natCast_natCast]
  simp only [gboxCheck, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some,
    Primitives.out_eqC]
  rw [h1]
  by_cases hc : g₀.Coprime g₁
  · have hc' : (((g₀ : ℤ).gcd (g₁ : ℤ) : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast, hc]; rfl
    simp only [hc', decide_true, ite_true, Comp.out_bind, DetCost.out_run,
      Option.bind_some, Primitives.out_eqC]
    rw [h2]
    simp only [Comp.out, Comp.pure, Option.map_some, h3, Nat.cast_eq_one]
    by_cases hd : (g₀ * g₁).Coprime (3 * P.N)
    · simp [hd]; exact hc
    · simp [hd]
  · have hc' : ¬ (((g₀ : ℤ).gcd (g₁ : ℤ) : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast, Nat.cast_eq_one]; exact hc
    simp only [hc', decide_false, Bool.false_eq_true, ite_false]
    simp [Comp.out, Comp.pure, hc]

theorem meas_gboxCheck (g₀ g₁ : ℕ) : (gboxCheck prim P g₀ g₁).Meas := by
  unfold gboxCheck
  refine Comp.meas_bind (DetCost.meas_run (prim.xgcd g₀ g₁).cost) fun _ =>
    Comp.meas_bind (prim.meas_eqC _ _) fun (t : Bool) => ?_
  cases t
  · exact Comp.meas_pure _
  · simp only [↓reduceIte]
    exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
      Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (prim.meas_eqC _ _) fun _ =>
        Comp.meas_pure _

theorem gboxPair_out (u₀ u₁ : ℕ) (ω : ℕ → Bool) :
    (gboxPair prim P u₀ u₁).out ω =
      some (if (P.G + u₀).Coprime (P.G + u₁) ∧ ((P.G + u₀) * (P.G + u₁)).Coprime (3 * P.N) then
        some (some (P.G + u₀, P.G + u₁)) else some none) := by
  simp only [gboxPair, Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast, Int.toNat_natCast]
  exact gboxCheck_out prim P _ _ _

theorem meas_gboxPair (u₀ u₁ : ℕ) : (gboxPair prim P u₀ u₁).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    meas_gboxCheck prim P _ _

theorem halts_gboxPair (u₀ u₁ : ℕ) : (gboxPair prim P u₀ u₁).Halts := by
  intro ω
  have := gboxPair_out prim P u₀ u₁ ω
  simp only [Comp.out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

theorem meas_gboxProp : (gboxProp prim P).Meas := by
  unfold gboxProp
  refine Comp.meas_bind (prim.meas_drawU _ _) fun o₀ => ?_
  rcases o₀ with _ | u₀
  · exact Comp.meas_pure _
  · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₁ => ?_
    rcases o₁ with _ | u₁
    · exact Comp.meas_pure _
    · exact meas_gboxPair prim P _ _

theorem meas_gboxDraw : (gboxDraw prim P).Meas := Comp.meas_capLoop prim (meas_gboxProp prim P) _

theorem halts_gboxCheck (g₀ g₁ : ℕ) : (gboxCheck prim P g₀ g₁).Halts := by
  intro ω
  have := gboxCheck_out prim P g₀ g₁ ω
  simp only [Comp.out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

theorem halts_gboxProp : (gboxProp prim P).Halts := by
  unfold gboxProp
  refine Comp.halts_bind (prim.halts_drawU _ _) fun o₀ => ?_
  rcases o₀ with _ | u₀
  · exact fun _ => rfl
  · refine Comp.halts_bind (prim.halts_drawU _ _) fun o₁ => ?_
    rcases o₁ with _ | u₁
    · exact fun _ => rfl
    · exact halts_gboxPair prim P _ _

/-- The capped `G_box` draw halts on every coin sequence. -/
theorem halts_gboxDraw : (gboxDraw prim P).Halts :=
  Comp.halts_capLoop prim (halts_gboxProp prim P) _

/-! ### The proposal's law -/

open Classical in
/-- Membership of a shifted pair, as the test decides it. -/
def gboxOK (g₀ g₁ : ℕ) : Prop := g₀.Coprime g₁ ∧ (g₀ * g₁).Coprime (3 * P.N)

section Law

variable (h1 : 1 ≤ P.Tel)

/-- The elementary draw's timeout probability `f`. -/
noncomputable def fG : ℝ≥0∞ := failProb (prim.uniform (P.G + 1) P.Tel (by omega) h1).1

/-- One coordinate's probability `(1 − f)/(G + 1)`. -/
noncomputable def qG : ℝ≥0∞ := (1 - fG prim P h1) / (P.G + 1 : ℕ)

open Classical in
theorem outProb_gboxProp (Q : Option (Option (ℕ × ℕ)) → Prop) :
    (gboxProp prim P).outProb Q =
      (if Q none then 1 else 0) * fG prim P h1 +
        ∑ u₀ ∈ Finset.range (P.G + 1), ((if Q none then 1 else 0) * fG prim P h1 +
          ∑ u₁ ∈ Finset.range (P.G + 1),
            (if Q (if gboxOK P (P.G + u₀) (P.G + u₁) then some (some (P.G + u₀, P.G + u₁))
              else some none) then 1 else 0) * qG prim P h1) * qG prim P h1 := by
  have hK : 1 ≤ P.G + 1 := by omega
  unfold gboxProp
  rw [prim.outProb_drawU_bind _ _ hK h1 (fun o => by
      rcases o with _ | u₀
      · exact Comp.meas_pure _
      · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₁ => ?_
        rcases o₁ with _ | u₁
        · exact Comp.meas_pure _
        · exact meas_gboxPair prim P _ _)]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [prim.outProb_drawU_bind _ _ hK h1 (fun o => by
      rcases o with _ | u₁
      · exact Comp.meas_pure _
      · exact meas_gboxPair prim P _ _)]
  simp only [Comp.outProb_pure]
  congr 2
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Comp.outProb_of_out (gboxPair_out prim P _ _)]
  unfold qG fG gboxOK
  congr

theorem mem_Gbox_iff (g : ℕ × ℕ) :
    g ∈ P.Gbox ↔ P.G ≤ g.1 ∧ g.1 ≤ 2 * P.G ∧ P.G ≤ g.2 ∧ g.2 ≤ 2 * P.G ∧ gboxOK P g.1 g.2 := by
  simp only [Params.Gbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, gboxOK]
  tauto

open Classical in
/-- A proposal accepts `g` with probability `q²` if `g ∈ G_box`, and never otherwise. -/
theorem gboxProp_accept (g : ℕ × ℕ) :
    (gboxProp prim P).outProb (· = some (some g)) =
      if g ∈ P.Gbox then qG prim P h1 * qG prim P h1 else 0 := by
  rw [outProb_gboxProp prim P h1]
  have hterm : ∀ u₀ u₁ : ℕ, ∀ (inst : Decidable ((if gboxOK P (P.G + u₀) (P.G + u₁) then
      some (some (P.G + u₀, P.G + u₁)) else some none) = some (some g))),
      @ite ℝ≥0∞ _ inst 1 0 =
      if u₀ = g.1 - P.G ∧ (u₁ = g.2 - P.G ∧ (P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ gboxOK P g.1 g.2))
        then 1 else 0 := by
    intro u₀ u₁ inst
    by_cases hc : u₀ = g.1 - P.G ∧ u₁ = g.2 - P.G ∧ P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ gboxOK P g.1 g.2
    · rw [ite_eq_left hc]
      obtain ⟨e0, e1, hG1, hG2, hg⟩ := hc
      have E1 : P.G + u₀ = g.1 := by omega
      have E2 : P.G + u₁ = g.2 := by omega
      have hok : gboxOK P (P.G + u₀) (P.G + u₁) := by rw [E1, E2]; exact hg
      refine ite_eq_left ?_
      rw [ite_eq_left hok, E1, E2]
    · rw [ite_eq_right hc]
      refine ite_eq_right fun h => hc ?_
      by_cases hok : gboxOK P (P.G + u₀) (P.G + u₁)
      · rw [ite_eq_left hok] at h
        have hp := Option.some.inj (Option.some.inj h)
        rw [← hp]
        refine ⟨by simp, by simp, by simp, by simp, ?_⟩
        exact hok
      · rw [ite_eq_right hok] at h
        cases h
  simp only [hterm]
  simp only [show ¬ ((none : Option (Option (ℕ × ℕ))) = some (some g)) from by simp,
    ite_false, zero_mul, zero_add]
  simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const_zero, Finset.sum_ite_irrel]
  by_cases hg : g ∈ P.Gbox
  · obtain ⟨hG1, hb1, hG2, hb2, hok⟩ := (mem_Gbox_iff P g).1 hg
    rw [ite_eq_left hg]
    simp [hG1, hG2, hok, show g.1 - P.G < P.G + 1 by omega, show g.2 - P.G < P.G + 1 by omega]
  · rw [ite_eq_right hg]
    split_ifs with a b c d e <;> try rfl
    exact absurd ((mem_Gbox_iff P g).2 ⟨c, by omega, d, by omega, e⟩) hg

theorem qG_mul : ((P.G + 1 : ℕ) : ℝ≥0∞) * qG prim P h1 = 1 - fG prim P h1 := by
  unfold qG
  rw [ENNReal.mul_div_cancel (by exact_mod_cast (show P.G + 1 ≠ 0 by omega))
    (ENNReal.natCast_ne_top _)]

open Classical in
/-- A proposal times out (an elementary draw times out) with probability `≤ 2f`. -/
theorem gboxProp_timeout :
    (gboxProp prim P).outProb (· = none) ≤ 2 * fG prim P h1 := by
  rw [outProb_gboxProp prim P h1]
  have h0 : ∀ u₀ u₁ : ℕ, ∀ (inst : Decidable ((if gboxOK P (P.G + u₀) (P.G + u₁) then
      some (some (P.G + u₀, P.G + u₁)) else some none) = (none : Option (Option (ℕ × ℕ))))),
      @ite ℝ≥0∞ _ inst 1 0 = 0 := by
    intro u₀ u₁ inst
    refine ite_eq_right ?_
    split_ifs <;> simp
  simp only [h0, ite_true, one_mul, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hf1 : fG prim P h1 ≤ 1 := prob_le_one
  calc fG prim P h1 + ((P.G + 1 : ℕ) : ℝ≥0∞) * (fG prim P h1 * qG prim P h1)
      = fG prim P h1 + fG prim P h1 * (1 - fG prim P h1) := by
        rw [← qG_mul prim P h1]; push_cast; ring
    _ ≤ fG prim P h1 + fG prim P h1 * 1 := by gcongr; exact tsub_le_self
    _ = 2 * fG prim P h1 := by ring

open Classical in
/-- The number of rejected proposals among the `(G + 1)²` pairs. -/
theorem card_bad :
    ((Finset.range (P.G + 1) ×ˢ Finset.range (P.G + 1)).filter
      fun u => ¬ gboxOK P (P.G + u.1) (P.G + u.2)).card + P.Gbox.card = (P.G + 1) ^ 2 := by
  have hbij : P.Gbox.card = ((Finset.range (P.G + 1) ×ˢ Finset.range (P.G + 1)).filter
      fun u => gboxOK P (P.G + u.1) (P.G + u.2)).card := by
    symm
    refine Finset.card_bij (fun u _ => (P.G + u.1, P.G + u.2)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu
      exact (mem_Gbox_iff P _).2 ⟨by simp, by simp; omega, by simp, by simp; omega, hu.2⟩
    · intro u _ v _ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    · intro g hg
      obtain ⟨hG1, hb1, hG2, hb2, hok⟩ := (mem_Gbox_iff P g).1 hg
      refine ⟨(g.1 - P.G, g.2 - P.G), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show P.G + (g.1 - P.G) = g.1 by omega, show P.G + (g.2 - P.G) = g.2 by omega]
        exact hok
      · ext <;> simp <;> omega
  rw [hbij, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_product,
    Finset.card_range, sq]

include h1 in
open Classical in
/-- A proposal is rejected with probability `≤ 3/4` when `(G + 1)² < 4|G_box|` (Lemma 4.3:
"acceptance probability `> 1/4`"). -/
theorem gboxProp_reject (hbox : ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card) :
    (gboxProp prim P).outProb (· = some none) ≤ 3 / 4 := by
  rw [outProb_gboxProp prim P h1]
  have h0 : ∀ u₀ u₁ : ℕ, ∀ (inst : Decidable ((if gboxOK P (P.G + u₀) (P.G + u₁) then
      some (some (P.G + u₀, P.G + u₁)) else some none) =
        (some none : Option (Option (ℕ × ℕ))))),
      @ite ℝ≥0∞ _ inst 1 0 = if ¬ gboxOK P (P.G + u₀) (P.G + u₁) then 1 else 0 := by
    intro u₀ u₁ inst
    by_cases hok : gboxOK P (P.G + u₀) (P.G + u₁)
    · rw [ite_eq_right (not_not.2 hok), ite_eq_right]; rw [ite_eq_left hok]; simp
    · rw [ite_eq_left hok, ite_eq_left]; rw [ite_eq_right hok]
  simp only [h0, show ¬ ((none : Option (Option (ℕ × ℕ))) = some none) from by simp, ite_false,
    zero_mul, zero_add]
  set q := qG prim P h1
  set bad := (Finset.range (P.G + 1) ×ˢ Finset.range (P.G + 1)).filter
      fun u => ¬ gboxOK P (P.G + u.1) (P.G + u.2)
  have hsum : ∑ u₀ ∈ Finset.range (P.G + 1), (∑ u₁ ∈ Finset.range (P.G + 1),
      (if ¬ gboxOK P (P.G + u₀) (P.G + u₁) then (1 : ℝ≥0∞) else 0) * q) * q =
      (bad.card : ℝ≥0∞) * (q * q) := by
    simp only [← Finset.sum_mul]
    rw [← Finset.sum_product' (f := fun u₀ u₁ =>
      (if ¬ gboxOK P (P.G + u₀) (P.G + u₁) then (1 : ℝ≥0∞) else 0)), Finset.sum_boole]
    simp only [mul_assoc]
    rfl
  rw [hsum]
  have hq : q * ((P.G + 1 : ℕ) : ℝ≥0∞) ≤ 1 := by
    rw [mul_comm, qG_mul prim P h1]; exact tsub_le_self
  have hcard := card_bad P
  have hbad : 4 * bad.card ≤ 3 * (P.G + 1) ^ 2 := by
    have : ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card := hbox
    have h' : (4 * bad.card : ℝ) + 4 * P.Gbox.card = 4 * ((P.G + 1) ^ 2 : ℕ) := by
      rw [← hcard]; push_cast; ring
    have : (4 * bad.card : ℝ) ≤ 3 * (P.G + 1) ^ 2 := by push_cast at h'; nlinarith
    exact_mod_cast this
  -- `bad · q² ≤ bad / (G+1)² ≤ 3/4`
  set K : ℝ≥0∞ := ((P.G + 1 : ℕ) : ℝ≥0∞)
  have hK0 : K ≠ 0 := by simp [K]
  have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  have hqle : q ≤ K⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le]; exact hq
  calc (bad.card : ℝ≥0∞) * (q * q) ≤ bad.card * (K⁻¹ * K⁻¹) := by gcongr
    _ ≤ 3 / 4 := by
      rw [← ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt)]
      rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp [hK0]) (ENNReal.mul_ne_top hKt hKt)]
      have h4 : (4 : ℝ≥0∞) * bad.card ≤ 3 * (K * K) := by
        have : ((4 * bad.card : ℕ) : ℝ≥0∞) ≤ ((3 * ((P.G + 1) * (P.G + 1)) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (show 4 * bad.card ≤ 3 * ((P.G + 1) * (P.G + 1)) by rw [← sq]; exact hbad)
        simpa [K] using this
      have he : (3 : ℝ≥0∞) / 4 * (K * K) = 3 * (K * K) / 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [he, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
      exact h4

end Law

/-! ### The capped draw -/

/-- **Given success, the capped `G_box` draw is uniform on `G_box`** (Lemma 4.3, PDF p. 32): every
`g ∈ G_box` has the same probability `c`, every other pair probability `0`. -/
theorem gboxDraw_some (h1 : 1 ≤ P.Tel) :
    ∃ c : ℝ≥0∞, (∀ g ∈ P.Gbox, (gboxDraw prim P).outProb (· = some g) = c) ∧
      ∀ g ∉ P.Gbox, (gboxDraw prim P).outProb (· = some g) = 0 := by
  classical
  refine ⟨qG prim P h1 * qG prim P h1 * ∑ k ∈ Finset.range P.TGbox,
    (gboxProp prim P).outProb (· = some none) ^ k, fun g hg => ?_, fun g hg => ?_⟩
  · rw [gboxDraw, Comp.capLoop_some prim _ (meas_gboxProp prim P), gboxProp_accept prim P h1,
      ite_eq_left hg]
  · rw [gboxDraw, Comp.capLoop_some prim _ (meas_gboxProp prim P), gboxProp_accept prim P h1,
      ite_eq_right hg, zero_mul]

/-- **Timeout of the capped `G_box` draw** (Definition 6.1 Step 1, PDF p. 45): with `T_G =
⌈10³(L̂₁+1)²⌉` proposals, each timing out with probability `≤ 2f` and rejected with probability
`≤ 3/4`, the draw times out with probability `≤ T_G · 2f + (3/4)^{T_G}`. -/
theorem gboxDraw_none_le (h1 : 1 ≤ P.Tel) (hbox : ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card) :
    (gboxDraw prim P).outProb (· = none) ≤
      P.TGbox * (2 * failProb (prim.uniform (P.G + 1) P.Tel (by omega) h1).1) +
        (3 / 4) ^ P.TGbox := by
  refine (Comp.capLoop_none_le prim _ (meas_gboxProp prim P)).trans ?_
  gcongr
  · exact gboxProp_timeout prim P h1
  · exact gboxProp_reject prim P h1 hbox

/-- **The timeout bound with Lemma 4.3's acceptance `> 1/4` discharged** (`lemma_4_3_step_box`,
PDF p. 32: "`|G_box| > |G₀|/4`"): for every sufficiently large `N` with no prime factor `≤ B`
(Definition 4.1's hypothesis, PDF p. 28), the cap `T_el ≥ 1` and the capped `G_box` draw times
out with probability `≤ T_G · 2f + (3/4)^{T_G}`. -/
theorem gboxDraw_none_le_ev : EvParams fun P => (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∃ h1 : 1 ≤ P.Tel, ∀ prim : Primitives, (gboxDraw prim P).outProb (· = none) ≤
      P.TGbox * (2 * failProb (prim.uniform (P.G + 1) P.Tel (by omega) h1).1) +
        (3 / 4) ^ P.TGbox :=
  (lemma_4_3_step_box.and Params.evLargeN).mono fun P hP ⟨hbox, hL⟩ hprime =>
    ⟨one_le_Tel hP (by linarith [hL.logN]), fun prim =>
      gboxDraw_none_le prim P _ (hbox hprime)⟩

end Params

end IntegerFactorization
