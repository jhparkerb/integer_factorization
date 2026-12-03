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
  primitives `xgcd` and `mul` (the tests `= 1` are not charged: the paper charges none).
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
  if h : 1 ≤ K ∧ 1 ≤ T then (prim.uniformCapped K T h.1 h.2).1 else Comp.pure none

theorem meas_drawU (K T : ℕ) : (prim.drawU K T).Meas := by
  unfold drawU
  split_ifs with h
  · exact (prim.uniformCapped K T h.1 h.2).2.1.1
  · exact Comp.meas_pure _

theorem drawU_eq (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    prim.drawU K T = (prim.uniformCapped K T hK hT).1 := by
  unfold drawU; rw [dite_eq_left_of_eq_true (eq_true ⟨hK, hT⟩)]

theorem returns_drawU (K T : ℕ) : (prim.drawU K T).Returns := by
  unfold drawU
  split_ifs with h
  · intro ω
    obtain ⟨v, hv, -⟩ := (prim.uniformCapped K T h.1 h.2).2.1.2.2 ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · intro ω; rfl

/-- **A capped uniform draw on `{0, …, K − 1}` returns only values `< K`**, on every coin
sequence (§2.1, PDF p. 8: "repeat until `u < K`"; the support clause of
`Primitives.uniformCapped`). -/
theorem drawU_lt (K T : ℕ) : ∀ ω u, (prim.drawU K T).out ω = some (some u) → u < K := by
  intro ω u ho
  unfold drawU at ho
  split_ifs at ho with h
  · exact (prim.uniformCapped K T h.1 h.2).2.2.2.2.1 ω u ho
  · cases ho

/-- Binding the capped uniform draw: average the continuation over `none` (probability `f`) and
`some k`, `k < K` (probability `(1 − f)/K` each). -/
theorem outProb_drawU_bind {β : Type} (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) (Q : β → Prop) :
    (prim.drawU K T >>=ᶜ g).outProb Q =
      (g none).outProb Q * failProb (prim.uniformCapped K T hK hT).1 +
        ∑ k ∈ Finset.range K, (g (some k)).outProb Q *
          ((1 - failProb (prim.uniformCapped K T hK hT).1) / K) := by
  rw [drawU_eq prim K T hK hT, Comp.outProb_bind_out (prim.uniformCapped K T hK hT).2.1.1 hg,
    prim.lintegral_uniform K T hK hT]

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

/-- The result of the membership test of a proposal `(g₀, g₁)` from the two gcds. -/
def gboxRes (g₀ g₁ r₁ r₂ : ℕ) : Option (Option (ℕ × ℕ)) :=
  if r₁ = 1 ∧ r₂ = 1 then some (some (g₀, g₁)) else some none

/-- The membership test `gcd(g₀, g₁) = gcd(g₀ g₁, 3N) = 1` (Lemma 4.3, PDF p. 32): the two gcds
by the §2.1 `xgcd` and the product `g₀ g₁` (and `3N`) by the §2.1 `mul` (§2.1, PDF p. 7:
"Addition, multiplication, division with remainder, and extended Euclidean gcd on `n`-bit
integers run deterministically in `O(n²)` bit operations and `O(n)` space"). The tests `= 1` are
not charged: the paper charges no equality test (PDF pp. 7, 32). -/
noncomputable def gboxCheck (g₀ g₁ : ℕ) : Comp (Option (Option (ℕ × ℕ))) :=
  (prim.xgcd g₀ g₁).run >>=ᶜ fun r₁ =>
  (prim.mul g₀ g₁).run >>=ᶜ fun m =>
  (prim.mul 3 P.N).run >>=ᶜ fun n3 =>
  (prim.xgcd m n3).run >>=ᶜ fun r₂ =>
  Comp.pure (gboxRes g₀ g₁ r₁.1 r₂.1)

/-- `g_i = G + u_i` (two §2.1 additions), then the membership test. -/
noncomputable def gboxPair (u₀ u₁ : ℕ) : Comp (Option (Option (ℕ × ℕ))) :=
  (prim.add P.G u₀).run >>=ᶜ fun g₀ => (prim.add P.G u₁).run >>=ᶜ fun g₁ =>
    gboxCheck prim P g₀.toNat g₁.toNat

/-- One `G_box` proposal (Lemma 4.3's rejection step), from the draw bound `K = G + 1`, which
`gboxDraw` computes once. -/
noncomputable def gboxProp (K : ℕ) : Comp (Option (Option (ℕ × ℕ))) :=
  prim.drawU K P.Tel >>=ᶜ fun o₀ => match o₀ with
  | none => Comp.pure none
  | some u₀ => prim.drawU K P.Tel >>=ᶜ fun o₁ => match o₁ with
    | none => Comp.pure none
    | some u₁ => gboxPair prim P u₀ u₁

/-- **The capped `G_box` draw** (Definition 6.1 Step 1, PDF p. 45): the bound `G + 1` by one
§2.1 addition, then at most `T_G` proposals. -/
noncomputable def gboxDraw : Comp (Option (ℕ × ℕ)) :=
  (prim.add P.G 1).run >>=ᶜ fun K => Comp.capLoop P.TGbox (gboxProp prim P K.toNat)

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
  simp only [gboxCheck, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some]
  rw [h1, h2, h3, Int.gcd_natCast_natCast]
  rfl

theorem meas_gboxCheck (g₀ g₁ : ℕ) : (gboxCheck prim P g₀ g₁).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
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

theorem returns_gboxPair (u₀ u₁ : ℕ) : (gboxPair prim P u₀ u₁).Returns := by
  intro ω
  have := gboxPair_out prim P u₀ u₁ ω
  simp only [Comp.out, Option.map_eq_some_iff] at this
  obtain ⟨p, hp, -⟩ := this
  rw [hp]; rfl

theorem meas_gboxProp (K : ℕ) : (gboxProp prim P K).Meas := by
  unfold gboxProp
  refine Comp.meas_bind (prim.meas_drawU _ _) fun o₀ => ?_
  rcases o₀ with _ | u₀
  · exact Comp.meas_pure _
  · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₁ => ?_
    rcases o₁ with _ | u₁
    · exact Comp.meas_pure _
    · exact meas_gboxPair prim P _ _

theorem meas_gboxDraw : (gboxDraw prim P).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_capLoop (meas_gboxProp prim P _) _

theorem returns_gboxProp (K : ℕ) : (gboxProp prim P K).Returns := by
  unfold gboxProp
  refine Comp.returns_bind (prim.returns_drawU _ _) fun o₀ => ?_
  rcases o₀ with _ | u₀
  · exact fun _ => rfl
  · refine Comp.returns_bind (prim.returns_drawU _ _) fun o₁ => ?_
    rcases o₁ with _ | u₁
    · exact fun _ => rfl
    · exact returns_gboxPair prim P _ _

/-- The capped `G_box` draw returns a value on every coin sequence. -/
theorem returns_gboxDraw : (gboxDraw prim P).Returns :=
  Comp.returns_bind (DetCost.returns_run _) fun _ =>
    Comp.returns_capLoop (returns_gboxProp prim P _) _

/-- The bound `G + 1` is deterministic: the draw's law is the capped loop's on `G + 1`. -/
theorem outProb_gboxDraw (Q : Option (ℕ × ℕ) → Prop) :
    (gboxDraw prim P).outProb Q =
      (Comp.capLoop P.TGbox (gboxProp prim P (P.G + 1))).outProb Q := by
  have h : (((P.G : ℤ) + 1).toNat) = P.G + 1 := by omega
  unfold gboxDraw
  rw [Comp.outProb_det_bind (DetCost.meas_run _) (v := (P.G : ℤ) + 1) (fun ω => rfl)
    (fun _ => Comp.meas_capLoop (meas_gboxProp prim P _) _), h]

/-! ### The proposal's law -/

open Classical in
/-- Membership of a shifted pair, as the test decides it. -/
def gboxOK (g₀ g₁ : ℕ) : Prop := g₀.Coprime g₁ ∧ (g₀ * g₁).Coprime (3 * P.N)

section Law

variable (h1 : 1 ≤ P.Tel)

/-- The elementary draw's timeout probability `f`. -/
noncomputable def fG : ℝ≥0∞ := failProb (prim.uniformCapped (P.G + 1) P.Tel (by omega) h1).1

/-- One coordinate's probability `(1 − f)/(G + 1)`. -/
noncomputable def qG : ℝ≥0∞ := (1 - fG prim P h1) / (P.G + 1 : ℕ)

open Classical in
theorem outProb_gboxProp (Q : Option (Option (ℕ × ℕ)) → Prop) :
    (gboxProp prim P (P.G + 1)).outProb Q =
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
    (gboxProp prim P (P.G + 1)).outProb (· = some (some g)) =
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
    (gboxProp prim P (P.G + 1)).outProb (· = none) ≤ 2 * fG prim P h1 := by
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
    (gboxProp prim P (P.G + 1)).outProb (· = some none) ≤ 3 / 4 := by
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
    (gboxProp prim P (P.G + 1)).outProb (· = some none) ^ k, fun g hg => ?_, fun g hg => ?_⟩
  · rw [outProb_gboxDraw, Comp.capLoop_some _ (meas_gboxProp prim P _),
      gboxProp_accept prim P h1, ite_eq_left hg]
  · rw [outProb_gboxDraw, Comp.capLoop_some _ (meas_gboxProp prim P _),
      gboxProp_accept prim P h1, ite_eq_right hg, zero_mul]

/-- **Timeout of the capped `G_box` draw** (Definition 6.1 Step 1, PDF p. 45): with `T_G =
⌈10³(L̂₁+1)²⌉` proposals, each timing out with probability `≤ 2f` and rejected with probability
`≤ 3/4`, the draw times out with probability `≤ T_G · 2f + (3/4)^{T_G}`. -/
theorem gboxDraw_none_le (h1 : 1 ≤ P.Tel) (hbox : ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card) :
    (gboxDraw prim P).outProb (· = none) ≤
      P.TGbox * (2 * failProb (prim.uniformCapped (P.G + 1) P.Tel (by omega) h1).1) +
        (3 / 4) ^ P.TGbox := by
  rw [outProb_gboxDraw]
  refine (Comp.capLoop_none_le _ (meas_gboxProp prim P _)).trans ?_
  gcongr
  · exact gboxProp_timeout prim P h1
  · exact gboxProp_reject prim P h1 hbox

/-- **The timeout bound with Lemma 4.3's acceptance `> 1/4` discharged** (`card_Gbox_gt_quarter`,
PDF p. 32: "`|G_box| > |G₀|/4`"): for every sufficiently large `N` with no prime factor `≤ B`
(Definition 4.1's hypothesis, PDF p. 28), the cap `T_el ≥ 1` and the capped `G_box` draw times
out with probability `≤ T_G · 2f + (3/4)^{T_G}`. -/
theorem gboxDraw_none_le_ev : EvParams fun P => (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∃ h1 : 1 ≤ P.Tel, ∀ prim : Primitives, (gboxDraw prim P).outProb (· = none) ≤
      P.TGbox * (2 * failProb (prim.uniformCapped (P.G + 1) P.Tel (by omega) h1).1) +
        (3 / 4) ^ P.TGbox :=
  (card_Gbox_gt_quarter.and Params.evLargeN).mono fun P hP ⟨hbox, hL⟩ hprime =>
    ⟨one_le_Tel hP (by linarith [hL.logN]), fun prim =>
      gboxDraw_none_le prim P _ (hbox hprime)⟩

end Params

/-! ### The derived class of the `G_box` draw (Definition 6.1 Step 1, PDF pp. 45, 48)

Definition 6.1 Step 1 (PDF p. 45): "Draw `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3; capped at
`⌈10³(L̂₁+1)²⌉` proposals)"; the proof of Theorem 1.1 (PDF p. 48): "Step 1 uses `(ln N)^{O(1)}` bit
operations". For the `G_box` draw: each proposal is two capped uniform draws on `{0, …, G}`
(§2.1: expected `O(log₂(K+1))`), two additions and the test (§2.1 `O(n²)`), operands `≤ N²`
(`2G + 1 ≤ √N`, `Params.two_G_le`), so expected `≤ 10 C (lg N)²` (`expTime_gboxProp_le`); at most
`T_G ≤ 10⁴ (lg N)²` proposals (`TGbox_le`, `Comp.expTime_capLoop_le`): `expTime_gboxDraw_le`. -/

namespace Primitives

variable (prim : Primitives)

/-- Expected time across the capped uniform draw: the draw's `C lg K` plus a bound `B` on the
continuation at a timeout and at every value `k < K`. -/
theorem expTime_drawU_bind_le {β : Type} (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {g : Option ℕ → Comp β} (hg : ∀ o, (g o).Meas) {B : ℝ≥0∞}
    (hB : ∀ o, (∀ k, o = some k → k < K) → (g o).expTime ≤ B) :
    (prim.drawU K T >>=ᶜ g).expTime ≤ ((prim.C * lg K : ℕ) : ℝ≥0∞) + B := by
  obtain ⟨⟨hm, he, -⟩, -, -⟩ := (prim.uniformCapped K T hK hT).2
  rw [drawU_eq prim K T hK hT, Comp.expTime_bind hm hg]
  refine add_le_add he ?_
  rw [Comp.lintegral_elim_fst _ (fun o => (g o).expTime), prim.lintegral_uniform K T hK hT]
  set f := failProb (prim.uniformCapped K T hK hT).1
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  calc (g none).expTime * f + ∑ k ∈ Finset.range K, (g (some k)).expTime * ((1 - f) / K)
      ≤ B * f + ∑ _k ∈ Finset.range K, B * ((1 - f) / K) := by
        gcongr with k hk
        · exact hB none (fun _ h => by cases h)
        · exact hB (some k) (fun j h => by cases h; exact Finset.mem_range.1 hk)
    _ = B * (f + (1 - f)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
          ENNReal.mul_div_cancel hK0 (ENNReal.natCast_ne_top K), mul_add]
    _ ≤ B := by
        have hf : f ≤ 1 := prob_le_one
        rw [add_tsub_cancel_of_le hf, mul_one]

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

/-- `T_G = ⌈10³(L̂₁+1)²⌉ ≤ 10⁴ (lg N)²`. -/
theorem TGbox_le (hP : P.Spec) : P.TGbox ≤ 10 ^ 4 * lg P.N ^ 2 := by
  have hL := abs_le.1 hP.L1h_near
  have hN : (4 : ℝ) ≤ P.N := by exact_mod_cast hP.four_le_N
  have hlog0 : 0 ≤ Real.log P.N := Real.log_nonneg (by linarith)
  have hlg := log_le_lg P.N
  have hlg1 : (1 : ℝ) ≤ lg P.N := by exact_mod_cast le_max_left 1 _
  have hle : (P.TGbox : ℝ) ≤ 10 ^ 3 * ((P.L1h : ℝ) + 1) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith
  have h2 : (P.L1h : ℝ) + 1 ≤ 3 * lg P.N := by linarith
  have h3 : ((P.L1h : ℝ) + 1) ^ 2 ≤ (3 * lg P.N) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have : (P.TGbox : ℝ) ≤ 10 ^ 4 * (lg P.N : ℝ) ^ 2 := by nlinarith
  exact_mod_cast this

/-- A deterministic primitive followed by a continuation: time `≤ t + (continuation at the
primitive's value)`. -/
theorem time_run_bind_le {α β : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s)
    {f : α → Comp β} {t₂ : ℕ∞} (hf : ∀ ω, (f v).time ω ≤ t₂) (ω : ℕ → Bool) :
    (k.run >>=ᶜ f).time ω ≤ (t : ℕ∞) + t₂ :=
  Comp.time_bind_le (fun ω => k.time_run ω) (fun _ x hx ω' => by
    rw [DetCost.out_run, Option.some.injEq] at hx; subst hx; exact hf ω') ω

/-- The membership test takes time `≤ 7 C (lg N)²` for `g₀, g₁ ≤ N` (two `xgcd`, two `mul`;
the operands `g₀ g₁ ≤ N²` and `3N ≤ N²` have bit length `≤ 2 lg N`). -/
theorem time_gboxCheck_le {g₀ g₁ : ℕ} (h₀ : g₀ ≤ P.N) (h₁ : g₁ ≤ P.N) (hN : 4 ≤ P.N)
    (ω : ℕ → Bool) : (gboxCheck prim P g₀ g₁).time ω ≤ ((7 * (prim.C * lg P.N ^ 2)) : ℕ) := by
  set L := lg P.N
  have l0 : ilg (g₀ : ℤ) ≤ L := by rw [ilg_natCast]; exact lg_mono h₀
  have l1 : ilg (g₁ : ℤ) ≤ L := by rw [ilg_natCast]; exact lg_mono h₁
  have l3 : ilg (3 : ℤ) ≤ L := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ilg_natCast]; exact lg_mono (by omega)
  have lN : ilg (P.N : ℤ) ≤ L := by rw [ilg_natCast]
  have l2 : ilg ((g₀ : ℤ) * g₁) ≤ 2 * L := by
    rw [show ((g₀ : ℤ) * g₁) = ((g₀ * g₁ : ℕ) : ℤ) by push_cast; ring, ilg_natCast]
    exact (lg_mono (show g₀ * g₁ ≤ P.N ^ 2 by rw [sq]; exact Nat.mul_le_mul h₀ h₁)).trans
      (lg_sq_le _)
  have l3N : ilg ((3 : ℤ) * P.N) ≤ 2 * L := by
    rw [show ((3 : ℤ) * P.N) = ((3 * P.N : ℕ) : ℤ) by push_cast; ring, ilg_natCast]
    exact (lg_mono (show 3 * P.N ≤ P.N ^ 2 by
      rw [sq]; exact Nat.mul_le_mul_right _ (by omega))).trans (lg_sq_le _)
  have m1 : prim.C * max (ilg (g₀ : ℤ)) (ilg (g₁ : ℤ)) ^ 2 ≤ prim.C * L ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l0 l1) 2)
  have m2 : prim.C * max (ilg (3 : ℤ)) (ilg (P.N : ℤ)) ^ 2 ≤ prim.C * L ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l3 lN) 2)
  have m3 : prim.C * max (ilg ((g₀ : ℤ) * g₁)) (ilg ((3 : ℤ) * P.N)) ^ 2 ≤
      4 * (prim.C * L ^ 2) := by
    have := Nat.mul_le_mul_left prim.C (Nat.pow_le_pow_left (max_le l2 l3N) 2)
    calc _ ≤ prim.C * (2 * L) ^ 2 := this
      _ = 4 * (prim.C * L ^ 2) := by ring
  unfold gboxCheck
  refine (time_run_bind_le (prim.xgcd _ _).cost (fun ω₁ =>
    time_run_bind_le (prim.mul _ _) (fun ω₂ =>
    time_run_bind_le (prim.mul _ _) (fun ω₃ =>
    time_run_bind_le (prim.xgcd _ _).cost (t₂ := 0)
      (fun _ => by simp [Comp.time, Comp.pure]) ω₃) ω₂) ω₁) ω).trans ?_
  have m3' : prim.C * max (ilg ((g₀ * g₁ : ℕ) : ℤ)) (ilg ((3 * P.N : ℕ) : ℤ)) ^ 2 ≤
      4 * (prim.C * L ^ 2) := by push_cast; exact m3
  norm_cast
  omega

/-- `g_i = G + u_i` and the test: time `≤ 9 C (lg N)²` for `u₀, u₁ ≤ G`, `2G ≤ N`. -/
theorem time_gboxPair_le {u₀ u₁ : ℕ} (h₀ : u₀ ≤ P.G) (h₁ : u₁ ≤ P.G) (hG : 2 * P.G ≤ P.N)
    (hN : 4 ≤ P.N) (ω : ℕ → Bool) :
    (gboxPair prim P u₀ u₁).time ω ≤ ((9 * (prim.C * lg P.N ^ 2)) : ℕ) := by
  have lG : ilg (P.G : ℤ) ≤ lg P.N := by rw [ilg_natCast]; exact lg_mono (by omega)
  have l0 : ilg (u₀ : ℤ) ≤ lg P.N := by rw [ilg_natCast]; exact lg_mono (by omega)
  have l1 : ilg (u₁ : ℤ) ≤ lg P.N := by rw [ilg_natCast]; exact lg_mono (by omega)
  have a0 : prim.C * max (ilg (P.G : ℤ)) (ilg (u₀ : ℤ)) ^ 2 ≤ prim.C * lg P.N ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le lG l0) 2)
  have a1 : prim.C * max (ilg (P.G : ℤ)) (ilg (u₁ : ℤ)) ^ 2 ≤ prim.C * lg P.N ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le lG l1) 2)
  have hc := time_gboxCheck_le prim P (g₀ := ((P.G : ℤ) + u₀).toNat)
    (g₁ := ((P.G : ℤ) + u₁).toNat) (by omega) (by omega) hN
  unfold gboxPair
  refine (time_run_bind_le (prim.add _ _) (fun ω₁ =>
    time_run_bind_le (prim.add _ _) (fun ω₂ => hc ω₂) ω₁) ω).trans ?_
  norm_cast
  omega

/-- **One `G_box` proposal has expected time `≤ 10 C (lg N)²`**: two capped uniform draws on
`{0, …, G}` (§2.1, expected `C lg(G+1)` each) and the shift and test. -/
theorem expTime_gboxProp_le (hT : 1 ≤ P.Tel) (hG : 2 * P.G ≤ P.N) (hN : 4 ≤ P.N) :
    (gboxProp prim P (P.G + 1)).expTime ≤ ((10 * (prim.C * lg P.N ^ 2) : ℕ) : ℝ≥0∞) := by
  set L := lg P.N
  have hL : 2 ≤ L := le_trans (by decide : 2 ≤ lg 4) (lg_mono hN)
  have hK : prim.C * lg (P.G + 1) ≤ prim.C * L ^ 2 :=
    Nat.mul_le_mul_left _ ((lg_mono (by omega)).trans (Nat.le_self_pow (by norm_num) _))
  unfold gboxProp
  refine (prim.expTime_drawU_bind_le (P.G + 1) P.Tel (by omega) hT (B :=
      ((prim.C * lg (P.G + 1) + 9 * (prim.C * L ^ 2) : ℕ) : ℝ≥0∞)) (fun o => ?_)
      (fun o ho => ?_)).trans ?_
  · rcases o with _ | u₀
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₁ => ?_
      rcases o₁ with _ | u₁
      · exact Comp.meas_pure _
      · exact meas_gboxPair prim P _ _
  · rcases o with _ | u₀
    · rw [Comp.expTime_pure]; exact zero_le
    · have hu₀ := ho u₀ rfl
      simp only
      refine (prim.expTime_drawU_bind_le (P.G + 1) P.Tel (by omega) hT
        (B := ((9 * (prim.C * L ^ 2) : ℕ) : ℝ≥0∞)) (fun o => ?_) (fun o ho' => ?_)).trans ?_
      · rcases o with _ | u₁
        · exact Comp.meas_pure _
        · exact meas_gboxPair prim P _ _
      · rcases o with _ | u₁
        · rw [Comp.expTime_pure]; exact zero_le
        · have hu₁ := ho' u₁ rfl
          exact Comp.expTime_le_of_time_le fun ω =>
            time_gboxPair_le prim P (by omega) (by omega) hG hN ω
      · push_cast; exact le_rfl
  · rw [← Nat.cast_add]
    have h2 : 2 * (prim.C * lg (P.G + 1)) ≤ prim.C * L ^ 2 := by
      have : 2 * lg (P.G + 1) ≤ L ^ 2 := by
        have := lg_mono (show P.G + 1 ≤ P.N by omega); nlinarith
      calc 2 * (prim.C * lg (P.G + 1)) = prim.C * (2 * lg (P.G + 1)) := by ring
        _ ≤ prim.C * L ^ 2 := Nat.mul_le_mul_left _ this
    exact_mod_cast (by omega : prim.C * lg (P.G + 1) + (prim.C * lg (P.G + 1) +
      9 * (prim.C * L ^ 2)) ≤ 10 * (prim.C * L ^ 2))

/-- **The capped `G_box` draw has expected time `(ln N)^{O(1)}`** (Definition 6.1 Step 1,
PDF p. 45: "Draw `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3; capped at `⌈10³(L̂₁+1)²⌉` proposals)";
PDF p. 48: "Step 1 uses `(ln N)^{O(1)}` bit operations"): at most `T_G` proposals of expected
time `≤ 10 C (lg N)²` each, `T_G ≤ 10⁴ (lg N)²`, and the bound `G + 1` by one §2.1 addition
(`≤ C (lg N)²`), so `≤ 110000 C (lg N)⁴` for every large `N`. -/
theorem expTime_gboxDraw_le (hP : P.Spec) (hL : LargeN P.N) :
    (gboxDraw prim P).expTime ≤ ((110000 * prim.C * lg P.N ^ 4 : ℕ) : ℝ≥0∞) := by
  have hT := one_le_Tel hP (by linarith [hL.logN])
  have hN := hP.four_le_N
  have hG : 2 * P.G ≤ P.N := by
    have h := Params.two_G_le hP hL
    have hpos : (0 : ℝ) < 2 * P.G + 1 := by positivity
    have hN0 : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by omega)
    have h1 : Real.log (2 * P.G + 1) ≤ Real.log P.N := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ P.N by exact_mod_cast (show 1 ≤ P.N by omega))]
    have h2 : (2 * (P.G : ℝ) + 1) ≤ P.N := (Real.log_le_log_iff hpos hN0).1 h1
    have : 2 * (P.G : ℝ) ≤ P.N := by linarith
    exact_mod_cast this
  have hTG := TGbox_le P hP
  have hlg1 : 1 ≤ lg P.N := le_max_left _ _
  have hlG : ilg (P.G : ℤ) ≤ lg P.N := by rw [ilg_natCast]; exact lg_mono (by omega)
  have hl1 : ilg (1 : ℤ) ≤ lg P.N := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ilg_natCast]; exact lg_mono (by omega)
  have ha : prim.C * max (ilg (P.G : ℤ)) (ilg (1 : ℤ)) ^ 2 ≤ prim.C * lg P.N ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hlG hl1) 2)
  have hnat : P.TGbox * (10 * (prim.C * lg P.N ^ 2)) + prim.C * lg P.N ^ 2 ≤
      110000 * prim.C * lg P.N ^ 4 := by
    have h1 : P.TGbox * (10 * (prim.C * lg P.N ^ 2)) ≤
        (10 ^ 4 * lg P.N ^ 2) * (10 * (prim.C * lg P.N ^ 2)) := Nat.mul_le_mul_right _ hTG
    have h2 : prim.C * lg P.N ^ 2 ≤ prim.C * lg P.N ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlg1 (by norm_num))
    have e : (10 ^ 4 * lg P.N ^ 2) * (10 * (prim.C * lg P.N ^ 2)) =
        100000 * (prim.C * lg P.N ^ 4) := by ring
    have e2 : 110000 * prim.C * lg P.N ^ 4 = 110000 * (prim.C * lg P.N ^ 4) := by ring
    omega
  unfold gboxDraw
  have hA : (prim.add P.G 1).run.expTime ≤ ((prim.C * lg P.N ^ 2 : ℕ) : ℝ≥0∞) :=
    (Comp.expTime_le_of_time_le fun ω => (DetCost.time_run _ ω)).trans (by exact_mod_cast ha)
  have hB : ∀ x : ℤ, x = (P.G : ℤ) + 1 →
      (Comp.capLoop P.TGbox (gboxProp prim P x.toNat)).expTime ≤
        ((P.TGbox * (10 * (prim.C * lg P.N ^ 2)) : ℕ) : ℝ≥0∞) := by
    intro x hx
    subst hx
    have h : (((P.G : ℤ) + 1).toNat) = P.G + 1 := by omega
    rw [h]
    refine (Comp.expTime_capLoop_le _ (meas_gboxProp prim P _)
      (expTime_gboxProp_le prim P hT hG hN)).trans ?_
    push_cast; exact le_rfl
  rw [Comp.expTime_bind (DetCost.meas_run _)
    (fun _ => Comp.meas_capLoop (meas_gboxProp prim P _) _)]
  have hI : ∫⁻ ω, ((prim.add P.G 1).run ω).elim 0
          (fun p => (Comp.capLoop P.TGbox (gboxProp prim P p.1.toNat)).expTime) ∂coinMeasure ≤
      ((P.TGbox * (10 * (prim.C * lg P.N ^ 2)) : ℕ) : ℝ≥0∞) :=
    calc _ ≤ ∫⁻ _ω, ((P.TGbox * (10 * (prim.C * lg P.N ^ 2)) : ℕ) : ℝ≥0∞) ∂coinMeasure :=
          lintegral_mono fun ω => by
            rcases h : (prim.add P.G 1).run ω with _ | ⟨x, q⟩
            · exact zero_le
            · have hx : (prim.add P.G 1).run.out ω = some x := by simp [Comp.out, h]
              rw [DetCost.out_run, Option.some.injEq] at hx
              exact hB x hx.symm
      _ = _ := by simp
  calc _ ≤ ((prim.C * lg P.N ^ 2 : ℕ) : ℝ≥0∞) +
        ((P.TGbox * (10 * (prim.C * lg P.N ^ 2)) : ℕ) : ℝ≥0∞) := add_le_add hA hI
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : prim.C * lg P.N ^ 2 +
        P.TGbox * (10 * (prim.C * lg P.N ^ 2)) ≤ 110000 * prim.C * lg P.N ^ 4)

end Params

end IntegerFactorization
