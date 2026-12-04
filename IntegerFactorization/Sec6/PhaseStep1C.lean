module

public import IntegerFactorization.Sec6.PhaseStep3C
public import IntegerFactorization.Sec6.Lemma46C

@[expose] public section

/-!
# Step 3 of the proof of Theorem 1.1: Step 1 of the Comp phase finishes well with probability
`≥ 3/4` (PDF p. 47)

Proof of Theorem 1.1, Step 3 (PDF p. 47): "By Lemmas 4.2(2), 4.3, and 4.6(2), Step 1 finishes
without timeout and produces `(g₀, g₁, f₁, f₂)` satisfying `gcd(c_{ι,d} f̃′_ι(c_{ι,d} m_N), N) = 1`
and `|Q_good| ≥ ¾|P₀(g₀, g₁)|` with probability `≥ 9/10 · 9/10 − o(1) ≥ 3/4`."

The event `G₁` (`Good1`): `(g₀, g₁) ∈ G_box`, the Definition 4.1 hypotheses of the context
(`h₀` monic irreducible of degree `d`), `c̃⁽¹⁾, c̃⁽²⁾ ∈ L̃_N ∩ B̃`, and the conclusion of
Lemma 4.6(2)
over `Comp` (`DescentReadyC`: the two gcds are `1` and `|Q_good| ≥ ¾|P₀(g₀, g₁)|`).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

/-! ### Probability helpers -/

/-- Conditioning on finitely many values of the first part of a bind. -/
theorem outProb_bind_ge_sum {α β : Type} [Sized α] [DecidableEq α] {c : Comp α}
    {f : α → Comp β} (hc : c.Meas) (hf : ∀ x, (f x).Meas) (Q : β → Prop) (S : Finset α) :
    ∑ x ∈ S, c.outProb (· = x) * (f x).outProb Q ≤ (c >>=ᶜ f).outProb Q := by
  rw [Comp.outProb_bind_out hc hf]
  have hm : ∀ x, MeasurableSet {ω | c.out ω = some x} := fun x => Comp.measurableSet_out_eq hc x
  have he : ∀ x, c.outProb (· = x) = coinMeasure {ω | c.out ω = some x} := fun x => by
    unfold Comp.outProb
    congr 1
    ext ω
    simp
  calc ∑ x ∈ S, c.outProb (· = x) * (f x).outProb Q
      = ∑ x ∈ S, ∫⁻ ω, {ω | c.out ω = some x}.indicator (fun _ => (f x).outProb Q) ω
          ∂coinMeasure := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_indicator_const (hm x), he, mul_comm]
    _ = ∫⁻ ω, ∑ x ∈ S, {ω | c.out ω = some x}.indicator (fun _ => (f x).outProb Q) ω
          ∂coinMeasure :=
        (lintegral_finsetSum _ fun x _ => measurable_const.indicator (hm x)).symm
    _ ≤ _ := lintegral_mono fun ω => by
        rcases h : c.out ω with _ | v
        · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
          rw [Set.indicator_of_notMem]
          simp [h]
        · have e : ∀ x ∈ S, {ω | c.out ω = some x}.indicator (fun _ => (f x).outProb Q) ω =
              if v = x then (f v).outProb Q else 0 := fun x _ => by
            rw [Set.indicator_apply]
            simp only [Set.mem_setOf_eq, h, Option.some.injEq]
            split_ifs with hx <;> simp_all
          rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
          simp only [Option.elim]
          split_ifs <;> simp

/-- A computation with the constant value `v`, `Q v`, satisfies `Q` with probability `1`. -/
theorem outProb_eq_one_of_out {α : Type} {c : Comp α} {v : α} (h : ∀ ω, c.out ω = some v)
    {Q : α → Prop} (hQ : Q v) : c.outProb Q = 1 := by
  unfold Comp.outProb
  have : {ω | ∃ w, c.out ω = some w ∧ Q w} = Set.univ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact ⟨v, h ω, hQ⟩
  rw [this, measure_univ]

/-! ### The context of Step 1 -/

variable (prim : Primitives) (P : Params) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- `h₀ = X^d + ∑_{i<d} h̄ᵢ Xⁱ` of `ctxOf g h` is `h` for `h` monic of degree `d`. -/
theorem h0_ctxOf (g : ℕ × ℕ) {h : Polynomial (ZMod 3)} (hm : h.Monic) (hd : h.natDegree = P.d) :
    (ctxOf P g h).h0 = h := by
  unfold PolyCtx.h0
  conv_rhs => rw [hm.as_sum, hd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ctxOf, PolyCtx.h0.C_]

/-- **The Definition 4.1 hypotheses of Step 1's context**: for `(g₀, g₁) ∈ G_box` and `h₀` a monic
irreducible of degree `d` (the §2.1 primitive's output), `ctxOf g h₀` satisfies `Hyp`. -/
theorem hyp_ctxOf (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {g : ℕ × ℕ} (hg : g ∈ P.Gbox)
    {h : Polynomial (ZMod 3)} (hh : h ∈ IrredF3 P.d) : (ctxOf P g h).Hyp := by
  classical
  unfold Params.Gbox at hg
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hg
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hcop, hcop3N⟩ := hg
  have hcN : Nat.Coprime (g.1 * g.2) P.N :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop3N
  have hc3 : Nat.Coprime (g.1 * g.2) 3 :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop3N
  obtain ⟨hm, hirr, hd⟩ := hh
  unfold PolyCtx.Hyp BaseHyp
  refine ⟨⟨hB, h1, h2, h3, h4, hcop, hcN⟩, hc3, fun i => by
    show (h.coeff i).val < 3; exact ZMod.val_lt _, ?_⟩
  rw [h0_ctxOf P g hm hd]
  exact hirr

/-! ### The gates of Step 1 -/

/-- **The gates pass** on a context with `N > 1`, `gcd(g₁, N) = 1`: if `gcd(c_{ι,d}, N) = 1` and
`gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1`, the gate of side `ι` returns `ok`. -/
theorem out_gateSideC_ok (C : PolyCtx) (c : C.Vec) (hN : 1 < C.N) (hcop : Nat.Coprime C.g₁ C.N)
    (h1 : Int.gcd (C.cd c) C.N = 1) (h2 : Int.gcd (gateVal C c) C.N = 1) (ω : ℕ → Bool) :
    (gateSideC prim C c).out ω = some (.ok true) := by
  unfold gateSideC
  simp only [Comp.out_bind, out_coeffC, out_ftilC, prim.out_gcdC, Option.bind_some,
    out_gateValC prim C c (by omega) hcop, h1, h2]
  show some (gateRes C.N 1 1) = _
  unfold gateRes
  simp only [lt_irrefl, false_and, ↓reduceIte, or_self]
  rw [if_neg (by omega)]

/-- The good event of Step 1 (`G₁`): `(g₀, g₁) ∈ G_box`, `Hyp`, `c̃⁽¹⁾, c̃⁽²⁾ ∈ L̃_N ∩ B̃`, and the
conclusion of Lemma 4.6(2) over `Comp` (`DescentReadyC`). -/
def Good1 [StatedStepCosts prim.C] (s : S1 P) : Prop :=
  s.1.1 ∈ P.Gbox ∧ (ctxOf P s.1.1 s.1.2).Hyp ∧ s.2.1 ∈ (ctxOf P s.1.1 s.1.2).LNBt ∧
    s.2.2 ∈ (ctxOf P s.1.1 s.1.2).LNBt ∧ (ctxOf P s.1.1 s.1.2).DescentReadyC prim fac s.2.1 s.2.2

/-- The coprimality `gcd(g₁, N) = 1` of a context satisfying `Hyp`. -/
theorem coprime_g1 {C : PolyCtx} (hH : C.Hyp) : Nat.Coprime C.g₁ C.N :=
  Nat.Coprime.coprime_mul_left hH.1.2.2.2.2.2.2

/-- `gcd(c_{1,d} c_{2,d}, N) = 1` gives `gcd(c_{ι,d}, N) = 1`. -/
theorem gcd_left_of_mul {a b : ℤ} {N : ℕ} (h : Int.gcd (a * b) N = 1) : Int.gcd a N = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  exact h.of_mul_left_left

theorem gcd_right_of_mul {a b : ℤ} {N : ℕ} (h : Int.gcd (a * b) N = 1) : Int.gcd b N = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  exact h.of_mul_left_right

/-- **The tail of Step 1** (the two gates and the result) on a tuple in `G₁` returns `ok` of it
on every coin sequence, so it lands in `G₁` with probability `1`. -/
theorem outProb_gates [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3))
    (c₁ c₂ : Fin (P.d + 1) → ℤ)
    (hG : Good1 prim P fac ((g, h), (c₁, c₂))) (hN : 1 < P.N) :
    (Comp.bindDC (gateSideC prim (ctxOf P g h) c₁) fun _ =>
      Comp.bindDC (gateSideC prim (ctxOf P g h) c₂) fun _ =>
        Comp.pure (DOut.ok ((g, h), (c₁, c₂)))).outProb
      (fun o => ∃ s, o = .ok s ∧ Good1 prim P fac s) = 1 := by
  obtain ⟨-, hH, -, -, hr1, hr2, hr3, -⟩ := id hG
  have hcop := coprime_g1 hH
  have hout : ∀ ω, (Comp.bindDC (gateSideC prim (ctxOf P g h) c₁) fun _ =>
      Comp.bindDC (gateSideC prim (ctxOf P g h) c₂) fun _ =>
        Comp.pure (DOut.ok ((g, h), (c₁, c₂)))).out ω = some (DOut.ok ((g, h), (c₁, c₂))) := by
    intro ω
    have h2 : Int.gcd (gateVal (ctxOf P g h) c₁) (ctxOf P g h).N = 1 := hr2
    have h3 : Int.gcd (gateVal (ctxOf P g h) c₂) (ctxOf P g h).N = 1 := hr3
    have e₁ := out_gateSideC_ok prim (ctxOf P g h) c₁ hN hcop (gcd_left_of_mul hr1) h2 (evens ω)
    have e₂ := out_gateSideC_ok prim (ctxOf P g h) c₂ hN hcop (gcd_right_of_mul hr1) h3
      (evens (odds ω))
    unfold Comp.bindDC
    rw [Comp.out_bind, e₁, Option.bind_some, Comp.out_bind, e₂, Option.bind_some]
    rfl
  exact outProb_eq_one_of_out hout ⟨_, rfl, hG⟩

/-! ### The two Lemma 4.2(2) draws -/

/-- Step 1 after `(g₀, g₁)` and `h₀`: the two capped Lemma 4.2(2) draws and the gates. -/
noncomputable def pairC [StatedStepCosts prim.C] (g : ℕ × ℕ)
    (h : Polynomial (ZMod 3)) : Comp (DOut (S1 P)) :=
  (ctxOf P g h).lapSampler prim >>=ᶜ fun o₁ => match o₁ with
    | none => Comp.pure .fail
    | some c₁ => (ctxOf P g h).lapSampler prim >>=ᶜ fun o₂ => match o₂ with
      | none => Comp.pure .fail
      | some c₂ =>
        Comp.bindDC (gateSideC prim (ctxOf P g h) c₁) fun _ =>
        Comp.bindDC (gateSideC prim (ctxOf P g h) c₂) fun _ =>
          Comp.pure (.ok ((g, h), (c₁, c₂)))

/-- `drawH0` and `pairC`. -/
noncomputable def h0PairC [StatedStepCosts prim.C] (g : ℕ × ℕ) : Comp (DOut (S1 P)) :=
  drawH0 prim P >>=ᶜ fun oh => match oh with
    | none => Comp.pure .fail
    | some h => pairC prim P g h

theorem step1C_eq
    [StatedStepCosts prim.C] : step1C prim P = P.gboxDraw prim >>=ᶜ fun og => match og with
    | none => Comp.pure .fail
    | some g => h0PairC prim P g := rfl

theorem ok_pairC [StatedStepCosts prim.C] (g : ℕ × ℕ)
    (h : Polynomial (ZMod 3)) : (pairC prim P g h).Ok := by
  unfold pairC
  refine Comp.ok_bind (ok_lapSampler prim _) fun o₁ => ?_
  rcases o₁ with _ | c₁
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_lapSampler prim _) fun o₂ => ?_
  rcases o₂ with _ | c₂
  · exact Comp.ok_pure _
  exact Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
    Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _

theorem ok_h0PairC [StatedStepCosts prim.C] (g : ℕ × ℕ) : (h0PairC prim P g).Ok := by
  unfold h0PairC
  refine Comp.ok_bind (ok_drawH0 prim P) fun oh => ?_
  rcases oh with _ | h
  · exact Comp.ok_pure _
  · exact ok_pairC prim P g h

/-- The event "Step 1 returned a tuple in `G₁`". -/
def Ev1 [StatedStepCosts prim.C] (o : DOut (S1 P)) : Prop := ∃ s, o = .ok s ∧ Good1 prim P fac s

open Classical in
/-- **The two Lemma 4.2(2) draws** for fixed `(g₀, g₁) ∈ G_box` and `h₀` with `Hyp`: Step 1 lands in
`G₁` with probability at least `∑_{c̃⁽¹⁾, c̃⁽²⁾ ∈ L̃_N ∩ B̃} Pr_cap[c̃⁽¹⁾] Pr_cap[c̃⁽²⁾]
1_{DescentReadyC}`. -/
theorem pairC_ge [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (hg : g ∈ P.Gbox)
    (hH : (ctxOf P g h).Hyp) (hN : 1 < P.N) :
    ∑ c₁ ∈ (ctxOf P g h).LNBt, ∑ c₂ ∈ (ctxOf P g h).LNBt,
        ((ctxOf P g h).lapSampler prim).outProb (· = some c₁) *
          ((ctxOf P g h).lapSampler prim).outProb (· = some c₂) *
          (if (ctxOf P g h).DescentReadyC prim fac c₁ c₂ then 1 else 0) ≤
      (pairC prim P g h).outProb (Ev1 prim P fac) := by
  set C := ctxOf P g h with hCdef
  have hmeas := C.meas_lapSampler prim
  unfold pairC
  refine le_trans ?_ (outProb_bind_ge_sum hmeas (fun o => ?_) _ (C.LNBt.map
    ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | c₁
    · exact Comp.meas_pure _
    · exact Comp.meas_bind hmeas fun o₂ => by
        rcases o₂ with _ | c₂
        · exact Comp.meas_pure _
        · exact (Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
            Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _).1
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun c₁ hc₁ => ?_
  simp only [Function.Embedding.coeFn_mk]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (outProb_bind_ge_sum hmeas (fun o => ?_) _ (C.LNBt.map
    ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | c₂
    · exact Comp.meas_pure _
    · exact (Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
        Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _).1
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun c₂ hc₂ => ?_
  simp only [Function.Embedding.coeFn_mk]
  refine mul_le_mul_right ?_ _
  split_ifs with hr
  · exact (outProb_gates prim P fac g h c₁ c₂ ⟨hg, hH, hc₁, hc₂, hr⟩ hN).symm.le
  · exact zero_le

/-! ### The `h₀` draw -/

/-- The monic irreducibles of degree `d` over `𝔽₃` are finitely many. -/
theorem IrredF3_finite (d : ℕ) : (IrredF3 d).Finite := by
  refine (Set.finite_range fun v : Fin (d + 1) → ZMod 3 =>
    ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (v i)).subset fun h hh => ?_
  obtain ⟨-, -, hd⟩ := hh
  refine ⟨fun i => h.coeff i, ?_⟩
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (h.coeff i)) (d + 1)]
  exact (h.as_sum_range' (d + 1) (by omega)).symm

theorem IrredF3_card_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Nat.card (IrredF3 d) := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_many_irreducible d hd
  have hpos : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0, mul_zero] at hcard
      exact absurd hcard (by have := Nat.one_le_pow d 3 (by norm_num); omega)
    · exact h0
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
  have : Nonempty (IrredF3 d) := ⟨⟨f, hS f hf⟩⟩
  have := (IrredF3_finite d).to_subtype
  exact Nat.card_pos

/-- **The `h₀` draw** (Definition 6.1 Step 1, §2.1 primitive): if, for every monic irreducible `h₀`
of degree `d`, the rest of Step 1 lands in `G₁` with probability `≥ b`, then from `(g₀, g₁)`
Step 1 does with probability `≥ (1 − (1 − 1/(2d))^{T_{h₀}}) b`. -/
theorem hC_ge [StatedStepCosts prim.C] (g : ℕ × ℕ) (hd : 3 ≤ P.d) (b : ℝ≥0∞)
    (hb : ∀ h ∈ IrredF3 P.d, b ≤ (pairC prim P g h).outProb (Ev1 prim P fac)) :
    (1 - (1 - (2 * P.d : ℝ≥0∞)⁻¹) ^ Th0 P) * b ≤ (h0PairC prim P g).outProb (Ev1 prim P fac) := by
  classical
  set c := (prim.irredF3 P.d (Th0 P) hd ((Params.d_odd (P := P))))
  obtain ⟨⟨hm, -⟩, hfail, hunif, -⟩ := c.2
  have hfin := IrredF3_finite P.d
  set T := hfin.toFinset
  have hcard : (T.card : ℝ≥0∞) = Nat.card (IrredF3 P.d) := by
    rw [Nat.card_eq_card_finite_toFinset hfin]
  have hpos := IrredF3_card_pos (d := P.d) (by omega)
  have hD : drawH0 prim P = c.1 := by unfold drawH0; rw [dif_pos hd]
  have hsp : ∀ h, (drawH0 prim P).outProb (· = some h) = sampleProb c.1 h := fun h => by
    rw [hD]; unfold Comp.outProb sampleProb; congr 1; ext ω; simp
  have hsum : ∑ h ∈ T, (drawH0 prim P).outProb (· = some h) = 1 - failProb c.1 := by
    rw [Finset.sum_congr rfl fun h hh => (hsp h).trans (hunif h ((Set.Finite.mem_toFinset _).1 hh)),
      Finset.sum_const, nsmul_eq_mul, hcard, ENNReal.div_eq_inv_mul, ← mul_assoc,
      mul_comm (Nat.card _ : ℝ≥0∞)]
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), one_mul]
  unfold h0PairC
  refine le_trans ?_ (outProb_bind_ge_sum (ok_drawH0 prim P).1 (fun o => ?_) _
    (T.map ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | h
    · exact Comp.meas_pure _
    · exact (ok_pairC prim P g h).1
  rw [Finset.sum_map]
  calc (1 - (1 - (2 * P.d : ℝ≥0∞)⁻¹) ^ Th0 P) * b ≤ (1 - failProb c.1) * b :=
        mul_le_mul_left (tsub_le_tsub_left hfail _) _
    _ = ∑ h ∈ T, (drawH0 prim P).outProb (· = some h) * b := by rw [← Finset.sum_mul, hsum]
    _ ≤ _ := Finset.sum_le_sum fun h hh => by
        simp only [Function.Embedding.coeFn_mk]
        exact mul_le_mul_right (hb h ((Set.Finite.mem_toFinset _).1 hh)) _

open Classical in
/-- `pairC_ge` with the capped output probabilities as reals (`pcap`). -/
theorem pairC_ge_real [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3))
    (hg : g ∈ P.Gbox)
    (hH : (ctxOf P g h).Hyp) (hN : 1 < P.N) (x : ℝ)
    (hx : x ≤ ∑ c₁ ∈ (ctxOf P g h).LNBt, ∑ c₂ ∈ (ctxOf P g h).LNBt,
      (ctxOf P g h).pcap prim c₁ * (ctxOf P g h).pcap prim c₂ *
        (if (ctxOf P g h).DescentReadyC prim fac c₁ c₂ then 1 else 0)) :
    ENNReal.ofReal x ≤ (pairC prim P g h).outProb (Ev1 prim P fac) := by
  set C := ctxOf P g h
  have hne : ∀ c, (C.lapSampler prim).outProb (· = some c) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  refine le_trans (ENNReal.ofReal_le_ofReal hx) (le_trans (le_of_eq ?_)
    (pairC_ge prim P fac g h hg hH hN))
  rw [ENNReal.ofReal_sum_of_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ => by
    unfold PolyCtx.pcap; positivity]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun c₂ _ => by unfold PolyCtx.pcap; positivity]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  unfold PolyCtx.pcap
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (hne c₁), ENNReal.ofReal_toReal (hne c₂)]
  split_ifs <;> simp <;> rfl

/-! ### The `G_box` draw -/

/-- The capped `G_box` draw returns `none` or a point of `G_box` (mass `≥ 1`). -/
theorem gbox_mass {c : ℝ≥0∞}
    (hc : ∀ g ∈ P.Gbox, (P.gboxDraw prim).outProb (· = some g) = c)
    (h0 : ∀ g ∉ P.Gbox, (P.gboxDraw prim).outProb (· = some g) = 0) :
    1 ≤ (P.gboxDraw prim).outProb (· = none) + P.Gbox.card * c := by
  classical
  have hhalt := P.returns_gboxDraw prim
  have he : ∀ o, (P.gboxDraw prim).outProb (· = o) =
      coinMeasure {ω | (P.gboxDraw prim).out ω = some o} :=
    fun o => by unfold Comp.outProb; congr 1; ext ω; simp
  have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ {ω | (P.gboxDraw prim).out ω = some none} ∪
      (⋃ g ∈ P.Gbox, {ω | (P.gboxDraw prim).out ω = some (some g)}) ∪
      ⋃ g : {g : ℕ × ℕ // g ∉ P.Gbox}, {ω | (P.gboxDraw prim).out ω = some (some g.1)} := by
    intro ω _
    obtain ⟨o, ho⟩ : ∃ o, (P.gboxDraw prim).out ω = some o := by
      have := hhalt ω
      unfold Comp.out
      rcases h : P.gboxDraw prim ω with _ | p
      · rw [h] at this; cases this
      · exact ⟨p.1, rfl⟩
    rcases o with _ | g
    · exact Or.inl (Or.inl ho)
    · by_cases hg : g ∈ P.Gbox
      · exact Or.inl (Or.inr (Set.mem_biUnion hg ho))
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨g, hg⟩, ho⟩)
  have hnull : coinMeasure (⋃ g : {g : ℕ × ℕ // g ∉ P.Gbox},
      {ω | (P.gboxDraw prim).out ω = some (some g.1)}) = 0 :=
    measure_iUnion_null fun g => by rw [← he]; exact h0 g.1 g.2
  calc (1 : ℝ≥0∞) = coinMeasure Set.univ := measure_univ.symm
    _ ≤ _ := measure_mono hcov
    _ ≤ coinMeasure {ω | (P.gboxDraw prim).out ω = some none} +
          coinMeasure (⋃ g ∈ P.Gbox, {ω | (P.gboxDraw prim).out ω = some (some g)}) + 0 := by
        refine (measure_union_le _ _).trans ?_
        rw [hnull]
        exact add_le_add_left (measure_union_le (μ := coinMeasure) _ _) _
    _ ≤ _ := by
        rw [add_zero, he]
        refine add_le_add_right ((measure_biUnion_finset_le (μ := coinMeasure) P.Gbox
          (fun g => {ω | (P.gboxDraw prim).out ω = some (some g)})).trans (le_of_eq ?_)) _
        rw [Finset.sum_congr rfl fun g hg => (he (some g)).symm.trans (hc g hg),
          Finset.sum_const, nsmul_eq_mul]

/-- **The `G_box` draw** (Lemma 4.3 with the p. 45 cap): if from every `(g₀, g₁)` in `Ggood ⊆ G_box`
Step 1 lands in `G₁` with probability `≥ B`, then Step 1 does with probability
`≥ |Ggood| · c · B`, `c` the probability of each point of `G_box`. -/
theorem step1C_ge_of [StatedStepCosts prim.C] (c : ℝ≥0∞)
    (hc : ∀ g ∈ P.Gbox, (P.gboxDraw prim).outProb (· = some g) = c)
    (Ggood : Finset (ℕ × ℕ)) (hsub : Ggood ⊆ P.Gbox) (B : ℝ≥0∞)
    (hB : ∀ g ∈ Ggood, B ≤ (h0PairC prim P g).outProb (Ev1 prim P fac)) :
    (Ggood.card : ℝ≥0∞) * c * B ≤ (step1C prim P).outProb (Ev1 prim P fac) := by
  classical
  rw [step1C_eq]
  refine le_trans ?_ (outProb_bind_ge_sum (P.meas_gboxDraw prim) (fun o => ?_) _
    (Ggood.map ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | g
    · exact Comp.meas_pure _
    · exact (ok_h0PairC prim P g).1
  rw [Finset.sum_map]
  calc (Ggood.card : ℝ≥0∞) * c * B = ∑ g ∈ Ggood, c * B := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun g hg => by
        simp only [Function.Embedding.coeFn_mk]
        rw [hc g (hsub hg)]
        exact mul_le_mul_right (hB g hg) _

/-! ### Numerics (the `o(1)` of p. 47) -/

theorem sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h3 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    nlinarith [ih, h3]

/-- `e^{−y} ≤ 1/(1 + y)`. -/
theorem exp_neg_le_inv (y : ℝ) (hy : 0 ≤ y) : exp (-y) ≤ 1 / (1 + y) := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp y])

/-- The `L̂₁ ≥ 9999` of a large `N`. -/
theorem L1h_ge (hP : P.Spec) (hL : LargeN P.N) : (9999 : ℝ) ≤ P.L1h := by
  have h1 := abs_le.1 hP.L1h_near
  linarith [hL.logN]

/-- `2 e^{−5 (ln N)²} ≤ 1/100`. -/
theorem two_exp_le (hL : LargeN P.N) : 2 * exp (-5 * log P.N ^ 2) ≤ 1 / 100 := by
  have hl := hL.logN
  have h := exp_neg_le_inv (5 * log P.N ^ 2) (by positivity)
  rw [neg_mul] at *
  have : 1 / (1 + 5 * log (P.N : ℝ) ^ 2) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

/-- The `h₀` timeout: `(1 − 1/(2d))^{T_{h₀}} ≤ 1/100`. -/
theorem h0_timeout_le (hP : P.Spec) (hL : LargeN P.N) (hd : 3 ≤ P.d) :
    (1 - (2 * P.d : ℝ≥0∞)⁻¹) ^ Th0 P ≤ ENNReal.ofReal (1 / 100) := by
  have hL1 := L1h_ge P hP hL
  set u : ℝ := 1 / (2 * P.d)
  have hdpos : (0 : ℝ) < P.d := by exact_mod_cast (show 0 < P.d by omega)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (3 : ℝ) ≤ P.d := by exact_mod_cast hd
    linarith
  have he : (1 - (2 * P.d : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - u) := by
    rw [ENNReal.ofReal_sub _ hu0, ENNReal.ofReal_one]
    congr 1
    rw [show u = (2 * P.d : ℝ)⁻¹ by simp [u], ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [he, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT : 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 ≤ Th0 P := Nat.le_ceil _
  have hun : 99 ≤ u * Th0 P := by
    have h1 : 99 ≤ u * (20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2) := by
      have : u * (20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2) = 10 * ((P.L1h : ℝ) + 1) ^ 2 := by
        simp only [u]; field_simp; ring
      rw [this]; nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hT hu0)
  calc (1 - u) ^ Th0 P ≤ exp (-u) ^ Th0 P :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-u)]) _
    _ = exp (-(u * Th0 P)) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ 1 / (1 + u * Th0 P) := exp_neg_le_inv _ (by positivity)
    _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The `G_box` timeout: `T_G · 2f + (3/4)^{T_G} ≤ 1/100` for `f < 2^{−T_el}`. -/
theorem gbox_timeout_le (hP : P.Spec) (hL : LargeN P.N) (f : ℝ≥0∞) (hf : f < 2⁻¹ ^ P.Tel) :
    (P.TGbox : ℝ≥0∞) * (2 * f) + (3 / 4) ^ P.TGbox ≤ ENNReal.ofReal (1 / 100) := by
  have hL1 := L1h_ge P hP hL
  set x : ℝ := ((P.L1h : ℝ) + 1) ^ 2
  have hx : 10 ^ 8 ≤ x := by simp only [x]; nlinarith
  have hTel : 10 * x ≤ P.Tel := Nat.le_ceil _
  have hTG : (P.TGbox : ℝ) < 10 ^ 3 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hTG20 : 20 ≤ P.TGbox := by
    have : (20 : ℝ) ≤ P.TGbox := le_trans (by nlinarith) (Nat.le_ceil (10 ^ 3 * x))
    exact_mod_cast this
  have hTel9 : 10 ^ 9 ≤ P.Tel := by
    have : (10 ^ 9 : ℝ) ≤ P.Tel := by nlinarith
    exact_mod_cast this
  have hT101 : P.TGbox ≤ 101 * P.Tel := by
    have : (P.TGbox : ℝ) ≤ 101 * P.Tel := by nlinarith
    exact_mod_cast this
  have h400 : 400 * P.TGbox ≤ 2 ^ P.Tel := by
    have := sq_le_two_pow P.Tel (by omega)
    nlinarith
  have h400r : (400 : ℝ) * P.TGbox ≤ 2 ^ P.Tel := by exact_mod_cast h400
  have h1 : (P.TGbox : ℝ≥0∞) * (2 * f) ≤ ENNReal.ofReal (1 / 200) := by
    have hf' : f ≤ ENNReal.ofReal ((2 ^ P.Tel : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
      exact hf.le
    calc (P.TGbox : ℝ≥0∞) * (2 * f) ≤ ENNReal.ofReal (P.TGbox) * (ENNReal.ofReal 2 *
          ENNReal.ofReal ((2 ^ P.Tel : ℝ)⁻¹)) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]; gcongr
      _ = ENNReal.ofReal (P.TGbox * (2 * (2 ^ P.Tel : ℝ)⁻¹)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith)
  have h2 : (3 / 4 : ℝ≥0∞) ^ P.TGbox ≤ ENNReal.ofReal (1 / 200) := by
    have e : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [e, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((3 : ℝ) / 4) ^ P.TGbox ≤ (3 / 4) ^ 20 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hTG20
      _ ≤ 1 / 200 := by norm_num
  calc _ ≤ ENNReal.ofReal (1 / 200) + ENNReal.ofReal (1 / 200) := add_le_add h1 h2
    _ = ENNReal.ofReal (1 / 100) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ### Step 1 `≥ 3/4` -/

open Classical in
/-- **Step 1 of the outer phase lands in `G₁` with probability `≥ 3/4`** (proof of Theorem 1.1,
Step 3, PDF p. 47: "By Lemmas 4.2(2), 4.3, and 4.6(2), Step 1 finishes without timeout and
produces `(g₀, g₁, f₁, f₂)` satisfying `gcd(c_{ι,d} f̃′_ι(c_{ι,d} m_N), N) = 1` and
`|Q_good| ≥ ¾|P₀(g₀, g₁)|` with probability `≥ 9/10 · 9/10 − o(1) ≥ 3/4`"). Lemma 4.3 gives the
`9/10` of `G_box` with `|good| ≥ (4/5)|P₀|`; Lemma 4.6(2) over `Comp` (`lemma_4_6_2C_palg`) the
`9/10` of `P_alg`-pairs with `DescentReadyC`; Lemma 4.2(2) (`lapSampler_pair_ge`) the capped
pair law within `2e^{−5(ln N)²}`; the `o(1)` are the `G_box`, `h₀` and sampler timeouts:
`(9/10)(99/100) · (99/100)(9/10 − 1/100) ≥ 3/4`. -/
theorem step1C_ge (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))),
      FacSpec fac P.N → (∀ m, (fac m).Ok) →
      (3 / 4 : ℝ≥0∞) ≤ (step1C prim P).outProb (Ev1 prim P fac) := by
  refine (((lemma_4_3 hC).and (lemma_4_6_2C_palg hC)).and ((palgDist_samplerLaw_and_pair_ge.and
    Params.evLargeN).and (Params.gboxDraw_none_le_ev.and shift_basic))).mono
    fun P hP hall hB prim _ fac hfac hfacOk => ?_
  obtain ⟨⟨h43, h46⟩, ⟨hsamp, hL⟩, hnone, hsh⟩ := hall
  obtain ⟨-, hprob⟩ := h43 hB
  obtain ⟨h1, hnone⟩ := hnone hB
  have hd : 3 ≤ P.d := by
    have := hsh.1; have := (Params.d_odd (P := P)); obtain ⟨k, hk⟩ := this; omega
  have hN : 1 < P.N := by have := hP.four_le_N; omega
  obtain ⟨c, hc, hc0⟩ := Params.gboxDraw_some prim P h1
  set Ggood := P.Gbox.filter fun g =>
    (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card
  -- the pair bound, for every good `g` and every `h₀`
  have hpair : ∀ g ∈ Ggood, ∀ h ∈ IrredF3 P.d,
      ENNReal.ofReal (9 / 10 - 1 / 100) ≤ (pairC prim P g h).outProb (Ev1 prim P fac) := by
    intro g hgG h hh
    obtain ⟨hg, hgq⟩ := Finset.mem_filter.1 hgG
    have hQ : 4 * (P.rootPrimes g.1 g.2).card ≤ 5 * (P.goodRootPrimes g.1 g.2).card := by
      have : (4 : ℝ) * (P.rootPrimes g.1 g.2).card ≤ 5 * (P.goodRootPrimes g.1 g.2).card := by
        linarith
      exact_mod_cast this
    have hH := hyp_ctxOf P hB hg hh
    set C := ctxOf P g h
    have hg' : (C.g₀, C.g₁) ∈ P.Gbox := hg
    have hR := h46 C rfl hH hg' prim fac hfac hfacOk hQ
    let Φ : C.Vec → C.Vec → ℝ := fun c₁ c₂ => if C.DescentReadyC prim fac c₁ c₂ then 1 else 0
    have hE := (hsamp prim C rfl hH).2 Φ (fun x y => by
      simp only [Φ]; split_ifs <;> norm_num)
    have he := two_exp_le P hL
    refine (ENNReal.ofReal_le_ofReal ?_).trans (pairC_ge_real prim P fac g h hg hH hN _ hE)
    have : C.palgDist.expect (fun c₁ => C.palgDist.expect fun c₂ => Φ c₁ c₂) =
        C.palgDist.expect fun c₁ => C.palgDist.prob fun c₂ => C.DescentReadyC prim fac c₁ c₂ := by
      unfold Dist.prob; rfl
    have hCN : C.N = P.N := rfl
    rw [hCN] at *
    linarith
  -- the `h₀` draw
  have hth := h0_timeout_le P hP hL hd
  have hBg : ∀ g ∈ Ggood, ENNReal.ofReal (99 / 100) * ENNReal.ofReal (9 / 10 - 1 / 100) ≤
      (h0PairC prim P g).outProb (Ev1 prim P fac) := by
    intro g hg
    refine le_trans (mul_le_mul_left ?_ _) (hC_ge prim P fac g hd _ (hpair g hg))
    calc ENNReal.ofReal (99 / 100) = 1 - ENNReal.ofReal (1 / 100) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ _ := tsub_le_tsub_left hth _
  -- the `G_box` draw
  have hstep := step1C_ge_of prim P fac c hc Ggood (Finset.filter_subset _ _) _ hBg
  have hmass := gbox_mass prim P hc hc0
  have htG : (P.gboxDraw prim).outProb (· = none) ≤ ENNReal.ofReal (1 / 100) :=
    (hnone prim).trans (gbox_timeout_le P hP hL _
      (prim.uniformCapped (P.G + 1) P.Tel (by omega) h1).2.2.1)
  have hGc : ENNReal.ofReal (99 / 100) ≤ P.Gbox.card * c := by
    calc ENNReal.ofReal (99 / 100) = 1 - ENNReal.ofReal (1 / 100) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ 1 - (P.gboxDraw prim).outProb (· = none) := tsub_le_tsub_left htG _
      _ ≤ _ := tsub_le_iff_left.2 hmass
  -- Lemma 4.3's probability under `Unif(G_box)`, in counts
  have hcard : ENNReal.ofReal (9 / 10) * P.Gbox.card ≤ Ggood.card := by
    have hne : (P.Gbox.card : ℝ≥0∞) ≠ 0 := by
      intro h0
      rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h0
      rw [h0, Finset.coe_empty, ProbabilityTheory.uniformOn_empty_meas,
        MeasureTheory.Measure.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hprob
      norm_num at hprob
    have hset : (P.Gbox : Set (ℕ × ℕ)) ∩ {g | (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤
        (P.goodRootPrimes g.1 g.2).card} = (Ggood : Set (ℕ × ℕ)) := by
      ext g; simp [Ggood]
    rw [← ProbabilityTheory.uniformOn_inter_self (Finset.finite_toSet _), hset,
      ProbabilityTheory.uniformOn_apply_finset, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
      ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl (by simp))] at hprob
    exact hprob
  refine le_trans ?_ hstep
  calc (3 / 4 : ℝ≥0∞) ≤ ENNReal.ofReal (9 / 10) * ENNReal.ofReal (99 / 100) *
        (ENNReal.ofReal (99 / 100) * ENNReal.ofReal (9 / 10 - 1 / 100)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        rw [show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ (Ggood.card : ℝ≥0∞) * c * (ENNReal.ofReal (99 / 100) *
        ENNReal.ofReal (9 / 10 - 1 / 100)) := by
        refine mul_le_mul_left ?_ _
        calc ENNReal.ofReal (9 / 10) * ENNReal.ofReal (99 / 100)
            ≤ ENNReal.ofReal (9 / 10) * (P.Gbox.card * c) := mul_le_mul_right hGc _
          _ = ENNReal.ofReal (9 / 10) * P.Gbox.card * c := by rw [mul_assoc]
          _ ≤ _ := mul_le_mul_left hcard _

end PhaseC

end IntegerFactorization
