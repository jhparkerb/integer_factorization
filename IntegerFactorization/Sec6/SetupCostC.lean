import IntegerFactorization.Sec6.SetupDrawsC
import IntegerFactorization.Sec6.SetupGateC
import IntegerFactorization.Sec6.Step3
import IntegerFactorization.Sec6.SetupNumC

/-!
# Steps 1–2 of the outer phase: expected time and worst-case space (PDF pp. 47–48)

Proof of Theorem 1.1, Step 4 (PDF p. 48): "Steps 1 and 2: Step 1 uses `(ln N)^{O(1)}` bit
operations; enumerating `F_ι(B)` uses `O(dB²(ln N)²) ≤ L_N(1/3, 36.5)`; character sampling in
Step 2 uses `≤ L_N(1/3, 8)` (Lemma 5.1(3)); total `≤ L_N(1/3, 37)`."

Proof of Theorem 1.1, Step 2 (PDF p. 47): "Step 1 uses `(ln N)^{O(1)}` space; Step 2 uses
`O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space (Lemma 5.1(3))", and "`R_tot ≤ 4dB ≤
L_N(1/3, 18.1)`" (p. 47), `M_cap ≤ L_N(1/3, 21.15)` (p. 49).

`SetupOKAll P D` records what Steps 1–2 store on **every** coin sequence (the exact structure of
`D`, the sizes of everything stored, the passed gates, the characters' membership in `I_ch`, and
the bounds on `R_tot`, `M_cap` and the bits of `D`); `SetupOK P D` adds the facts that hold
**almost surely** (the laws of the draws: `(g₀, g₁) ∈ G_box`, `h₀` irreducible, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`,
and what follows: Definition 4.1's hypotheses, the form fields of Lemma 5.1(3), Lemma 5.2's
hypotheses).
-/

namespace IntegerFactorization

open Real Phase
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace PhaseC

/-- **What Steps 1–2 store, on every coin sequence** (Definition 6.1 Steps 1–2, PDF p. 45). -/
structure SetupOKAll (P : Params) (D : SetupData P) : Prop where
  /-- `D.1 = ⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩` for the draws' outputs. -/
  shape : ∃ (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ c₂ : Fin (P.d + 1) → ℤ)
    (ch₁ ch₂ : Fin (Lch P) → ℕ × ℕ), D.1 = ⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩
  /-- the enumerated lists: the primes `p ≤ B`, `F₁(B)`, `F₂(B)` (Step 2). -/
  lists : D.2.2 = (primesB (P := P), factorBase D.1 .one, factorBase D.1 .two)
  /-- `(R_tot, M_cap)`, `R_tot = D_row + 3`, `M_cap = R_tot · M_cf` (Steps 2–3). -/
  caps : D.2.1 = (Rtot D.1, Mcap D.1)
  /-- `G ≤ g₀, g₁ ≤ N`. -/
  g_range : P.G ≤ D.1.C.g₀ ∧ P.G ≤ D.1.C.g₁ ∧ D.1.C.g₀ ≤ P.N ∧ D.1.C.g₁ ≤ P.N
  /-- the coprimality tested by the `G_box` draw. -/
  g_cop : Nat.Coprime D.1.C.g₀ D.1.C.g₁ ∧ Nat.Coprime (D.1.C.g₀ * D.1.C.g₁) (3 * P.N)
  /-- `h̄ᵢ ∈ {0, 1, 2}`. -/
  hbar : ∀ i, D.1.C.hbar i < 3
  /-- `‖c̃⁽ι⁾‖_∞ ≤ W + 1` (the accepted lattice points lie in the box `B_R`, `R ≤ W + 1`). -/
  c_le : ∀ ι i, |D.1.X.vec ι i| ≤ (P.W : ℤ) + 1
  /-- `|c_{ι,i}| ≤ 2M`. -/
  coeff_le : ∀ ι i, |D.1.C.coeff (D.1.X.vec ι) i| ≤ 2 * (P.M : ℤ)
  /-- the gates of Step 1 passed: `gcd(c_{ι,d}, N) = gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1`. -/
  gate : ∀ ι, Int.gcd (D.1.C.cd (D.1.X.vec ι)) P.N = 1 ∧
    Int.gcd (gateVal D.1.C (D.1.X.vec ι)) P.N = 1
  /-- the characters lie in `I_ch(ι)` (read from `f̃_ι`). -/
  chars : ∀ j, D.1.ch₁ j ∈ IchV D.1.C D.1.c₁ ∧ D.1.ch₂ j ∈ IchV D.1.C D.1.c₂
  /-- `|F_ι(B)| ≤ d π(B)` ("since `p ∤ c_{ι,d}`", PDF p. 45). -/
  fb_le : ∀ ι, (factorBase D.1 ι).length ≤ P.d * (primesB (P := P)).length
  /-- `R_tot ≤ L_N(1/3, 18.1)` (PDF p. 47). -/
  Rtot_le : (Rtot D.1 : ℝ) ≤ L13 P.N 18.1
  /-- `M_cap ≤ L_N(1/3, 21.15)` (PDF p. 49). -/
  Mcap_le : (Mcap D.1 : ℝ) ≤ L13 P.N 21.15
  /-- the stored data has `≤ L_N(1/3, 18.2)` bits. -/
  bits_le : (Sized.bits D : ℝ) ≤ L13 P.N 18.2

/-- **What Steps 1–2 store, almost surely**: `SetupOKAll` and the facts of the draws' laws. -/
structure SetupOK (P : Params) (D : SetupData P) : Prop where
  all : SetupOKAll P D
  /-- `(g₀, g₁) ∈ G_box` (Lemma 4.3). -/
  gbox : (D.1.C.g₀, D.1.C.g₁) ∈ P.Gbox
  /-- `h₀` is a monic irreducible of degree `d` (§2.1). -/
  h0 : D.1.C.h0 ∈ IrredF3 P.d
  /-- Definition 4.1's hypotheses. -/
  hyp : D.1.C.Hyp
  /-- `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` (Lemma 4.2(2)). -/
  lnbt : ∀ ι, D.1.X.vec ι ∈ D.1.C.LNBt
  /-- the form field of `c̃⁽ι⁾` with the hypotheses of Lemma 5.1(3), whose `I_ch` is `IchV`. -/
  form : ∀ ι, ∃ (F : FormField) (_ : F.Hyp), Matches D.1.C (D.1.X.vec ι) F ∧ CertHyp P F ∧
    IchV D.1.C (D.1.X.vec ι) = F.Ich P.N P.xch ∧ (IchV D.1.C (D.1.X.vec ι)).Nonempty
  /-- Lemma 5.2's hypotheses on side `ι` (`formOf σ ι` exists, `|c_i| ≤ 2M`, `f̃_ι` irreducible
  mod 3). -/
  sqrt : ∀ ι, D.1.SqrtHyp ι

/-! ### Combinators for the matches of Steps 1–2 -/

section Comb

variable {α β : Type}

/-- Time across `c >>= (none ↦ restart | some a ↦ k a)`. -/
theorem tb_bindOpt [Sized α] {c : Comp (Option α)} {k : α → Comp (DOut β)} {e₁ e₂ : ℝ≥0∞}
    {Q : α → Prop} {R : DOut β → Prop} (hfail : R .fail)
    (hc : c.TB e₁ fun o => ∀ a, o = some a → Q a) (hkm : ∀ a, (k a).Meas)
    (hk : ∀ a, Q a → (k a).TB e₂ R) :
    (c >>=ᶜ fun o => match o with
      | none => Comp.pure .fail
      | some a => k a).TB (e₁ + e₂) R := by
  refine hc.bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | a
    · exact Comp.meas_pure _
    · exact hkm a
  · rcases o with _ | a
    · exact (Comp.tb_pure hfail).mono zero_le fun _ h => h
    · exact hk a (ho a rfl)

/-- Space across `c >>= (none ↦ restart | some a ↦ k a)`. -/
theorem sb_bindOpt [Sized α] {c : Comp (Option α)} {k : α → Comp (DOut β)} {s₁ S : ℕ∞}
    {Q : α → Prop} {R : DOut β → Prop} (hfail : R .fail) (h1 : 1 ≤ S)
    (hc : c.SB s₁ fun o => ∀ a, o = some a → Q a) (hS : s₁ ≤ S)
    (hk : ∀ a, Q a → ∃ s₂ : ℕ∞, (Sized.bits (some a) : ℕ∞) + s₂ ≤ S ∧ (k a).SB s₂ R) :
    (c >>=ᶜ fun o => match o with
      | none => Comp.pure .fail
      | some a => k a).SB S R := by
  refine hc.bind hS fun o ho => ?_
  rcases o with _ | a
  · refine ⟨0, ?_, Comp.sb_pure hfail⟩
    show ((1 + 0 : ℕ) : ℕ∞) + 0 ≤ S
    simpa using h1
  · exact hk a (ho a rfl)

/-- Space across `bindDC`: `fail` and `split` stop at no cost. -/
theorem sb_bindDC [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)} {s₁ S : ℕ∞}
    {Q : α → Prop} {R : DOut β → Prop} (hfail : R .fail) (hsplit : ∀ g, R (.split g))
    (hc : c.SB s₁ fun o => (∀ a, o = .ok a → Q a) ∧ Sized.bits o ≤ S) (hS : s₁ ≤ S)
    (hf : ∀ a, Q a → ∃ s₂ : ℕ∞, (Sized.bits (DOut.ok a) : ℕ∞) + s₂ ≤ S ∧ (f a).SB s₂ R) :
    (Comp.bindDC c f).SB S R := by
  unfold Comp.bindDC
  refine hc.bind hS fun o ho => ?_
  rcases o with _ | g | a
  · exact ⟨0, by simpa using ho.2, Comp.sb_pure hfail⟩
  · exact ⟨0, by simpa using ho.2, Comp.sb_pure (hsplit g)⟩
  · exact hf a (ho.1 a rfl)

end Comb

/-! ### Step 1 split into its continuations -/

variable (prim : Primitives) (P : Params)

/-- The two gates of Step 1 and the result. -/
noncomputable def gatesC (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ c₂ : Fin (P.d + 1) → ℤ) :
    Comp (DOut (S1 P)) :=
  Comp.bindDC (gateSideC prim (ctxOf P g h) c₁) fun _ =>
  Comp.bindDC (gateSideC prim (ctxOf P g h) c₂) fun _ =>
    Comp.pure (.ok ((g, h), (c₁, c₂)))

/-- The second Lemma 4.2(2) draw, then the gates. -/
noncomputable def lap2C (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ : Fin (P.d + 1) → ℤ) :
    Comp (DOut (S1 P)) :=
  (ctxOf P g h).lapSampler prim >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure .fail
    | some c₂ => gatesC prim P g h c₁ c₂

theorem pairC_eq (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) :
    pairC prim P g h = (ctxOf P g h).lapSampler prim >>=ᶜ fun o₁ => match o₁ with
      | none => Comp.pure .fail
      | some c₁ => lap2C prim P g h c₁ := rfl

theorem h0PairC_eq (g : ℕ × ℕ) : h0PairC prim P g = drawH0 prim P >>=ᶜ fun oh => match oh with
    | none => Comp.pure .fail
    | some h => pairC prim P g h := rfl

theorem ok_gatesC (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ c₂ : Fin (P.d + 1) → ℤ) :
    (gatesC prim P g h c₁ c₂).Ok :=
  Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
    Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _

theorem ok_lap2C (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ : Fin (P.d + 1) → ℤ) :
    (lap2C prim P g h c₁).Ok := by
  unfold lap2C
  refine Comp.ok_bind (ok_lapSampler prim _) fun o₂ => ?_
  rcases o₂ with _ | c₂
  · exact Comp.ok_pure _
  · exact ok_gatesC prim P g h c₁ c₂

/-- The decision `gateRes` continues (`ok`) only when both gcds are `1` (`g, g′ ∣ N`, `N ≥ 1`). -/
theorem gateRes_ok {N g g' : ℕ} {a : Bool} (h : gateRes N g g' = .ok a) (hg : g ∣ N)
    (hg' : g' ∣ N) (hN : 1 ≤ N) : g = 1 ∧ g' = 1 := by
  unfold gateRes at h
  have h1 := Nat.pos_of_dvd_of_pos hg hN
  have h2 := Nat.pos_of_dvd_of_pos hg' hN
  have h3 := Nat.le_of_dvd hN hg
  have h4 := Nat.le_of_dvd hN hg'
  split_ifs at h with c1 c2 c3
  refine ⟨?_, ?_⟩ <;> omega

end PhaseC

end IntegerFactorization
