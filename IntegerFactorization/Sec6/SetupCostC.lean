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
`D`, the sizes of everything stored, `h₀` a monic irreducible of degree `d` (the support of the
§2.1 sampler `irredF3`), the passed gates, the characters' membership in `I_ch`, and the bounds
on `R_tot`, `M_cap` and the bits of `D`); `SetupOK P D` adds the facts that hold **almost
surely** (the laws of the draws: `(g₀, g₁) ∈ G_box`, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`, and what follows:
Definition 4.1's hypotheses, the form fields of Lemma 5.1(3), Lemma 5.2's hypotheses).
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
  /-- `h₀` is a monic irreducible of degree `d` (§2.1: the sampler `irredF3` returns only such
  polynomials, on every coin sequence). -/
  h0 : D.1.C.h0 ∈ IrredF3 P.d
  /-- `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` (Lemma 4.2(2), PDF pp. 29–30: every proposal `c̃ = c̃₀ + B_lat k` lies in
  `L̃_N`, and the accepted ones lie in the box `B_R`, every radius `R_i ≤ W`). -/
  c_mem : ∀ ι, D.1.X.vec ι ∈ D.1.C.LNBt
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
  /-- Definition 4.1's hypotheses. -/
  hyp : D.1.C.Hyp
  /-- the form field of `c̃⁽ι⁾` with the hypotheses of Lemma 5.1(3), whose `I_ch` is `IchV`. -/
  form : ∀ ι, ∃ (F : FormField) (_ : F.Hyp), Matches D.1.C (D.1.X.vec ι) F ∧ CertHyp P F ∧
    IchV D.1.C (D.1.X.vec ι) = F.Ich P.N P.xch ∧ (IchV D.1.C (D.1.X.vec ι)).Nonempty
  /-- Lemma 5.2's hypotheses on side `ι` (`formOf σ ι` exists, `|c_i| ≤ 2M`, `f̃_ι` irreducible
  mod 3). -/
  sqrt : ∀ ι, D.1.SqrtHyp ι

/-! ### Combinators for the matches of Steps 1–2 -/

section Comb

variable {α β : Type}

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
noncomputable def lap2C [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3))
    (c₁ : Fin (P.d + 1) → ℤ) :
    Comp (DOut (S1 P)) :=
  (ctxOf P g h).lapSampler prim >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure .fail
    | some c₂ => gatesC prim P g h c₁ c₂

theorem pairC_eq [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) :
    pairC prim P g h = (ctxOf P g h).lapSampler prim >>=ᶜ fun o₁ => match o₁ with
      | none => Comp.pure .fail
      | some c₁ => lap2C prim P g h c₁ := rfl

theorem h0PairC_eq [StatedStepCosts prim.C]
    (g : ℕ × ℕ) : h0PairC prim P g = drawH0 prim P >>=ᶜ fun oh => match oh with
    | none => Comp.pure .fail
    | some h => pairC prim P g h := rfl

theorem ok_gatesC (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) (c₁ c₂ : Fin (P.d + 1) → ℤ) :
    (gatesC prim P g h c₁ c₂).Ok :=
  Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
    Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _

theorem ok_lap2C [StatedStepCosts prim.C] (g : ℕ × ℕ) (h : Polynomial (ZMod 3))
    (c₁ : Fin (P.d + 1) → ℤ) :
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

/-! ### Additive space budgets

`SB.bind` charges the value held while the continuation runs; with the budget written as
`s₁ + (b + s₂)` (first part, held value, continuation) the three parts are proved separately. -/

section Budget

variable {α β : Type}

theorem sb_bind_add [Sized α] {c : Comp α} {f : α → Comp β} {s₁ b s₂ : ℕ∞} {Q : α → Prop}
    {R : β → Prop} (hc : c.SB s₁ Q) (hf : ∀ x, Q x → (Sized.bits x : ℕ∞) ≤ b ∧ (f x).SB s₂ R) :
    (c >>=ᶜ f).SB (s₁ + (b + s₂)) R :=
  hc.bind le_self_add fun x hx =>
    ⟨s₂, (add_le_add_left (hf x hx).1 s₂).trans le_add_self, (hf x hx).2⟩

theorem sb_dc_add [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)} {s₁ b s₂ : ℕ∞}
    {Q : α → Prop} {R : DOut β → Prop} (hfail : R .fail)
    (hc : c.SB s₁ fun o => (∀ a, o = .ok a → Q a) ∧ (∀ g, o = .split g → R (.split g)) ∧
      (Sized.bits o : ℕ∞) ≤ b)
    (hf : ∀ a, Q a → (f a).SB s₂ R) : (Comp.bindDC c f).SB (s₁ + (b + s₂)) R := by
  unfold Comp.bindDC
  refine sb_bind_add hc fun o ho => ⟨ho.2.2, ?_⟩
  rcases o with _ | g | a
  · exact (Comp.sb_pure hfail).mono zero_le fun _ h => h
  · exact (Comp.sb_pure (ho.2.1 g rfl)).mono zero_le fun _ h => h
  · exact hf a (ho.1 a rfl)

end Budget

/-! ### The parameter facts used by Steps 1–2 -/

/-- The outputs of the `G_box` draw on every coin sequence (`allOut_gboxDraw`). -/
def GQ (g : ℕ × ℕ) : Prop :=
  P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ g.1 ≤ 2 * P.G ∧ g.2 ≤ 2 * P.G ∧ Nat.Coprime g.1 g.2 ∧
    Nat.Coprime (g.1 * g.2) (3 * P.N)

/-- What Steps 1–2 use about the parameters, for large `N`. -/
structure SetupFacts : Prop where
  spec : P.Spec
  large : LargeN P.N
  rad : Params.RadiusParams P
  GN : 2 * P.G ≤ P.N
  Wm : P.Wm ≤ P.W
  WM : 9 * P.W + 4 ≤ P.M
  MN : 2 * P.M ≤ P.N
  dL : P.d + 2 ≤ lg P.N
  d3 : 3 ≤ P.d
  chS : ∀ (C : PolyCtx) (c : C.Vec), C.P = P → (∀ i, |C.coeff c i| ≤ 2 * (P.M : ℤ)) →
    (charsC prim P (C.ftil c)).SB (⌊L13 P.N 4⌋₊ : ℕ∞)
      (fun o => ∀ t, o = some t → ∀ j, t j ∈ Phase.IchV C c)
  chT : (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (C : PolyCtx) (c : C.Vec), C.P = P → C.Hyp →
    c ∈ C.LNBt → Int.gcd (C.cd c) C.N = 1 →
    (charsC prim P (C.ftil c)).TB (ENNReal.ofReal (L13 P.N 7 / 2)) (fun _ => True)
  form : (∀ p, p.Prime → p ∣ P.N → P.B < p) → FormStmt P
  bnd : ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ c ∈ C.LNBt, ∀ i, |C.coeff c i| ≤ 2 * (P.M : ℤ)

variable {prim P}

open LapCost in
/-- **Step 1's gate on one side, deterministic cost** (`detB_gateSideC`) on every output of the
draws: `g₀, g₁ ≤ N` (`g_i ≤ 2G ≤ N`), `gcd(g₁, N) = 1`, `|c_i| ≤ 2M ≤ N`. -/
theorem detB_gate (hF : SetupFacts prim P) {g : ℕ × ℕ} (hg : GQ P g)
    (h : Polynomial (ZMod 3)) {c : Fin (P.d + 1) → ℤ} (hc : ∀ i, |c i| ≤ (P.Wm : ℤ)) :
    Comp.DetB (gateSideC prim (ctxOf P g h) c)
      (gateRes P.N (Int.gcd ((ctxOf P g h).cd c) P.N) (Int.gcd (gateVal (ctxOf P g h) c) P.N))
      (gateT prim.C P.d (lg P.N)) (gateS prim.C P.d (lg P.N)) := by
  obtain ⟨-, -, hg1, hg2, -, hcop⟩ := hg
  have hGN := hF.GN
  have hN2 : 2 ≤ P.N := by have := hF.spec.four_le_N; omega
  have hcopN : Nat.Coprime g.2 P.N := Nat.Coprime.coprime_mul_left
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop)
  have hWM := hF.WM
  have hMN := hF.MN
  have hWm := hF.Wm
  refine detB_gateSideC prim (ctxOf P g h) c hN2 (lt_two_pow_lg _) (one_le_lg _) hF.dL
    (show g.1 ≤ P.N by omega) (show g.2 ≤ P.N by omega) hcopN (fun i => ?_)
    (fun i => (hc i).trans (by exact_mod_cast (show P.Wm ≤ P.N by omega)))
    (fun i => show (h.coeff i).val < 3 from ZMod.val_lt _)
    (show P.M + 3 * P.W + 1 ≤ P.N by omega)
  have hW : (P.Wm : ℤ) ≤ P.W + 1 := by exact_mod_cast hF.Wm.trans (Nat.le_succ _)
  have hb := PolyCtx.coeff_le_of (C := ctxOf P g h) (c := c)
    (fun i => show (h.coeff i).val < 3 from ZMod.val_lt _)
    (fun i => (hc i).trans hW) hF.WM i
  have : (2 * P.M : ℤ) ≤ P.N := by exact_mod_cast hF.MN
  exact hb.trans this

/-! ### Sizes of the values held in Steps 1–2 -/

open LapCost in
theorem bits_vec_le {n E : ℕ} {c : Fin n → ℤ} (h : ∀ i, (c i).natAbs < 2 ^ E) :
    Sized.bits c ≤ n * (E + 1) := by
  show ∑ i, Sized.bits (c i) ≤ n * (E + 1)
  calc ∑ i, Sized.bits (c i) ≤ ∑ _i : Fin n, (E + 1) :=
        Finset.sum_le_sum fun i _ => bits_int_le (h i)
    _ = n * (E + 1) := by simp

/-- The decision of a gate splits only at one of its two gcds. -/
theorem gateRes_split {N g g' x : ℕ} (h : gateRes N g g' = .split x) : x = g ∨ x = g' := by
  unfold gateRes at h
  split_ifs at h <;> cases h <;> simp

open LapCost in
/-- A gate's decision on divisors of `N` has at most `lg N + 2` bits. -/
theorem bits_gateRes_le {N g g' : ℕ} (hN : 1 ≤ N) (hg : g ∣ N) (hg' : g' ∣ N) :
    Sized.bits (gateRes N g g') ≤ lg N + 2 := by
  have hNl := lt_two_pow_lg N
  have h1 := one_le_lg N
  unfold gateRes
  split_ifs
  · show 1 + Sized.bits g ≤ _
    have := bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd hN hg) hNl); omega
  · show 1 + Sized.bits g' ≤ _
    have := bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd hN hg') hNl); omega
  · show 1 ≤ _; omega
  · show 1 + 1 ≤ _; omega

variable (prim P)

/-- The every-coin-sequence facts of a Step 1 output `((g₀, g₁), h₀, c̃⁽¹⁾, c̃⁽²⁾)`: the `G_box`
draw's range and coprimality, the size of `h₀` and `h₀ ∈ IrredF3 d` (the support clause of
`irredF3`), `‖c̃⁽ι⁾‖_∞ ≤ W_max`, the passed gates, and `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`. -/
def Q1 (s : S1 P) : Prop :=
  GQ P s.1.1 ∧ (Sized.bits s.1.2 ≤ prim.C * P.d ^ 2 ∧ s.1.2 ∈ IrredF3 P.d) ∧
    (∀ i, |s.2.1 i| ≤ (P.Wm : ℤ)) ∧
    (∀ i, |s.2.2 i| ≤ (P.Wm : ℤ)) ∧
    Int.gcd ((ctxOf P s.1.1 s.1.2).cd s.2.1) P.N = 1 ∧
    Int.gcd (gateVal (ctxOf P s.1.1 s.1.2) s.2.1) P.N = 1 ∧
    Int.gcd ((ctxOf P s.1.1 s.1.2).cd s.2.2) P.N = 1 ∧
    Int.gcd (gateVal (ctxOf P s.1.1 s.1.2) s.2.2) P.N = 1 ∧
    s.2.1 ∈ (ctxOf P s.1.1 s.1.2).LNBt ∧ s.2.2 ∈ (ctxOf P s.1.1 s.1.2).LNBt

/-- The bits of a Step 1 outcome. -/
def b1 (K d L : ℕ) : ℕ := 1 + ((2 * L + 2) + K * d ^ 2) + 2 * ((d + 1) * (L + 1)) + (L + 2)

/-- The predicate of Step 1's outcomes on every coin sequence. -/
def R1 (o : DOut (S1 P)) : Prop :=
  (∀ a, o = .ok a → Q1 prim P a) ∧ Sized.bits o ≤ b1 prim.C P.d (lg P.N)

variable {prim P}

theorem r1_fail : R1 prim P .fail :=
  ⟨fun a ha => (by cases ha), by show 1 ≤ b1 _ _ _; unfold b1; omega⟩

theorem sizes_of (hF : SetupFacts prim P) : P.Wm < 2 ^ lg P.N ∧ 2 ≤ P.N := by
  have h1 := hF.Wm
  have h2 := hF.WM
  have h3 := hF.MN
  have h4 := LapCost.lt_two_pow_lg P.N
  have h5 := hF.spec.four_le_N
  constructor <;> omega

theorem natAbs_lt_of_Wm (hF : SetupFacts prim P) {c : Fin (P.d + 1) → ℤ}
    (hc : ∀ i, |c i| ≤ (P.Wm : ℤ)) (i : Fin (P.d + 1)) : (c i).natAbs < 2 ^ lg P.N := by
  have := (sizes_of hF).1
  have h := hc i
  rw [abs_le] at h
  omega

open LapCost in
/-- **The gates and the result of Step 1, space.** -/
theorem sb_gatesC (hF : SetupFacts prim P) {g : ℕ × ℕ} (hg : GQ P g)
    {h : Polynomial (ZMod 3)} (hh : Sized.bits h ≤ prim.C * P.d ^ 2 ∧ h ∈ IrredF3 P.d)
    {c₁ c₂ : Fin (P.d + 1) → ℤ} (hc₁ : ∀ i, |c₁ i| ≤ (P.Wm : ℤ))
    (hc₂ : ∀ i, |c₂ i| ≤ (P.Wm : ℤ)) (hl₁ : c₁ ∈ (ctxOf P g h).LNBt)
    (hl₂ : c₂ ∈ (ctxOf P g h).LNBt) :
    (gatesC prim P g h c₁ c₂).SB ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) + 0)))) (R1 prim P) := by
  have hN1 : 1 ≤ P.N := by have := (sizes_of hF).2; omega
  have hgate : ∀ c : Fin (P.d + 1) → ℤ, (∀ i, |c i| ≤ (P.Wm : ℤ)) →
      (gateSideC prim (ctxOf P g h) c).SB (gateS prim.C P.d (lg P.N) : ℕ∞) fun o =>
        (∀ a, o = .ok a → Int.gcd ((ctxOf P g h).cd c) P.N = 1 ∧
          Int.gcd (gateVal (ctxOf P g h) c) P.N = 1) ∧
        (∀ x, o = .split x → R1 prim P (.split x)) ∧ (Sized.bits o : ℕ∞) ≤ (lg P.N + 2 : ℕ) := by
    intro c hc
    refine (detB_gate hF hg h hc).sb.mono le_rfl fun o ho => ?_
    subst ho
    have hd1 := Int.ofNat_dvd.1 (Int.gcd_dvd_right ((ctxOf P g h).cd c) P.N)
    have hd2 := Int.ofNat_dvd.1 (Int.gcd_dvd_right (gateVal (ctxOf P g h) c) P.N)
    refine ⟨fun a ha => gateRes_ok ha hd1 hd2 hN1, fun x hx => ⟨fun a ha => (by cases ha), ?_⟩,
      by exact_mod_cast bits_gateRes_le hN1 hd1 hd2⟩
    have hxN : x ∣ P.N := by rcases gateRes_split hx with rfl | rfl <;> assumption
    have := bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd hN1 hxN) (lt_two_pow_lg P.N))
    show 1 + Sized.bits x ≤ b1 prim.C P.d (lg P.N)
    unfold b1; omega
  unfold gatesC
  refine sb_dc_add r1_fail (hgate c₁ hc₁) fun _ hr₁ => ?_
  refine sb_dc_add r1_fail (hgate c₂ hc₂) fun _ hr₂ => ?_
  refine Comp.sb_pure ⟨fun a ha => ?_, ?_⟩
  · cases ha
    exact ⟨hg, hh, hc₁, hc₂, hr₁.1, hr₁.2, hr₂.1, hr₂.2, hl₁, hl₂⟩
  · have hb1 := bits_vec_le (natAbs_lt_of_Wm hF hc₁)
    have hb2 := bits_vec_le (natAbs_lt_of_Wm hF hc₂)
    have hN := lt_two_pow_lg P.N
    have hg1 := bits_nat_le (show g.1 < 2 ^ lg P.N by have := hg.2.2.1; have := hF.GN; omega)
    have hg2 := bits_nat_le (show g.2 < 2 ^ lg P.N by have := hg.2.2.2.1; have := hF.GN; omega)
    show 1 + ((Sized.bits g.1 + Sized.bits g.2 + Sized.bits h) +
      (Sized.bits c₁ + Sized.bits c₂)) ≤ b1 prim.C P.d (lg P.N)
    unfold b1; omega

/-- The Lemma 4.2(2) facts of Step 1's context on every output of the `G_box` draw. -/
theorem lapFacts_ctx (hF : SetupFacts prim P) {g : ℕ × ℕ} (hg : GQ P g)
    (h : Polynomial (ZMod 3)) : (ctxOf P g h).LapFacts :=
  PolyCtx.lapFacts_of hF.spec hF.large (show g.1 ≤ P.N by have := hF.GN; have := hg.2.2.1; omega)
    (show g.2 ≤ P.N by have := hF.GN; have := hg.2.2.2.1; omega)
    (fun i => show (h.coeff i).val < 3 from ZMod.val_lt _) hF.rad

/-- The space of one Lemma 4.2(2) draw. -/
def lapS (K L : ℕ) : ℕ := 2 ^ 20 * (K + 1) ^ 2 * L ^ (K + 8)

/-- The bits of a Lemma 4.2(2) draw's outcome. -/
def lapB (d L : ℕ) : ℕ := 1 + (d + 1) * (L + 1)

/-- The every-coin-sequence outputs of the `G_box` draw lie in `G_box`. -/
theorem gbox_of_GQ {g : ℕ × ℕ} (hg : GQ P g) : g ∈ P.Gbox := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  unfold Params.Gbox
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨h1, h3⟩, h2, h4⟩, h5, h6⟩

/-- One Lemma 4.2(2) draw on every coin sequence: space, the bound `‖c̃‖_∞ ≤ W_max`, the bits
of the outcome, and `c̃ ∈ L̃_N ∩ B̃` (`allOut_lapSampler_LNBt`; Definition 4.1's hypotheses from
the `G_box` and `irredF3` draws, `hyp_ctxOf`). -/
theorem sb_lap [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {g : ℕ × ℕ} (hg : GQ P g)
    {h : Polynomial (ZMod 3)} (hh : h ∈ IrredF3 P.d) :
    ((ctxOf P g h).lapSampler prim).SB (lapS prim.C (lg P.N) : ℕ) fun o =>
      (∀ c, o = some c → ∀ i, |c i| ≤ (P.Wm : ℤ)) ∧
        (Sized.bits o : ℕ∞) ≤ (lapB P.d (lg P.N) : ℕ) ∧
        ∀ c, o = some c → c ∈ (ctxOf P g h).LNBt := by
  have hl := PolyCtx.allOut_lapSampler_LNBt prim (C := ctxOf P g h) hF.spec hF.large
    (hyp_ctxOf P hB (gbox_of_GQ hg) hh) hF.Wm
  refine ((PolyCtx.sb_lapSampler prim (lapFacts_ctx hF hg h)).and_allOut hl).mono le_rfl
    fun o ho => ⟨ho.1, ?_, ho.2⟩
  norm_cast
  rcases o with _ | c
  · show 1 ≤ lapB _ _; unfold lapB; omega
  · show 1 + Sized.bits c ≤ 1 + (P.d + 1) * (lg P.N + 1)
    exact Nat.add_le_add_left (bits_vec_le (natAbs_lt_of_Wm hF (ho.1 c rfl))) 1

/-- The second draw and the gates, space. -/
theorem sb_lap2C [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {g : ℕ × ℕ} (hg : GQ P g)
    {h : Polynomial (ZMod 3)} (hh : Sized.bits h ≤ prim.C * P.d ^ 2 ∧ h ∈ IrredF3 P.d)
    {c₁ : Fin (P.d + 1) → ℤ} (hc₁ : ∀ i, |c₁ i| ≤ (P.Wm : ℤ)) (hl₁ : c₁ ∈ (ctxOf P g h).LNBt) :
    (lap2C prim P g h c₁).SB ((lapS prim.C (lg P.N) : ℕ) + ((lapB P.d (lg P.N) : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) + 0)))))) (R1 prim P) := by
  unfold lap2C
  refine sb_bind_add (sb_lap hF hB hg hh.2) fun o ho => ⟨ho.2.1, ?_⟩
  rcases o with _ | c₂
  · exact (Comp.sb_pure r1_fail).mono zero_le fun _ h => h
  · exact sb_gatesC hF hg hh hc₁ (ho.1 c₂ rfl) hl₁ (ho.2.2 c₂ rfl)

/-- The two draws and the gates, space. -/
theorem sb_pairC [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {g : ℕ × ℕ} (hg : GQ P g)
    {h : Polynomial (ZMod 3)} (hh : Sized.bits h ≤ prim.C * P.d ^ 2 ∧ h ∈ IrredF3 P.d) :
    (pairC prim P g h).SB ((lapS prim.C (lg P.N) : ℕ) + ((lapB P.d (lg P.N) : ℕ) +
      ((lapS prim.C (lg P.N) : ℕ) + ((lapB P.d (lg P.N) : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) + 0)))))))) (R1 prim P) := by
  rw [pairC_eq]
  refine sb_bind_add (sb_lap hF hB hg hh.2) fun o ho => ⟨ho.2.1, ?_⟩
  rcases o with _ | c₁
  · exact (Comp.sb_pure r1_fail).mono zero_le fun _ h => h
  · exact sb_lap2C hF hB hg hh (ho.1 c₁ rfl) (ho.2.2 c₁ rfl)

/-- The space of Step 1 (with the values held). -/
def sp1 (K d L : ℕ) : ℕ :=
  20 * (K + 1) * (L + 1) + ((2 * L + 3) + (K * d ^ 2 + ((1 + K * d ^ 2) + (lapS K L + (lapB d L +
    (lapS K L + (lapB d L + (gateS K d L + ((L + 2) + (gateS K d L + ((L + 2) + 0)))))))))))

open LapCost in
/-- **Step 1, space** (Step 2 of the proof of Theorem 1.1, PDF p. 47: "Step 1 uses
`(ln N)^{O(1)}` space"): on every coin sequence Step 1 returns a value in space `≤ sp1` with an
outcome of `≤ b1` bits whose `ok` values satisfy `Q1`. -/
theorem sb_step1C [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) :
    (step1C prim P).SB (sp1 prim.C P.d (lg P.N) : ℕ) (R1 prim P) := by
  have hL := lt_two_pow_lg P.N
  have hgb : (P.gboxDraw prim).SB ((20 * (prim.C + 1) * (lg P.N + 1) : ℕ) : ℕ∞) fun og =>
      (∀ g, og = some g → GQ P g) ∧ (Sized.bits og : ℕ∞) ≤ (2 * lg P.N + 3 : ℕ) := by
    refine (Params.sb_gboxDraw prim P hF.GN).mono le_rfl fun og ho => ⟨ho, ?_⟩
    norm_cast
    rcases og with _ | g
    · show 1 ≤ _; omega
    · obtain ⟨-, -, h1, h2, -⟩ := ho g rfl
      have b1' := bits_nat_le (show g.1 < 2 ^ lg P.N by have := hF.GN; omega)
      have b2' := bits_nat_le (show g.2 < 2 ^ lg P.N by have := hF.GN; omega)
      show 1 + (Sized.bits g.1 + Sized.bits g.2) ≤ _
      omega
  have hh0 : (drawH0 prim P).SB ((prim.C * P.d ^ 2 : ℕ) : ℕ∞) fun oh =>
      (∀ h, oh = some h → Sized.bits h ≤ prim.C * P.d ^ 2 ∧ h ∈ IrredF3 P.d) ∧
        (Sized.bits oh : ℕ∞) ≤ (1 + prim.C * P.d ^ 2 : ℕ) := by
    refine (sb_drawH0 prim P).mono le_rfl fun oh ho => ⟨ho, ?_⟩
    norm_cast
    rcases oh with _ | h
    · show 1 ≤ _; omega
    · have := (ho h rfl).1
      show 1 + Sized.bits h ≤ _
      omega
  refine Comp.SB.mono (s := ((20 * (prim.C + 1) * (lg P.N + 1) : ℕ) : ℕ∞) +
    (((2 * lg P.N + 3 : ℕ) : ℕ∞) + (((prim.C * P.d ^ 2 : ℕ) : ℕ∞) +
    (((1 + prim.C * P.d ^ 2 : ℕ) : ℕ∞) + ((lapS prim.C (lg P.N) : ℕ) + ((lapB P.d (lg P.N) : ℕ) +
      ((lapS prim.C (lg P.N) : ℕ) + ((lapB P.d (lg P.N) : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) +
      ((gateS prim.C P.d (lg P.N) : ℕ) + ((lg P.N + 2 : ℕ) + 0)))))))))))) ?_
    (le_of_eq (by unfold sp1; push_cast; rfl)) fun _ h => h
  rw [step1C_eq]
  refine sb_bind_add hgb fun og hog => ⟨hog.2, ?_⟩
  rcases og with _ | g
  · exact (Comp.sb_pure r1_fail).mono zero_le fun _ h => h
  have hg := hog.1 g rfl
  show (h0PairC prim P g).SB _ _
  rw [h0PairC_eq]
  refine sb_bind_add hh0 fun oh hoh => ⟨hoh.2, ?_⟩
  rcases oh with _ | h
  · exact (Comp.sb_pure r1_fail).mono zero_le fun _ h => h
  exact sb_pairC hF hB hg (hoh.1 h rfl)

/-! ### Step 2 on every coin sequence -/

theorem length_primesB_le (P : Params) : (primesB (P := P)).length ≤ P.B + 1 := by
  unfold primesB
  rw [Finset.length_sort]
  exact (Finset.card_filter_le _ _).trans (by simp)

open LapCost in
theorem bits_primesB_le (P : Params) {L : ℕ} (hBL : P.B < 2 ^ L) :
    Sized.bits (primesB (P := P)) ≤ (P.B + 1) * (L + 1) + 1 := by
  refine (bits_list_le (b := L + 1) fun p hp => bits_nat_le ?_).trans ?_
  · unfold primesB at hp
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_range] at hp
    omega
  · have := length_primesB_le P
    have := Nat.mul_le_mul_right (L + 1) this
    omega

open LapCost Classical in
theorem bits_fbV_le (C : PolyCtx) (c : C.Vec) {L : ℕ} (hBL : C.P.B < 2 ^ L) :
    Sized.bits (fbV C c) ≤ C.d * (C.P.B + 1) * (2 * (L + 1)) + 1 := by
  refine (bits_list_le (b := 2 * (L + 1)) fun ps hps => ?_).trans ?_
  · unfold fbV at hps
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at hps
    have h1 := bits_nat_le (a := ps.1) (E := L) (by omega)
    have h2 := bits_nat_le (a := ps.2) (E := L) (by omega)
    show Sized.bits ps.1 + Sized.bits ps.2 ≤ _
    omega
  · have h1 := length_fbV_le C c (ftil_monic C c) (ftil_natDegree C c)
    have h2 := Nat.mul_le_mul_left C.d (length_primesB_le C.P)
    have := Nat.mul_le_mul_right (2 * (L + 1)) (h1.trans h2)
    omega

/-- The bits of the enumerated lists. -/
def BE (d B L : ℕ) : ℕ := (B + 1) * (L + 1) + 1 + 2 * (d * (B + 1) * (2 * (L + 1)) + 1)

/-- A uniform bound on `R_tot = 3 + π(B) + |F₁(B)| + |F₂(B)| + 2L_ch + 3`. -/
noncomputable def Ru (P : Params) : ℕ := (P.B + 1) + 2 * (P.d * (P.B + 1)) + 2 * Lch P + 6

/-- A uniform bound on the operands of `capsC`. -/
noncomputable def Xu (P : Params) : ℕ := Ru P * (P.Mcf + 1)

/-- The bits of a character sampler's outcome. -/
noncomputable def bch (P : Params) : ℕ := 1 + Lch P * (2 * P.Kch + 3)

/-- The space of `capsC`. -/
noncomputable def capS (K : ℕ) (P : Params) : ℕ := 20 * (lg (Xu P) + 1 + 1) * (K + 1)

/-- The bits of `(R_tot, M_cap)`. -/
noncomputable def rmB (P : Params) : ℕ := 2 * (lg (Xu P) + 1)

/-- The space of Step 2 (with the values held). -/
noncomputable def sp2 (K : ℕ) (P : Params) : ℕ :=
  K * P.d * P.B * lg P.N + (BE P.d P.B (lg P.N) + (⌊L13 P.N 4⌋₊ + (bch P + (⌊L13 P.N 4⌋₊ +
    (bch P + (capS K P + (rmB P + 0)))))))

/-- The bits of the data Steps 1–2 store (with the coefficient vectors `c⁽ι⁾` and the lower
coefficients of `f̃_ι`, `Setup.storedBits`). -/
noncomputable def bitsU (P : Params) : ℕ :=
  2 * (lg P.N + 1) + (3 * P.d + 1) + 2 * ((P.d + 1) * (lg P.N + 1)) +
    2 * (Lch P * (2 * P.Kch + 3)) + (rmB P + BE P.d P.B (lg P.N)) +
    (2 * ((P.d + 1) * (lg P.N + 1) + 1) + 2 * (P.d * (lg P.N * P.d + 2) + 1))

open LapCost in
theorem bits_chars_le (C : PolyCtx) (c : C.Vec) {t : Fin (Lch P) → ℕ × ℕ}
    (ht : ∀ j, t j ∈ Phase.IchV C c) (hCP : C.P = P) :
    Sized.bits t ≤ Lch P * (2 * P.Kch + 3) := by
  show ∑ j, Sized.bits (t j) ≤ _
  calc ∑ j, Sized.bits (t j) ≤ ∑ _j : Fin (Lch P), (2 * P.Kch + 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := ht j
        unfold Phase.IchV at h
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at h
        have hx : C.P.xch = 2 ^ P.Kch := by rw [hCP]; rfl
        have h1 := bits_nat_le (a := (t j).1) (E := P.Kch + 1)
          (by rw [pow_succ]; have := Nat.two_pow_pos P.Kch; omega)
        have h2 := bits_nat_le (a := (t j).2) (E := P.Kch) (by omega)
        show Sized.bits (t j).1 + Sized.bits (t j).2 ≤ _
        omega
    _ = Lch P * (2 * P.Kch + 3) := by simp

/-- The expected time of one Lemma 4.2(2) draw. -/
def lapT (K L : ℕ) : ℕ := 2 ^ 20 * (K + 1) ^ 3 * L ^ (K + 14)

/-- The time of `capsC`, uniformly. -/
noncomputable def capT (K : ℕ) (P : Params) : ℕ := 7 * (K * (lg (Xu P) + 1) ^ 2)

variable (prim P) in
/-- The numerical facts of Steps 1–2 (PDF pp. 47–49), for large `N`. -/
structure SetupNums : Prop where
  /-- `R_tot ≤ L_N(1/3, 18.1)` (PDF p. 47). -/
  nR : (Ru P : ℝ) ≤ L13 P.N 18.1
  /-- `M_cap ≤ L_N(1/3, 21.15)` (PDF p. 49). -/
  nM : (Ru P : ℝ) * P.Mcf ≤ L13 P.N 21.15
  /-- the stored data has `≤ L_N(1/3, 18.2)` bits. -/
  nbits : (bitsU P : ℝ) ≤ L13 P.N 18.2
  /-- Steps 1–2 use `≤ L_N(1/3, 19)` space (PDF p. 47). -/
  nsp : sp1 prim.C P.d (lg P.N) + (b1 prim.C P.d (lg P.N) + sp2 prim.C P) ≤ ⌈L13 P.N 19⌉₊
  /-- Steps 1–2 take `≤ L_N(1/3, 37)` expected time (PDF p. 48). -/
  ntime : ((110000 * prim.C * lg P.N ^ 4 + prim.C * P.d ^ 5 + 2 * lapT prim.C (lg P.N) +
    2 * gateT prim.C P.d (lg P.N) + prim.C * P.d * P.B ^ 2 * lg P.N ^ 2 + capT prim.C P : ℕ) : ℝ) +
    L13 P.N 7 ≤ L13 P.N 37

theorem coeff_le_Q1 (hF : SetupFacts prim P) {g : ℕ × ℕ} {h : Polynomial (ZMod 3)}
    {c : Fin (P.d + 1) → ℤ} (hc : ∀ i, |c i| ≤ (P.Wm : ℤ)) :
    ∀ i, |(ctxOf P g h).coeff c i| ≤ 2 * (P.M : ℤ) := by
  have hW : (P.Wm : ℤ) ≤ P.W + 1 := by exact_mod_cast hF.Wm.trans (Nat.le_succ _)
  exact PolyCtx.coeff_le_of (C := ctxOf P g h) (c := c)
    (fun i => show (h.coeff i).val < 3 from ZMod.val_lt _) (fun i => (hc i).trans hW) hF.WM

theorem Ru_ge (P : Params) (C : PolyCtx) (hCP : C.P = P) (c₁ c₂ : C.Vec) :
    (primesB (P := P)).length + (fbV C c₁).length + (fbV C c₂).length + 2 * Lch P + 6 ≤ Ru P := by
  subst hCP
  have h1 : (fbV C c₁).length ≤ C.P.d * (primesB (P := C.P)).length :=
    length_fbV_le C c₁ (ftil_monic C c₁) (ftil_natDegree C c₁)
  have h2 : (fbV C c₂).length ≤ C.P.d * (primesB (P := C.P)).length :=
    length_fbV_le C c₂ (ftil_monic C c₂) (ftil_natDegree C c₂)
  have h3 := length_primesB_le C.P
  have h4 := Nat.mul_le_mul_left C.P.d h3
  unfold Ru
  omega

theorem bits_nat_le_lg (n : ℕ) : Sized.bits n ≤ lg n + 1 := by
  show n.size + 1 ≤ max 1 n.size + 1
  omega

open LapCost in
/-- **What Steps 1–2 store, on every coin sequence** (`SetupOKAll`) from the facts of the draws
and the parameter facts. -/
theorem setupOKAll_of (hF : SetupFacts prim P) (hN : SetupNums prim P) {g : ℕ × ℕ}
    {h : Polynomial (ZMod 3)} {c₁ c₂ : Fin (P.d + 1) → ℤ}
    (hs : Q1 prim P ((g, h), (c₁, c₂))) {ch₁ ch₂ : Fin (Lch P) → ℕ × ℕ}
    (hch₁ : ∀ j, ch₁ j ∈ Phase.IchV (ctxOf P g h) c₁)
    (hch₂ : ∀ j, ch₂ j ∈ Phase.IchV (ctxOf P g h) c₂) :
    SetupOKAll P (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩,
      (((3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
          (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3 : ℕ),
        (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
          (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3) * P.Mcf),
       (primesB (P := P), fbV (ctxOf P g h) c₁, fbV (ctxOf P g h) c₂))) := by
  obtain ⟨hg, hhb, hc₁, hc₂, e1, e2, e3, e4, hl₁, hl₂⟩ := hs
  obtain ⟨hG1, hG2, hg1, hg2, hcop, hcop3⟩ := hg
  dsimp only at hG1 hG2 hg1 hg2 hcop hcop3 hhb hc₁ hc₂ e1 e2 e3 e4
  have hGN := hF.GN
  have hRu := Ru_ge P (ctxOf P g h) rfl c₁ c₂
  have hRle : (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3 : ℕ) ≤ Ru P := by omega
  have hRtot : Rtot (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P) =
      3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
        (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3 := rfl
  have hLN := lt_two_pow_lg P.N
  have hBL : P.B < 2 ^ lg P.N := lt_of_le_of_lt (Params.B_le_N hF.spec hF.large) hLN
  refine ⟨⟨g, h, c₁, c₂, ch₁, ch₂, rfl⟩, rfl, rfl,
    ⟨hG1, hG2, show g.1 ≤ P.N by omega, show g.2 ≤ P.N by omega⟩, ⟨hcop, hcop3⟩,
    fun i => show (h.coeff i).val < 3 from ZMod.val_lt _,
    show (ctxOf P g h).h0 ∈ IrredF3 P.d by rw [h0_ctxOf P g hhb.2.1 hhb.2.2.2]; exact hhb.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι
    cases ι
    · exact hl₁
    · exact hl₂
  · intro ι i
    cases ι
    · exact coeff_le_Q1 hF hc₁ i
    · exact coeff_le_Q1 hF hc₂ i
  · intro ι
    cases ι
    · exact ⟨e1, e2⟩
    · exact ⟨e3, e4⟩
  · exact fun j => ⟨hch₁ j, hch₂ j⟩
  · intro ι
    cases ι
    · exact length_fbV_le (ctxOf P g h) c₁ (ftil_monic _ _) (ftil_natDegree _ _)
    · exact length_fbV_le (ctxOf P g h) c₂ (ftil_monic _ _) (ftil_natDegree _ _)
  · rw [hRtot]
    exact le_trans (by exact_mod_cast hRle) hN.nR
  · show ((Rtot (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P) * P.Mcf : ℕ) : ℝ) ≤ _
    rw [hRtot]
    push_cast
    refine le_trans ?_ hN.nM
    gcongr
    exact_mod_cast hRle
  · refine le_trans ?_ hN.nbits
    norm_cast
    have bg1 := bits_nat_le (a := g.1) (E := lg P.N) (by omega)
    have bg2 := bits_nat_le (a := g.2) (E := lg P.N) (by omega)
    have bh : Sized.bits (List.ofFn fun i : Fin P.d => (h.coeff i).val) ≤ P.d * 3 + 1 := by
      refine (bits_list_le (b := 3) fun a ha => ?_).trans (by rw [List.length_ofFn])
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact bits_nat_le (E := 2) (lt_of_lt_of_le (ZMod.val_lt _) (by norm_num))
    have bc1 : Sized.bits c₁ ≤ (P.d + 1) * (lg P.N + 1) := bits_vec_le (natAbs_lt_of_Wm hF hc₁)
    have bc2 : Sized.bits c₂ ≤ (P.d + 1) * (lg P.N + 1) := bits_vec_le (natAbs_lt_of_Wm hF hc₂)
    have hMN : (2 * P.M : ℤ) ≤ P.N := by exact_mod_cast hF.MN
    have hk₁ : ∀ i, |(ctxOf P g h).coeff c₁ i| ≤ (P.N : ℤ) := fun i =>
      (coeff_le_Q1 hF hc₁ i).trans hMN
    have hk₂ : ∀ i, |(ctxOf P g h).coeff c₂ i| ≤ (P.N : ℤ) := fun i =>
      (coeff_le_Q1 hF hc₂ i).trans hMN
    have bk1 : Sized.bits (List.ofFn ((ctxOf P g h).coeff c₁)) ≤ (P.d + 1) * (lg P.N + 1) + 1 :=
      bits_coeffs_le (ctxOf P g h) c₁ fun i => natAbs_lt_of_abs_le (hk₁ i) hLN
    have bk2 : Sized.bits (List.ofFn ((ctxOf P g h).coeff c₂)) ≤ (P.d + 1) * (lg P.N + 1) + 1 :=
      bits_coeffs_le (ctxOf P g h) c₂ fun i => natAbs_lt_of_abs_le (hk₂ i) hLN
    have hd₁ : ((ctxOf P g h).cd c₁).natAbs < 2 ^ lg P.N := by
      unfold PolyCtx.cd; exact natAbs_lt_of_abs_le (hk₁ _) hLN
    have hd₂ : ((ctxOf P g h).cd c₂).natAbs < 2 ^ lg P.N := by
      unfold PolyCtx.cd; exact natAbs_lt_of_abs_le (hk₂ _) hLN
    have bf1' : Sized.bits ((List.range P.d).map ((ctxOf P g h).ftil c₁).coeff) ≤
        P.d * (lg P.N * P.d + 2) + 1 :=
      bits_ftils_le (ctxOf P g h) c₁ hd₁ (cfN_lt (ctxOf P g h) c₁ hLN hk₁)
    have bf2' : Sized.bits ((List.range P.d).map ((ctxOf P g h).ftil c₂).coeff) ≤
        P.d * (lg P.N * P.d + 2) + 1 :=
      bits_ftils_le (ctxOf P g h) c₂ hd₂ (cfN_lt (ctxOf P g h) c₂ hLN hk₂)
    have bt1 := bits_chars_le (P := P) _ _ hch₁ rfl
    have bt2 := bits_chars_le (P := P) _ _ hch₂ rfl
    have hXu : Ru P ≤ Xu P := by unfold Xu; exact Nat.le_mul_of_pos_right _ (by omega)
    have hX2 : Ru P * P.Mcf ≤ Xu P := by unfold Xu; exact Nat.mul_le_mul_left _ (by omega)
    have br1 := (bits_nat_le_lg (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3)).trans
      (Nat.add_le_add_right (lg_mono (hRle.trans hXu)) 1)
    have br2 := (bits_nat_le_lg ((3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3) * P.Mcf)).trans
      (Nat.add_le_add_right (lg_mono ((Nat.mul_le_mul_right _ hRle).trans hX2)) 1)
    have bp := bits_primesB_le P hBL
    have bf1 : Sized.bits (fbV (ctxOf P g h) c₁) ≤ P.d * (P.B + 1) * (2 * (lg P.N + 1)) + 1 :=
      bits_fbV_le _ _ hBL
    have bf2 : Sized.bits (fbV (ctxOf P g h) c₂) ≤ P.d * (P.B + 1) * (2 * (lg P.N + 1)) + 1 :=
      bits_fbV_le _ _ hBL
    show Sized.bits g.1 + Sized.bits g.2 +
      Sized.bits (List.ofFn fun i : Fin P.d => (h.coeff i).val) +
      Sized.bits c₁ + Sized.bits c₂ + Sized.bits ch₁ + Sized.bits ch₂ +
      (Sized.bits (List.ofFn ((ctxOf P g h).coeff c₁)) +
        Sized.bits (List.ofFn ((ctxOf P g h).coeff c₂)) +
        (Sized.bits ((List.range P.d).map ((ctxOf P g h).ftil c₁).coeff) +
          Sized.bits ((List.range P.d).map ((ctxOf P g h).ftil c₂).coeff))) +
      ((Sized.bits (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
        (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3) +
       Sized.bits ((3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
        (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3) * P.Mcf)) +
       (Sized.bits (primesB (P := P)) + (Sized.bits (fbV (ctxOf P g h) c₁) +
        Sized.bits (fbV (ctxOf P g h) c₂)))) ≤ bitsU P
    unfold bitsU BE rmB
    omega

open LapCost in
/-- **Step 2, space** (Step 2 of the proof of Theorem 1.1, PDF p. 47: "Step 2 uses
`O(dB ln N) + L_N(1/3, 4)` space (Lemma 5.1(3))"): on Step 1's outputs, on every coin sequence
Step 2 returns a value in space `≤ sp2` (the enumeration's `C d B lg N`, the lists held, the
character samplers' `L_N(1/3, 4)` and the characters held, `capsC`) and its `ok` outputs satisfy
`SetupOKAll`. -/
theorem sb_step2C [StatedStepCosts prim.C] (hF : SetupFacts prim P) (hN : SetupNums prim P)
    {s : S1 P}
    (hs : Q1 prim P s) :
    (step2C prim P s).SB (sp2 prim.C P : ℕ) fun o => ∀ D, o = .ok D → SetupOKAll P D := by
  obtain ⟨⟨g, h⟩, c₁, c₂⟩ := s
  have hLN := lt_two_pow_lg P.N
  have hBL : P.B < 2 ^ lg P.N := lt_of_le_of_lt (Params.B_le_N hF.spec hF.large) hLN
  have hc₁ := hs.2.2.1
  have hc₂ := hs.2.2.2.1
  have hch : ∀ c : Fin (P.d + 1) → ℤ, (∀ i, |c i| ≤ (P.Wm : ℤ)) →
      (charsC prim P ((ctxOf P g h).ftil c)).SB (⌊L13 P.N 4⌋₊ : ℕ∞) fun o =>
        (∀ t, o = some t → ∀ j, t j ∈ Phase.IchV (ctxOf P g h) c) ∧
          (Sized.bits o : ℕ∞) ≤ (bch P : ℕ) := by
    intro c hc
    refine (hF.chS (ctxOf P g h) c rfl (coeff_le_Q1 hF hc)).mono le_rfl fun o ho => ⟨ho, ?_⟩
    norm_cast
    rcases o with _ | t
    · show 1 ≤ bch P; unfold bch; omega
    · have := bits_chars_le (P := P) _ _ (ho t rfl) rfl
      show 1 + Sized.bits t ≤ bch P
      unfold bch; omega
  refine Comp.SB.mono (s := ((prim.C * P.d * P.B * lg P.N : ℕ) : ℕ∞) +
    (((BE P.d P.B (lg P.N) : ℕ) : ℕ∞) + (((⌊L13 P.N 4⌋₊ : ℕ) : ℕ∞) + (((bch P : ℕ) : ℕ∞) +
    (((⌊L13 P.N 4⌋₊ : ℕ) : ℕ∞) + (((bch P : ℕ) : ℕ∞) + (((capS prim.C P : ℕ) : ℕ∞) +
    (((rmB P : ℕ) : ℕ∞) + 0)))))))) ?_
    (le_of_eq (by unfold sp2; push_cast; rfl)) fun _ h => h
  unfold step2C
  refine sb_bind_add (StatedCost.sb_charge _ _) fun en hen => ⟨?_, ?_⟩
  · subst hen
    have bp := bits_primesB_le P hBL
    have bf1 : Sized.bits (fbV (ctxOf P g h) c₁) ≤ P.d * (P.B + 1) * (2 * (lg P.N + 1)) + 1 :=
      bits_fbV_le _ _ hBL
    have bf2 : Sized.bits (fbV (ctxOf P g h) c₂) ≤ P.d * (P.B + 1) * (2 * (lg P.N + 1)) + 1 :=
      bits_fbV_le _ _ hBL
    norm_cast
    show Sized.bits (primesB (P := P)) + (Sized.bits (fbV (ctxOf P g h) c₁) +
      Sized.bits (fbV (ctxOf P g h) c₂)) ≤ BE P.d P.B (lg P.N)
    unfold BE; omega
  subst hen
  refine sb_bind_add (hch c₁ hc₁) fun o₁ ho₁ => ⟨ho₁.2, ?_⟩
  rcases o₁ with _ | ch₁
  · exact (Comp.sb_pure fun D hD => by cases hD).mono zero_le fun _ h => h
  refine sb_bind_add (hch c₂ hc₂) fun o₂ ho₂ => ⟨ho₂.2, ?_⟩
  rcases o₂ with _ | ch₂
  · exact (Comp.sb_pure fun D hD => by cases hD).mono zero_le fun _ h => h
  have hRu := Ru_ge P (ctxOf P g h) rfl c₁ c₂
  have hX : ((primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 6) * (P.Mcf + 1) ≤ Xu P :=
    Nat.mul_le_mul_right _ hRu
  have hcaps := (detB_capsC prim P (primesB (P := P)).length (fbV (ctxOf P g h) c₁).length
    (fbV (ctxOf P g h) c₂).length).sb
  have hcS : ((20 * (lg (((primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 6) * (P.Mcf + 1)) + 1 + 1) * (prim.C + 1) : ℕ) :
      ℕ∞) ≤ (capS prim.C P : ℕ) := by
    refine Nat.cast_le.2 ?_
    unfold capS
    have := lg_mono hX
    gcongr
  refine sb_bind_add (hcaps.mono hcS fun rm hrm => hrm) fun rm hrm =>
    ⟨?_, Comp.sb_pure fun D hD => ?_⟩
  · subst hrm
    have hXu : Ru P ≤ Xu P := by unfold Xu; exact Nat.le_mul_of_pos_right _ (by omega)
    have hX2 : Ru P * P.Mcf ≤ Xu P := by unfold Xu; exact Nat.mul_le_mul_left _ (by omega)
    have hRle : (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
        (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3 : ℕ) ≤ Ru P := by omega
    have br1 := (bits_nat_le_lg (3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3)).trans
      (Nat.add_le_add_right (lg_mono (hRle.trans hXu)) 1)
    have br2 := (bits_nat_le_lg ((3 + (primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 3) * P.Mcf)).trans
      (Nat.add_le_add_right (lg_mono ((Nat.mul_le_mul_right _ hRle).trans hX2)) 1)
    refine Nat.cast_le.2 ?_
    show Sized.bits (_ : ℕ) + Sized.bits (_ : ℕ) ≤ rmB P
    dsimp only
    unfold rmB; omega
  · subst hrm
    cases hD
    exact setupOKAll_of hF hN hs (ho₁.1 ch₁ rfl) (ho₂.1 ch₂ rfl)

/-- **Steps 1–2, space** (Step 2 of the proof of Theorem 1.1, PDF p. 47: "Step 1 uses
`(ln N)^{O(1)}` space; Step 2 uses `O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space (Lemma
5.1(3))"), given the parameter facts: on every coin sequence, space `≤ L_N(1/3, 19)` and every
`ok` output satisfies `SetupOKAll`. -/
theorem setupC_sb_of [StatedStepCosts prim.C] (hF : SetupFacts prim P) (hN : SetupNums prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) :
    (setupC prim P).SB (⌈L13 P.N 19⌉₊ : ℕ∞) (fun o => ∀ D, o = .ok D → SetupOKAll P D) := by
  unfold setupC
  refine (sb_dc_add (b := (b1 prim.C P.d (lg P.N) : ℕ)) (fun D hD => by cases hD)
    ((sb_step1C hF hB).mono le_rfl fun o ho =>
      ⟨ho.1, fun g _ D hD => (by cases hD), Nat.cast_le.2 ho.2⟩)
    fun s hs => sb_step2C hF hN hs).mono ?_ fun _ h => h
  exact_mod_cast hN.nsp

/-! ### Expected time, with the draws' laws almost surely -/

variable (prim P) in
/-- The almost-sure facts of a Step 1 output (with the every-coin-sequence ones the gates use):
`(g₀, g₁) ∈ G_box`, `h₀ ∈ IrredF3 d`, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`, and `gcd(c_{ι,d}, N) = 1`. -/
def A1 (s : S1 P) : Prop :=
  s.1.1 ∈ P.Gbox ∧ s.1.2 ∈ IrredF3 P.d ∧ s.2.1 ∈ (ctxOf P s.1.1 s.1.2).LNBt ∧
    s.2.2 ∈ (ctxOf P s.1.1 s.1.2).LNBt ∧ GQ P s.1.1 ∧ (∀ i, |s.2.1 i| ≤ (P.Wm : ℤ)) ∧
    (∀ i, |s.2.2 i| ≤ (P.Wm : ℤ)) ∧ Int.gcd ((ctxOf P s.1.1 s.1.2).cd s.2.1) P.N = 1 ∧
    Int.gcd ((ctxOf P s.1.1 s.1.2).cd s.2.2) P.N = 1

/-- **The gates and the result of Step 1, time.** -/
theorem tb_gatesC (hF : SetupFacts prim P) {g : ℕ × ℕ} (hg : GQ P g) (hgb : g ∈ P.Gbox)
    {h : Polynomial (ZMod 3)} (hh : h ∈ IrredF3 P.d) {c₁ c₂ : Fin (P.d + 1) → ℤ}
    (hl₁ : c₁ ∈ (ctxOf P g h).LNBt) (hl₂ : c₂ ∈ (ctxOf P g h).LNBt)
    (hc₁ : ∀ i, |c₁ i| ≤ (P.Wm : ℤ)) (hc₂ : ∀ i, |c₂ i| ≤ (P.Wm : ℤ)) :
    (gatesC prim P g h c₁ c₂).TB (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) +
      (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + 0))
      (fun o => ∀ a, o = .ok a → A1 P a) := by
  have hN1 : 1 ≤ P.N := by have := (sizes_of hF).2; omega
  have hgate : ∀ c : Fin (P.d + 1) → ℤ, (∀ i, |c i| ≤ (P.Wm : ℤ)) →
      (gateSideC prim (ctxOf P g h) c).TB ((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) fun o =>
        ∀ a, o = .ok a → Int.gcd ((ctxOf P g h).cd c) P.N = 1 := by
    intro c hc
    refine ((detB_gate hF hg h hc).tb (ok_gateSideC prim _ _).1).mono le_rfl fun o ho => ?_
    subst ho
    intro a ha
    exact (gateRes_ok ha (Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _))
      (Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)) hN1).1
  unfold gatesC
  refine Comp.TB.bindDC (fun a ha => by cases ha) (fun g' a ha => by cases ha) (hgate c₁ hc₁)
    (fun _ => (Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _).1) fun _ e₁ => ?_
  refine Comp.TB.bindDC (fun a ha => by cases ha) (fun g' a ha => by cases ha) (hgate c₂ hc₂)
    (fun _ => Comp.meas_pure _) fun _ e₂ => ?_
  refine Comp.tb_pure fun a ha => ?_
  cases ha
  exact ⟨hgb, hh, hl₁, hl₂, hg, hc₁, hc₂, e₁, e₂⟩

/-- One Lemma 4.2(2) draw, time, with `c̃ ∈ L̃_N ∩ B̃` and `‖c̃‖_∞ ≤ W_max` on every coin
sequence (`allOut_lapSampler_LNBt`, `allOut_lapSampler`). -/
theorem tb_lap [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {g : ℕ × ℕ} (hgb : g ∈ P.Gbox) {h : Polynomial (ZMod 3)} (hh : h ∈ IrredF3 P.d) :
    ((ctxOf P g h).lapSampler prim).TB ((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) fun o =>
      ∀ c, o = some c → c ∈ (ctxOf P g h).LNBt ∧ ∀ i, |c i| ≤ (P.Wm : ℤ) :=
  ((PolyCtx.tb_lapSampler prim (C := ctxOf P g h) hF.spec hF.large (hyp_ctxOf P hB hgb hh)
    hF.rad).and_aeOut (Comp.aeOut_of_allOut (PolyCtx.allOut_lapSampler_LNBt prim
      (C := ctxOf P g h) hF.spec hF.large (hyp_ctxOf P hB hgb hh) hF.Wm))).and_aeOut
    (Comp.aeOut_of_allOut (PolyCtx.allOut_lapSampler prim _)) |>.mono le_rfl
    fun _ ho c hc => ⟨ho.1.2 c hc, ho.2 c hc⟩

theorem tb_lap2C [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {g : ℕ × ℕ} (hg : GQ P g) (hgb : g ∈ P.Gbox) {h : Polynomial (ZMod 3)}
    (hh : h ∈ IrredF3 P.d) {c₁ : Fin (P.d + 1) → ℤ} (hl₁ : c₁ ∈ (ctxOf P g h).LNBt)
    (hc₁ : ∀ i, |c₁ i| ≤ (P.Wm : ℤ)) :
    (lap2C prim P g h c₁).TB (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) +
      (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + 0)))
      (fun o => ∀ a, o = .ok a → A1 P a) := by
  unfold lap2C
  refine (tb_lap hF hB hgb hh).bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | c₂
    · exact Comp.meas_pure _
    · exact (ok_gatesC prim P g h c₁ c₂).1
  · rcases o with _ | c₂
    · exact (Comp.tb_pure fun a ha => by cases ha).mono zero_le fun _ h => h
    · exact tb_gatesC hF hg hgb hh hl₁ (ho c₂ rfl).1 hc₁ (ho c₂ rfl).2

theorem tb_pairC [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {g : ℕ × ℕ} (hg : GQ P g) (hgb : g ∈ P.Gbox) {h : Polynomial (ZMod 3)}
    (hh : h ∈ IrredF3 P.d) :
    (pairC prim P g h).TB (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) + (((lapT prim.C (lg P.N) : ℕ) :
      ℝ≥0∞) + (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) +
      (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + 0))))
      (fun o => ∀ a, o = .ok a → A1 P a) := by
  rw [pairC_eq]
  refine (tb_lap hF hB hgb hh).bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | c₁
    · exact Comp.meas_pure _
    · exact (ok_lap2C prim P g h c₁).1
  · rcases o with _ | c₁
    · exact (Comp.tb_pure fun a ha => by cases ha).mono zero_le fun _ h => h
    · exact tb_lap2C hF hB hg hgb hh (ho c₁ rfl).1 (ho c₁ rfl).2

/-- **Step 1, time** (proof of Theorem 1.1, Step 4, PDF p. 48: "Step 1 uses `(ln N)^{O(1)}` bit
operations"): expected time `≤ 110000 C (lg N)⁴ + C d⁵ + 2 · 2^20 (C+1)³ (lg N)^(C+14) +
2 gateT`, with the draws' laws (`A1`) almost surely. -/
theorem tb_step1C [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) :
    (step1C prim P).TB (((110000 * prim.C * lg P.N ^ 4 : ℕ) : ℝ≥0∞) +
      (((prim.C * P.d ^ 5 : ℕ) : ℝ≥0∞) + (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) +
      (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) + (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) +
      (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + 0))))))
      (fun o => ∀ a, o = .ok a → A1 P a) := by
  have hgb := ((Params.tb_gboxDraw prim P hF.spec hF.large).and_aeOut
    (Comp.aeOut_of_allOut (Params.allOut_gboxDraw prim P))).mono le_rfl
    fun (_ : Option (ℕ × ℕ)) ho g hg => (⟨ho.1 g hg, ho.2 g hg⟩ : g ∈ P.Gbox ∧ GQ P g)
  rw [step1C_eq]
  refine hgb.bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | g
    · exact Comp.meas_pure _
    · exact (ok_h0PairC prim P g).1
  rcases o with _ | g
  · exact (Comp.tb_pure fun a ha => by cases ha).mono zero_le fun _ h => h
  obtain ⟨hg1, hg2⟩ := ho g rfl
  show (h0PairC prim P g).TB _ _
  rw [h0PairC_eq]
  refine (tb_drawH0 prim P hF.d3).bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | h
    · exact Comp.meas_pure _
    · exact (ok_pairC prim P g h).1
  rcases o with _ | h
  · exact (Comp.tb_pure fun a ha => by cases ha).mono zero_le fun _ h => h
  exact tb_pairC hF hB hg2 hg1 (ho h rfl)

/-- **What Steps 1–2 store, almost surely** (`SetupOK`) from the draws' laws (`A1`): Definition
4.1's hypotheses (`hyp_ctxOf`), the form fields of Lemma 5.1(3) (`formStmt_of_B_lt`) and Lemma
5.2's hypotheses (as `sqrtHyp_of_goodF`: `f̃_ι ≡ h₀ (mod 3)`). -/
theorem setupOK_of (hF : SetupFacts prim P) (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {g : ℕ × ℕ} {h : Polynomial (ZMod 3)} {c₁ c₂ : Fin (P.d + 1) → ℤ}
    (hs : A1 P ((g, h), (c₁, c₂))) {ch₁ ch₂ : Fin (Lch P) → ℕ × ℕ}
    (x : (ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hall : SetupOKAll P (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩, x)) :
    SetupOK P (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩, x) := by
  obtain ⟨hgb, hh, hl₁, hl₂, -, -, -, e₁, e₂⟩ := hs
  dsimp only at hgb hh hl₁ hl₂ e₁ e₂
  have hH := hyp_ctxOf P hB hgb hh
  have hform := hF.form hB
  have hl : ∀ ι : Side, (⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P).X.vec ι ∈
      (ctxOf P g h).LNBt ∧ Int.gcd ((ctxOf P g h).cd
        ((⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P).X.vec ι)) P.N = 1 := by
    intro ι; cases ι
    · exact ⟨hl₁, e₁⟩
    · exact ⟨hl₂, e₂⟩
  refine ⟨hall, hgb, hH, fun ι => hform _ rfl hH _ (hl ι).1 (hl ι).2,
    fun ι => ?_⟩
  · obtain ⟨F, hFh, hM, -⟩ := hform _ rfl hH _ (hl ι).1 (hl ι).2
    refine ⟨⟨F, hFh, hM⟩, ?_, hF.bnd _ rfl hH _ (hl ι).1, ?_⟩
    · have := hF.WM; omega
    · have h' := (PolyCtx.ftil_map_three (ctxOf P g h)
        ((⟨ctxOf P g h, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P).X.vec ι)).trans
        ((ctxOf P g h).fX_map_three _)
      show Irreducible (((ctxOf P g h).ftil _).map _)
      rw [h']
      exact hH.2.2.2

/-- **Step 2, time** (proof of Theorem 1.1, Step 4, PDF p. 48: "enumerating `F_ι(B)` uses
`O(dB²(ln N)²)`; character sampling in Step 2 uses `≤ L_N(1/3, 8)` (Lemma 5.1(3))"): on Step 1's
almost-sure outputs, expected time `≤ C d B² (lg N)² + 2 · L_N(1/3, 7)/2 + capT`, and every
`ok` output satisfying `SetupOKAll` satisfies `SetupOK`. -/
theorem tb_step2C [StatedStepCosts prim.C] (hF : SetupFacts prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {s : S1 P} (hs : A1 P s) :
    (step2C prim P s).TB ((((prim.C * P.d * P.B ^ 2 * lg P.N ^ 2 : ℕ) : ℕ∞) : ℝ≥0∞) +
      (ENNReal.ofReal (L13 P.N 7 / 2) + (ENNReal.ofReal (L13 P.N 7 / 2) +
      (((capT prim.C P : ℕ) : ℝ≥0∞) + 0))))
      (fun o => ∀ D, o = .ok D → SetupOKAll P D → SetupOK P D) := by
  obtain ⟨⟨g, h⟩, c₁, c₂⟩ := s
  have hH := hyp_ctxOf P hB hs.1 hs.2.1
  have hT₁ := hF.chT hB (ctxOf P g h) c₁ rfl hH hs.2.2.1 hs.2.2.2.2.2.2.2.1
  have hT₂ := hF.chT hB (ctxOf P g h) c₂ rfl hH hs.2.2.2.1 hs.2.2.2.2.2.2.2.2
  unfold step2C
  refine (StatedCost.tb_charge _ _).bind (fun en => ?_) fun en hen => ?_
  · refine Comp.meas_bind (ok_charsC prim P _).1 fun o₁ => ?_
    rcases o₁ with _ | ch₁
    · exact Comp.meas_pure _
    refine Comp.meas_bind (ok_charsC prim P _).1 fun o₂ => ?_
    rcases o₂ with _ | ch₂
    · exact Comp.meas_pure _
    exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  subst hen
  refine hT₁.bind (fun o₁ => ?_) fun o₁ _ => ?_
  · rcases o₁ with _ | ch₁
    · exact Comp.meas_pure _
    refine Comp.meas_bind (ok_charsC prim P _).1 fun o₂ => ?_
    rcases o₂ with _ | ch₂
    · exact Comp.meas_pure _
    exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  rcases o₁ with _ | ch₁
  · exact (Comp.tb_pure fun D hD => by cases hD).mono zero_le fun _ h => h
  refine hT₂.bind (fun o₂ => ?_) fun o₂ _ => ?_
  · rcases o₂ with _ | ch₂
    · exact Comp.meas_pure _
    exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  rcases o₂ with _ | ch₂
  · exact (Comp.tb_pure fun D hD => by cases hD).mono zero_le fun _ h => h
  have hRu := Ru_ge P (ctxOf P g h) rfl c₁ c₂
  have hX : ((primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 6) * (P.Mcf + 1) ≤ Xu P :=
    Nat.mul_le_mul_right _ hRu
  have hcaps := (detB_capsC prim P (primesB (P := P)).length (fbV (ctxOf P g h) c₁).length
    (fbV (ctxOf P g h) c₂).length).tb (ok_capsC prim P _ _ _).1
  have hcT : ((7 * (prim.C * (lg (((primesB (P := P)).length + (fbV (ctxOf P g h) c₁).length +
      (fbV (ctxOf P g h) c₂).length + 2 * Lch P + 6) * (P.Mcf + 1)) + 1) ^ 2) : ℕ) : ℝ≥0∞) ≤
      ((capT prim.C P : ℕ) : ℝ≥0∞) := by
    refine Nat.cast_le.2 ?_
    unfold capT
    have := lg_mono hX
    gcongr
  refine (hcaps.mono hcT fun rm hrm => hrm).bind (fun _ => Comp.meas_pure _) fun rm hrm => ?_
  refine Comp.tb_pure fun D hD hall => ?_
  subst hrm
  cases hD
  exact setupOK_of hF hB hs _ hall

/-- **Steps 1–2, time** (proof of Theorem 1.1, Step 4, PDF p. 48: "Steps 1 and 2: … total
`≤ L_N(1/3, 37)`"), given the parameter facts, for `N` with no prime factor `≤ B`: expected time
`≤ L_N(1/3, 37)`, and every `ok` output satisfies `SetupOK` almost surely. -/
theorem setupC_tb_of [StatedStepCosts prim.C] (hF : SetupFacts prim P) (hN : SetupNums prim P)
    (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) :
    (setupC prim P).TB (ENNReal.ofReal (L13 P.N 37)) (fun o => ∀ D, o = .ok D → SetupOK P D) := by
  have h := (Comp.TB.bindDC (fun D hD => by cases hD) (fun g D hD => by cases hD)
    (tb_step1C hF hB) (fun s => (ok_step2C prim P s).1) fun s hs => tb_step2C hF hB hs).and_aeOut
    (Comp.aeOut_of_allOut (setupC_sb_of hF hN hB).allOut)
  refine h.mono ?_ fun o ho D hD => ho.1 D hD (ho.2 D hD)
  have hx : 0 ≤ L13 P.N 7 / 2 := div_nonneg (exp_pos _).le (by norm_num)
  have e : (((110000 * prim.C * lg P.N ^ 4 : ℕ) : ℝ≥0∞) +
      (((prim.C * P.d ^ 5 : ℕ) : ℝ≥0∞) + (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) +
      (((lapT prim.C (lg P.N) : ℕ) : ℝ≥0∞) + (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) +
      (((gateT prim.C P.d (lg P.N) : ℕ) : ℝ≥0∞) + 0)))))) +
      ((((prim.C * P.d * P.B ^ 2 * lg P.N ^ 2 : ℕ) : ℕ∞) : ℝ≥0∞) +
      (ENNReal.ofReal (L13 P.N 7 / 2) + (ENNReal.ofReal (L13 P.N 7 / 2) +
      (((capT prim.C P : ℕ) : ℝ≥0∞) + 0)))) =
      ENNReal.ofReal (((110000 * prim.C * lg P.N ^ 4 + prim.C * P.d ^ 5 +
        2 * lapT prim.C (lg P.N) + 2 * gateT prim.C P.d (lg P.N) +
        prim.C * P.d * P.B ^ 2 * lg P.N ^ 2 + capT prim.C P : ℕ) : ℝ)) +
      (ENNReal.ofReal (L13 P.N 7 / 2) + ENNReal.ofReal (L13 P.N 7 / 2)) := by
    rw [ENNReal.ofReal_natCast]
    simp only [ENat.toENNReal_coe, add_zero]
    push_cast
    ring
  rw [e, ← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hN.ntime])

/-! ### The parameter facts for large `N` -/

/-- `2M ≤ N` for large `N` (`ln M ≤ 8Λ_{2/3} + 12`, `ln N = Υ Λ_{2/3}`, `Υ ≥ 10⁶`). -/
theorem two_M_le (hP : P.Spec) (hL : LargeN P.N) : 2 * P.M ≤ P.N := by
  obtain ⟨hm, -, eN, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  obtain ⟨-, hM2, hM0⟩ := Params.M_log hP hL
  have hN4 := hP.four_le_N
  have hNpos : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by omega)
  have hl2 : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h2M : (0 : ℝ) < 2 * P.M := by linarith
  have hlog : log (2 * (P.M : ℝ)) ≤ log P.N := by
    rw [log_mul (by norm_num) (by linarith), eN]
    nlinarith
  have : (2 * P.M : ℝ) ≤ P.N := by
    rw [← exp_log h2M, ← exp_log hNpos]; exact exp_le_exp.2 hlog
  exact_mod_cast this

/-- `d + 2 ≤ lg N` for large `N` (`d + 1 ≤ ln N`, `ln N < lg N · ln 2`). -/
theorem d_two_le_lg (hP : P.Spec) (hL : LargeN P.N) : P.d + 2 ≤ lg P.N := by
  have hl := Params.latLarge hP hL
  have hd := hl.dlog
  have hlogN := hl.logN
  have hN4 := hP.four_le_N
  have hNpos : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by omega)
  have hlt : (P.N : ℝ) < 2 ^ lg P.N := by exact_mod_cast LapCost.lt_two_pow_lg P.N
  have h1 : log (P.N : ℝ) < lg P.N * log 2 := by
    rw [← Real.log_pow]; exact log_lt_log hNpos hlt
  have hl2 := Real.log_two_lt_d9
  have hl0 : (0 : ℝ) ≤ lg P.N := Nat.cast_nonneg _
  have : ((P.d + 2 : ℕ) : ℝ) ≤ lg P.N := by push_cast; nlinarith
  exact_mod_cast this

/-- `d ≥ 3` for large `N` (`d ≥ Υ/2 − 2`, `Υ ≥ 10⁶`). -/
theorem three_le_d (hP : P.Spec) (hL : LargeN P.N) : 3 ≤ P.d := by
  have h := (Params.d_near hP hL).1
  have hU := hL.U
  have : (3 : ℝ) ≤ P.d := by linarith
  exact_mod_cast this

/-- `2G ≤ N` for large `N` (`ln(2G + 1) ≤ ln N / 2`, `Params.two_G_le`). -/
theorem two_G_le_N (hP : P.Spec) (hL : LargeN P.N) : 2 * P.G ≤ P.N := by
  have h := Params.two_G_le hP hL
  have hNpos : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by have := hP.four_le_N; omega)
  have h1 : log (2 * (P.G : ℝ) + 1) ≤ log P.N := by
    linarith [log_nonneg (show (1 : ℝ) ≤ P.N by exact_mod_cast (show 1 ≤ P.N by
      have := hP.four_le_N; omega))]
  have h2 : 2 * (P.G : ℝ) + 1 ≤ P.N := (log_le_log_iff (by positivity) hNpos).1 h1
  have : 2 * (P.G : ℝ) ≤ P.N := by linarith
  exact_mod_cast this

/-- **The parameter facts of Steps 1–2 hold for every large `N`.** -/
theorem ev_setupFacts (hC : ClassicalInputs) (prim : Primitives) : EvParams (SetupFacts prim) := by
  refine ((((((Params.evLargeN.and Params.radius_params).and Params.ev_Wm_le).and
    Params.ev_W_M).and (sb_charsC prim)).and (tb_charsC prim hC)).and
    ((formStmt_of_B_lt hC).and abs_coeff_le_two_M)).mono
    fun P hP ⟨⟨⟨⟨⟨⟨hL, hR⟩, hWm⟩, hWM, _⟩, hS⟩, hT⟩, hf, hb⟩ =>
      ⟨hP, hL, hR, two_G_le_N hP hL, hWm, hWM, two_M_le hP hL, d_two_le_lg hP hL,
        three_le_d hP hL, hS, hT, hf, hb⟩

/-! ### Numerics of Steps 1–2 (PDF pp. 47–49) -/

theorem lg_le_two_log' (m : ℕ) (hm : 1 ≤ m) : (lg m : ℝ) ≤ 2 * log m + 1 := by
  have h := lg_le_log m hm
  have hl2 := Real.log_two_gt_d9
  have h0 : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have : log m / log 2 ≤ 2 * log m := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem exp20_ge : (10 : ℝ) ^ 6 ≤ exp 20 := by
  have h := e_ge_2
  calc (10 : ℝ) ^ 6 ≤ 2 ^ 20 := by norm_num
    _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h 20
    _ = exp 20 := by rw [← exp_nat_mul]; norm_num

/-- The basic size facts used by the numerics, `q = lg N + 1`. -/
structure NumBase (P : Params) : Prop where
  q2 : (2 : ℝ) ≤ lg P.N + 1
  logq : log (P.N : ℝ) + 1 ≤ lg P.N + 1
  logN : 10 ^ 4 ≤ log (P.N : ℝ)
  lam_nonneg : 0 ≤ Lambda13 P.N
  lam : Lambda13 P.N ≤ log P.N
  d : (P.d : ℝ) ≤ lg P.N + 1
  B : (P.B : ℝ) + 1 ≤ 2 * exp 20 * L13 P.N 18
  Lch : (Lch P : ℝ) ≤ 60 * ((lg P.N : ℝ) + 1) ^ 2
  Kch : (P.Kch : ℝ) + 1 ≤ L13 P.N 18
  Mcf : (P.Mcf : ℝ) + 1 ≤ 2000 * L13 P.N 3.1

theorem numBase (hP : P.Spec) (hL : LargeN P.N) : NumBase P := by
  have hN4 := hP.four_le_N
  have hlogN := hL.logN
  have hlg := log_le_lg P.N
  have hlam0 : 0 ≤ Lambda13 P.N := Lambda13_nonneg_of_one_le_log (by linarith)
  have hlam : Lambda13 P.N ≤ log P.N := Lambda13_le_log (by linarith)
  have hdL := d_two_le_lg hP hL
  have hL1 : (1 : ℝ) ≤ L13 P.N 18 := one_le_exp (by positivity)
  have he20 := exp20_ge
  refine ⟨?_, by linarith, hlogN, hlam0, hlam, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ lg P.N := by exact_mod_cast one_le_lg P.N
    linarith
  · have : ((P.d + 2 : ℕ) : ℝ) ≤ lg P.N := by exact_mod_cast hdL
    push_cast at this; linarith
  · obtain ⟨-, hB, hB0⟩ := Params.B_log hP hL
    have : (P.B : ℝ) ≤ exp 20 * L13 P.N 18 := by
      rw [← exp_log hB0, L13, ← exp_add]; exact exp_le_exp.2 (by linarith)
    nlinarith
  · have hL1h := abs_le.1 hP.L1h_near
    have hq0 : (0 : ℚ) ≤ (P.L1h + 1) ^ 2 := sq_nonneg _
    have hc : (⌈(P.L1h + 1) ^ 2⌉₊ : ℚ) < (P.L1h + 1) ^ 2 + 1 := Nat.ceil_lt_add_one hq0
    have hc' : (⌈(P.L1h + 1) ^ 2⌉₊ : ℝ) < ((P.L1h : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast hc
    have h2 : ((P.L1h : ℝ) + 1) ^ 2 ≤ (2 * (lg P.N + 1)) ^ 2 := by
      have h0 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith
      have h1 : (P.L1h : ℝ) + 1 ≤ 2 * (lg P.N + 1) := by linarith
      exact pow_le_pow_left₀ h0 h1 2
    have hq1 : (1 : ℝ) ≤ (lg P.N + 1) ^ 2 := by nlinarith
    unfold Lch
    push_cast
    nlinarith
  · have h := Params.Kch_le hP hL
    have : L13 P.N (3 / 5) ≤ L13 P.N 18 := exp_le_exp.2 (by nlinarith)
    linarith
  · obtain ⟨-, h⟩ := Params.expWin_bounds hP.Mcf_win
    have hΛ := abs_le.1 hP.Λ13h_near
    have he : exp (log 16 + 3.1 * (P.Λ13h : ℝ)) = 16 * exp (3.1 * P.Λ13h) := by
      rw [exp_add, exp_log (by norm_num)]
    rw [he] at h
    have hE : exp (3.1 * (P.Λ13h : ℝ)) ≤ exp 4 * L13 P.N 3.1 := by
      rw [L13, ← exp_add]; exact exp_le_exp.2 (by linarith)
    have he4 : exp 4 ≤ 55 := by
      have h1 : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le
      calc exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (exp_pos _).le h1 4
        _ ≤ 55 := by norm_num
    have hL31 : (1 : ℝ) ≤ L13 P.N 3.1 := one_le_exp (by positivity)
    have hE' : exp (3.1 * (P.Λ13h : ℝ)) ≤ 55 * L13 P.N 3.1 := by nlinarith
    nlinarith

/-- Eventually `c q^k L_N(1/3, a) ≤ L_N(1/3, b)` for `a < b`, `q = lg N + 1`. -/
theorem ev_poly {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {a b : ℝ} (hab : a < b) :
    EvParams fun P => c * ((lg P.N : ℝ) + 1) ^ k * L13 P.N a ≤ L13 P.N b := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_mul_L13_le (c * 2 ^ k) k hab, Filter.eventually_ge_atTop 1]
    with N h hN1 P hPN _
  subst hPN
  have hq := lg_le_two_log' P.N hN1
  have hl0 : 0 ≤ log (P.N : ℝ) := log_nonneg (by exact_mod_cast hN1)
  have hq' : (lg P.N : ℝ) + 1 ≤ 2 * (log P.N + 1) := by linarith
  have hk : ((lg P.N : ℝ) + 1) ^ k ≤ 2 ^ k * (log P.N + 1) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hq' k
  refine le_trans ?_ h
  have hX : 0 ≤ L13 P.N a := (exp_pos _).le
  calc c * ((lg P.N : ℝ) + 1) ^ k * L13 P.N a ≤ c * (2 ^ k * (log P.N + 1) ^ k) * L13 P.N a := by
        gcongr
    _ = c * 2 ^ k * (log P.N + 1) ^ k * L13 P.N a := by ring

/-- The constant of `R_tot ≤ c_R q² L_N(1/3, 18)`. -/
noncomputable def cR : ℝ := 6 * exp 20 + 126

theorem Ru_le (hb : NumBase P) :
    (Ru P : ℝ) ≤ cR * ((lg P.N : ℝ) + 1) ^ 2 * L13 P.N 18 := by
  have hq := hb.q2
  have hd := hb.d
  have hB := hb.B
  have hLch := hb.Lch
  have hX : (1 : ℝ) ≤ L13 P.N 18 := one_le_exp (mul_nonneg (by norm_num) hb.lam_nonneg)
  set q : ℝ := (lg P.N : ℝ) + 1
  set X := L13 P.N 18
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have h1 : ((P.B : ℝ) + 1) * (1 + 2 * P.d) ≤ (2 * exp 20 * X) * (3 * q) :=
    mul_le_mul hB (by linarith) (by positivity) (by positivity)
  have hqX : q ≤ q ^ 2 * X := by nlinarith
  have hq2X : q ^ 2 ≤ q ^ 2 * X := by nlinarith
  have e : (Ru P : ℝ) = ((P.B : ℝ) + 1) * (1 + 2 * P.d) + 2 * Lch P + 6 := by
    unfold Ru; push_cast; ring
  rw [e]
  unfold cR
  have he : 0 ≤ exp 20 := (exp_pos _).le
  have hqq : q ≤ q ^ 2 := by nlinarith
  have : (2 * exp 20 * X) * (3 * q) ≤ 6 * exp 20 * (q ^ 2 * X) := by
    calc (2 * exp 20 * X) * (3 * q) = 6 * exp 20 * (q * X) := by ring
      _ ≤ 6 * exp 20 * (q ^ 2 * X) := by gcongr
  nlinarith

theorem one_le_L13 (hb : NumBase P) {a : ℝ} (ha : 0 ≤ a) : (1 : ℝ) ≤ L13 P.N a :=
  one_le_exp (mul_nonneg ha hb.lam_nonneg)

theorem Xu_le (hb : NumBase P) :
    (Xu P : ℝ) ≤ 2000 * cR * ((lg P.N : ℝ) + 1) ^ 2 * L13 P.N 21.1 := by
  have h1 := Ru_le hb
  have h2 := hb.Mcf
  have e : (Xu P : ℝ) = Ru P * (P.Mcf + 1) := by unfold Xu; push_cast; ring
  rw [e]
  have he : L13 P.N 18 * L13 P.N 3.1 = L13 P.N 21.1 := by rw [L13_mul]; norm_num
  calc (Ru P : ℝ) * (P.Mcf + 1) ≤ (cR * ((lg P.N : ℝ) + 1) ^ 2 * L13 P.N 18) *
        (2000 * L13 P.N 3.1) := mul_le_mul h1 h2 (by positivity)
          (by have := (exp_pos (18 * Lambda13 P.N)).le; unfold cR L13; positivity)
    _ = 2000 * cR * ((lg P.N : ℝ) + 1) ^ 2 * (L13 P.N 18 * L13 P.N 3.1) := by ring
    _ = _ := by rw [he]

theorem lgXu_le (hb : NumBase P) : (lg (Xu P) : ℝ) + 2 ≤ 100 * ((lg P.N : ℝ) + 1) := by
  have hq := hb.q2
  set q : ℝ := (lg P.N : ℝ) + 1
  have hX := Xu_le hb
  have hXu1 : 1 ≤ Xu P := by
    unfold Xu; exact Nat.mul_pos (by unfold Ru; omega) (by omega)
  have hlg := lg_le_two_log' (Xu P) hXu1
  have he20 := exp20_ge
  have hc : 2000 * cR ≤ exp 40 := by
    have : exp 40 = exp 20 * exp 20 := by rw [← exp_add]; norm_num
    rw [this]; unfold cR; nlinarith
  have hq2 : q ^ 2 ≤ exp (2 * q) := by
    have := add_one_le_exp q
    rw [show 2 * q = q + q by ring, exp_add]
    nlinarith [exp_pos q]
  have hL : L13 P.N 21.1 ≤ exp (21.1 * q) := exp_le_exp.2 (by nlinarith [hb.lam, hb.logq])
  have hXe : (Xu P : ℝ) ≤ exp (40 + 2 * q + 21.1 * q) := by
    refine hX.trans ?_
    rw [exp_add, exp_add]
    have h0 : 0 ≤ cR := by unfold cR; positivity
    have hL0 : 0 ≤ L13 P.N 21.1 := (exp_pos _).le
    calc 2000 * cR * q ^ 2 * L13 P.N 21.1 = (2000 * cR) * q ^ 2 * L13 P.N 21.1 := by ring
      _ ≤ exp 40 * exp (2 * q) * exp (21.1 * q) := by gcongr
  have hlog : log (Xu P : ℝ) ≤ 40 + 2 * q + 21.1 * q := by
    have hpos : (0 : ℝ) < Xu P := by exact_mod_cast hXu1
    rw [← log_exp (40 + 2 * q + 21.1 * q)]
    exact log_le_log hpos hXe
  nlinarith

/-- **`R_tot ≤ L_N(1/3, 18.1)`** (PDF p. 47: "`R_tot ≤ 4dB ≤ L_N(1/3, 18.1)`") and
**`M_cap = R_tot M_cf ≤ L_N(1/3, 21.15)`** (PDF p. 49), for large `N`, with `M_cf ≤ 2000
L_N(1/3, 3.1)` (`M_cf ≈ 16 e^{3.1 Λ̂}`, `|Λ̂ − Λ| ≤ 1`). -/
theorem ev_Ru : EvParams fun P => (Ru P : ℝ) ≤ L13 P.N 18.1 ∧
    (Ru P : ℝ) * P.Mcf ≤ L13 P.N 21.15 := by
  refine (((Params.evLargeN.and (ev_poly (c := cR) (by unfold cR; positivity) 2
    (show (18 : ℝ) < 18.04 by norm_num))).and
    (EvParams.of_eventually (Φ := fun P => 2000 * L13 P.N 21.14 ≤ L13 P.N 21.15)
      (by filter_upwards [eventually_const_mul_L13_le 2000 (show (21.14 : ℝ) < 21.15 by norm_num)]
            with N h P hPN _
          subst hPN; exact h)))).mono fun P hP ⟨⟨hL, h1⟩, h2⟩ => ?_
  have hb := numBase hP hL
  have hR := (Ru_le hb).trans h1
  refine ⟨hR.trans (exp_le_exp.2 (by nlinarith [hb.lam_nonneg])), ?_⟩
  have hM : (P.Mcf : ℝ) ≤ 2000 * L13 P.N 3.1 := by linarith [hb.Mcf]
  have he : L13 P.N 18.04 * L13 P.N 3.1 = L13 P.N 21.14 := by rw [L13_mul]; norm_num
  calc (Ru P : ℝ) * P.Mcf ≤ L13 P.N 18.04 * (2000 * L13 P.N 3.1) :=
        mul_le_mul hR hM (Nat.cast_nonneg _) (exp_pos _).le
    _ = 2000 * (L13 P.N 18.04 * L13 P.N 3.1) := by ring
    _ = 2000 * L13 P.N 21.14 := by rw [he]
    _ ≤ _ := h2

/-- The terms of the stored data and of Step 2, as `c q^j L_N(1/3, 18)`. -/
theorem terms_le (hb : NumBase P) :
    let q : ℝ := (lg P.N : ℝ) + 1
    let X := L13 P.N 18
    (BE P.d P.B (lg P.N) : ℝ) ≤ (5 * (2 * exp 20) + 3) * (q ^ 2 * X) ∧
      (Lch P : ℝ) * (2 * P.Kch + 3) ≤ 180 * (q ^ 2 * X) ∧
      (lg (Xu P) : ℝ) + 2 ≤ 100 * q ∧ 1 ≤ X ∧ 2 ≤ q ∧ (P.d : ℝ) ≤ q ∧
      (P.B : ℝ) + 1 ≤ 2 * exp 20 * X := by
  intro q X
  have hq := hb.q2
  have hd := hb.d
  have hB := hb.B
  have hLch := hb.Lch
  have hK := hb.Kch
  have hX : (1 : ℝ) ≤ X := one_le_L13 hb (by norm_num)
  have hXu := lgXu_le hb
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ P.Kch := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ exp 20 := (exp_pos _).le
  set cB := 2 * exp 20
  have hq2 : 1 ≤ q ^ 2 * X := by nlinarith
  have hqY : q ≤ q ^ 2 * X := by nlinarith
  refine ⟨?_, ?_, hXu, hX, hq, hd, hB⟩
  · have e : (BE P.d P.B (lg P.N) : ℝ) = ((P.B : ℝ) + 1) * q + 1 +
        2 * (P.d * ((P.B : ℝ) + 1) * (2 * q) + 1) := by
      unfold BE; push_cast; ring
    rw [e]
    have h1 : ((P.B : ℝ) + 1) * q ≤ (cB * X) * q := by gcongr
    have h2 : (P.d : ℝ) * ((P.B : ℝ) + 1) * (2 * q) ≤ q * (cB * X) * (2 * q) := by gcongr
    have h3 : (cB * X) * q ≤ cB * (q ^ 2 * X) := by
      have : X * q ≤ X * q ^ 2 := by nlinarith
      calc (cB * X) * q = cB * (X * q) := by ring
        _ ≤ cB * (X * q ^ 2) := by gcongr
        _ = cB * (q ^ 2 * X) := by ring
    have h4 : q * (cB * X) * (2 * q) = 2 * cB * (q ^ 2 * X) := by ring
    nlinarith
  · have h1 : 2 * (P.Kch : ℝ) + 3 ≤ 3 * X := by linarith
    calc (Lch P : ℝ) * (2 * P.Kch + 3) ≤ (60 * q ^ 2) * (3 * X) :=
          mul_le_mul hLch h1 (by positivity) (by positivity)
      _ = 180 * (q ^ 2 * X) := by ring

/-- **The stored data has `≤ L_N(1/3, 18.2)` bits** for large `N`: `≤ c (lg N + 1)³
L_N(1/3, 18)` (the lists `F_ι(B)` of `≤ d(B+1)` pairs dominate; the stored coefficients of
`f̃_ι` add `≤ 2d(d lg N + 2) + 2` bits). -/
theorem ev_bits : EvParams fun P => (bitsU P : ℝ) ≤ L13 P.N 18.2 := by
  refine (Params.evLargeN.and (ev_poly (c := 1000 + 10 * exp 20) (by positivity) 3
    (show (18 : ℝ) < 18.2 by norm_num))).mono fun P hP ⟨hL, h⟩ => le_trans ?_ h
  have hb := numBase hP hL
  obtain ⟨hBE, hch, hXu, hX, hq, hd, -⟩ := terms_le hb
  have e : (bitsU P : ℝ) = 2 * ((lg P.N : ℝ) + 1) + (3 * P.d + 1) +
      2 * ((P.d + 1) * ((lg P.N : ℝ) + 1)) + 2 * (Lch P * (2 * P.Kch + 3)) +
      (2 * ((lg (Xu P) : ℝ) + 1) + BE P.d P.B (lg P.N)) +
      (2 * ((P.d + 1) * ((lg P.N : ℝ) + 1) + 1) + 2 * (P.d * ((lg P.N : ℝ) * P.d + 2) + 1)) := by
    unfold bitsU rmB; push_cast; ring
  rw [e]
  set q : ℝ := (lg P.N : ℝ) + 1
  set X := L13 P.N 18
  have hq2 : 1 ≤ q ^ 2 * X := by nlinarith
  have hqY : q ≤ q ^ 2 * X := by nlinarith
  have hq2Y : q ^ 2 ≤ q ^ 2 * X := by nlinarith
  have hq3 : q ^ 2 * X ≤ q ^ 3 * X := by
    have : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hq3Y : q ^ 3 ≤ q ^ 3 * X := le_mul_of_one_le_right (by positivity) hX
  have h1 : ((P.d : ℝ) + 1) * q ≤ (q + q) * q := by gcongr; linarith
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ lg P.N := Nat.cast_nonneg _
  have h2 : (P.d : ℝ) * ((lg P.N : ℝ) * P.d + 2) ≤ 3 * q ^ 3 := by
    have hdq : (P.d : ℝ) ≤ q := hd
    have hLq : (lg P.N : ℝ) ≤ q := by linarith
    have : (lg P.N : ℝ) * P.d ≤ q * q := mul_le_mul hLq hdq hd0 (by linarith)
    calc (P.d : ℝ) * ((lg P.N : ℝ) * P.d + 2) ≤ q * (q * q + 2 * q) := by gcongr; linarith
      _ ≤ 3 * q ^ 3 := by nlinarith
  have he : (0 : ℝ) ≤ exp 20 := (exp_pos _).le
  have hBE3 : (BE P.d P.B (lg P.N) : ℝ) ≤ (5 * (2 * exp 20) + 3) * (q ^ 3 * X) :=
    hBE.trans (mul_le_mul_of_nonneg_left hq3 (by positivity))
  have hch3 : (Lch P : ℝ) * (2 * P.Kch + 3) ≤ 180 * (q ^ 3 * X) :=
    hch.trans (mul_le_mul_of_nonneg_left hq3 (by norm_num))
  have hdq : ((P.d : ℝ) + 1) * q ≤ 2 * (q ^ 3 * X) := by nlinarith
  have hq1 : 1 ≤ q ^ 3 * X := hq2.trans hq3
  have hqq : q ≤ q ^ 3 * X := hqY.trans hq3
  have hX3 : q ^ 3 ≤ q ^ 3 * X := hq3Y
  have e2 : (1000 + 10 * exp 20) * q ^ 3 * X = 1000 * (q ^ 3 * X) + 10 * exp 20 * (q ^ 3 * X) := by
    ring
  rw [e2]
  nlinarith

/-- The monomials `κ^a q^b` (`κ = C + 1`, `q = lg N + 1`, `a ≤ 3`, `b ≤ C + 14`) are at most
`κ³ q^{C+14}`. -/
theorem mono_le {κ q : ℝ} (hκ : 1 ≤ κ) (hq : 1 ≤ q) {a b m : ℕ} (ha : a ≤ 3) (hb : b ≤ m) :
    κ ^ a * q ^ b ≤ κ ^ 3 * q ^ m :=
  mul_le_mul (pow_le_pow_right₀ hκ ha) (pow_le_pow_right₀ hq hb) (by positivity) (by positivity)

/-- **Step 1's space and held values are polylogarithmic**: `≤ 2^22 (C+1)³ (lg N + 1)^{C+14}`. -/
theorem poly_sp (K d L : ℕ) (hd : d ≤ L) :
    ((sp1 K d L + b1 K d L : ℕ) : ℝ) ≤ 2 ^ 22 * ((K : ℝ) + 1) ^ 3 * ((L : ℝ) + 1) ^ (K + 14) := by
  have hd' : (d : ℝ) ≤ L := by exact_mod_cast hd
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set κ : ℝ := (K : ℝ) + 1 with hκdef
  set q : ℝ := (L : ℝ) + 1 with hqdef
  have hκ : 1 ≤ κ := by linarith
  have hq : 1 ≤ q := by linarith
  set Y := κ ^ 3 * q ^ (K + 14)
  have m1 : κ ^ 1 * q ^ 1 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m2 : κ ^ 1 * q ^ 2 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m3 : κ ^ 2 * q ^ 2 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m4 : κ ^ 2 * q ^ (K + 8) ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m0 : κ ^ 0 * q ^ 2 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m5 : κ ^ 0 * q ^ 1 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  simp only [pow_one, pow_zero, one_mul] at m1 m2 m5 m0
  -- the terms
  have tK : (K : ℝ) * (d : ℝ) ^ 2 ≤ κ * q ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hd0 (by linarith) 2) (by positivity) (by linarith)
  have tL : (L : ℝ) ^ (K + 8) ≤ q ^ (K + 8) := pow_le_pow_left₀ hL0 (by linarith) _
  have tLS : ((lapS K L : ℕ) : ℝ) ≤ 2 ^ 20 * (κ ^ 2 * q ^ (K + 8)) := by
    unfold lapS; push_cast
    have := mul_le_mul_of_nonneg_left tL (show (0 : ℝ) ≤ 2 ^ 20 * κ ^ 2 by positivity)
    linarith
  have tLB : ((lapB d L : ℕ) : ℝ) ≤ 3 * q ^ 2 := by
    unfold lapB; push_cast
    have : ((d : ℝ) + 1) * q ≤ q * q := by gcongr; linarith
    nlinarith
  have m6 : κ ^ 2 * q ^ 3 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have tGS : ((gateS K d L : ℕ) : ℝ) ≤ 3200 * (κ ^ 2 * q ^ 3) := by
    unfold gateS gateE; push_cast
    have hκq : κ ≤ κ * q := by nlinarith
    have hqκ : q ≤ κ * q := by nlinarith
    have h0 : (K : ℝ) + 6 * d + 8 ≤ 15 * (κ * q) := by linarith
    have h1 : ((K : ℝ) + 6 * d + 8) * q + 1 ≤ 16 * κ * q ^ 2 := by
      have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ q by linarith)
      nlinarith
    have h2 : (K : ℝ) + d + 1 ≤ 2 * (κ * q) := by linarith
    calc 100 * ((K : ℝ) + d + 1) * (((K : ℝ) + 6 * d + 8) * q + 1)
        ≤ 100 * (2 * (κ * q)) * (16 * κ * q ^ 2) := by gcongr
      _ = 3200 * (κ ^ 2 * q ^ 3) := by ring
  have e : ((sp1 K d L + b1 K d L : ℕ) : ℝ) = 20 * κ * q + (2 * L + 3) + K * d ^ 2 +
      (1 + K * d ^ 2) + lapS K L + lapB d L + lapS K L + lapB d L + gateS K d L + (L + 2) +
      gateS K d L + (L + 2) + (1 + ((2 * L + 2) + K * d ^ 2) + 2 * ((d + 1) * q) + (L + 2)) := by
    unfold sp1 b1; push_cast; ring
  rw [e]
  have hdq : ((d : ℝ) + 1) * q ≤ q * q := by gcongr; linarith
  nlinarith

/-- **Step 1's time is polylogarithmic**: `≤ 2^23 (C+1)³ (lg N + 1)^{C+14}`. -/
theorem poly_time (K d L : ℕ) (hd : d ≤ L) :
    ((110000 * K * L ^ 4 + K * d ^ 5 + 2 * lapT K L + 2 * gateT K d L : ℕ) : ℝ) ≤
      2 ^ 23 * ((K : ℝ) + 1) ^ 3 * ((L : ℝ) + 1) ^ (K + 14) := by
  have hd' : (d : ℝ) ≤ L := by exact_mod_cast hd
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set κ : ℝ := (K : ℝ) + 1 with hκdef
  set q : ℝ := (L : ℝ) + 1 with hqdef
  have hκ : 1 ≤ κ := by linarith
  have hq : 1 ≤ q := by linarith
  set Y := κ ^ 3 * q ^ (K + 14)
  have m1 : κ ^ 1 * q ^ 4 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m2 : κ ^ 1 * q ^ 5 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  have m3 : κ ^ 3 * q ^ 5 ≤ Y := mono_le hκ hq (by norm_num) (by omega)
  simp only [pow_one] at m1 m2
  have t1 : (K : ℝ) * (L : ℝ) ^ 4 ≤ κ * q ^ 4 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hL0 (by linarith) 4) (by positivity) (by linarith)
  have t2 : (K : ℝ) * (d : ℝ) ^ 5 ≤ κ * q ^ 5 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hd0 (by linarith) 5) (by positivity) (by linarith)
  have t3 : ((lapT K L : ℕ) : ℝ) ≤ 2 ^ 20 * Y := by
    unfold lapT; push_cast
    have tL : (L : ℝ) ^ (K + 14) ≤ q ^ (K + 14) := pow_le_pow_left₀ hL0 (by linarith) _
    have := mul_le_mul_of_nonneg_left tL (show (0 : ℝ) ≤ 2 ^ 20 * κ ^ 3 by positivity)
    nlinarith
  have t4 : ((gateT K d L : ℕ) : ℝ) ≤ 67500 * (κ ^ 3 * q ^ 5) := by
    unfold gateT gateE; push_cast
    have hκq : κ ≤ κ * q := by nlinarith
    have hqκ : q ≤ κ * q := by nlinarith
    have h0 : (K : ℝ) + 6 * d + 8 ≤ 15 * (κ * q) := by linarith
    have h1 : ((K : ℝ) + 6 * d + 8) * q ≤ 15 * κ * q ^ 2 := by
      have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ q by linarith)
      nlinarith
    have h1' : 0 ≤ ((K : ℝ) + 6 * d + 8) * q := by positivity
    have h2 : (((K : ℝ) + 6 * d + 8) * q) ^ 2 ≤ (15 * κ * q ^ 2) ^ 2 :=
      pow_le_pow_left₀ h1' h1 2
    have h3 : (K : ℝ) * (((K : ℝ) + 6 * d + 8) * q) ^ 2 ≤ κ * (15 * κ * q ^ 2) ^ 2 :=
      mul_le_mul (by linarith) h2 (by positivity) (by linarith)
    have h4 : (d : ℝ) + 2 ≤ 3 * q := by linarith
    calc 100 * ((d : ℝ) + 2) * ((K : ℝ) * (((K : ℝ) + 6 * d + 8) * q) ^ 2)
        ≤ 100 * (3 * q) * (κ * (15 * κ * q ^ 2) ^ 2) := by gcongr
      _ = 67500 * (κ ^ 3 * q ^ 5) := by ring
  push_cast
  nlinarith

/-- **Steps 1–2 use `≤ L_N(1/3, 19)` space** for large `N` (PDF p. 47: "Step 1 uses
`(ln N)^{O(1)}` space; Step 2 uses `O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space"): the total
is `≤ c (C+1)³ (lg N + 1)^{C+14} L_N(1/3, 18)`. -/
theorem ev_sp (K : ℕ) : EvParams fun P =>
    sp1 K P.d (lg P.N) + (b1 K P.d (lg P.N) + sp2 K P) ≤ ⌈L13 P.N 19⌉₊ := by
  refine (Params.evLargeN.and (ev_poly (c := (2 ^ 23 + 12 * exp 20) * ((K : ℝ) + 1) ^ 3)
    (by positivity) (K + 14) (show (18 : ℝ) < 19 by norm_num))).mono fun P hP ⟨hL, h⟩ => ?_
  have hb := numBase hP hL
  obtain ⟨hBE, hch, hXu, hX, hq, hd, hB⟩ := terms_le hb
  have hdL := d_two_le_lg hP hL
  have hpoly := poly_sp K P.d (lg P.N) (by omega)
  have h4 : (⌊L13 P.N 4⌋₊ : ℝ) ≤ L13 P.N 18 :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.2 (by nlinarith [hb.lam_nonneg]))
  have e : ((sp1 K P.d (lg P.N) + (b1 K P.d (lg P.N) + sp2 K P) : ℕ) : ℝ) =
      ((sp1 K P.d (lg P.N) + b1 K P.d (lg P.N) : ℕ) : ℝ) + (K : ℝ) * P.d * P.B * lg P.N +
      BE P.d P.B (lg P.N) + 2 * (⌊L13 P.N 4⌋₊ : ℝ) + 2 * (1 + (Lch P : ℝ) * (2 * P.Kch + 3)) +
      20 * ((lg (Xu P) : ℝ) + 1 + 1) * ((K : ℝ) + 1) + 2 * ((lg (Xu P) : ℝ) + 1) := by
    unfold sp2 bch capS rmB; push_cast; ring
  have hfin : ((sp1 K P.d (lg P.N) + (b1 K P.d (lg P.N) + sp2 K P) : ℕ) : ℝ) ≤ L13 P.N 19 := by
    rw [e]
    refine le_trans ?_ h
    set q : ℝ := (lg P.N : ℝ) + 1
    set X := L13 P.N 18
    set κ : ℝ := (K : ℝ) + 1
    have hκ : 1 ≤ κ := by have := Nat.cast_nonneg (α := ℝ) K; linarith
    have hq1 : 1 ≤ q := by linarith
    set Y := κ ^ 3 * q ^ (K + 14) * X
    have m0 : κ ^ 3 * q ^ (K + 14) ≤ Y := by
      have : 0 ≤ κ ^ 3 * q ^ (K + 14) := by positivity
      nlinarith
    have mq2 : κ ^ 0 * q ^ 2 ≤ κ ^ 3 * q ^ (K + 14) := mono_le hκ hq1 (by norm_num) (by omega)
    have mq1 : κ ^ 1 * q ^ 1 ≤ κ ^ 3 * q ^ (K + 14) := mono_le hκ hq1 (by norm_num) (by omega)
    have mq3 : κ ^ 1 * q ^ 2 ≤ κ ^ 3 * q ^ (K + 14) := mono_le hκ hq1 (by norm_num) (by omega)
    simp only [pow_zero, one_mul, pow_one] at mq2 mq1 mq3
    have hX0 : 0 ≤ X := by linarith
    have y1 : q ^ 2 * X ≤ Y := by unfold Y; gcongr
    have y2 : κ * q ^ 2 * X ≤ Y := by unfold Y; gcongr
    have y3 : κ * q ≤ Y := by nlinarith
    have y4 : X ≤ Y := by
      have : 1 ≤ κ ^ 3 * q ^ (K + 14) := le_trans (by nlinarith) mq1
      nlinarith
    have hK : (K : ℝ) ≤ κ := by linarith
    have hL : (lg P.N : ℝ) ≤ q := by linarith
    have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ lg P.N := Nat.cast_nonneg _
    have tKdBL : (K : ℝ) * P.d * P.B * lg P.N ≤ κ * q * (2 * exp 20 * X) * q := by
      have hB' : (P.B : ℝ) ≤ 2 * exp 20 * X := by linarith
      gcongr
    have tK2 : κ * q * (2 * exp 20 * X) * q = 2 * exp 20 * (κ * q ^ 2 * X) := by ring
    have tcap : 20 * ((lg (Xu P) : ℝ) + 1 + 1) * κ ≤ 20 * (100 * q) * κ := by
      gcongr; linarith
    have tcap' : 20 * (100 * q) * κ = 2000 * (κ * q) := by ring
    have he : (0 : ℝ) ≤ exp 20 := (exp_pos _).le
    have hpoly' : ((sp1 K P.d (lg P.N) + b1 K P.d (lg P.N) : ℕ) : ℝ) ≤
        2 ^ 22 * (κ ^ 3 * q ^ (K + 14)) := by
      have := hpoly; simp only [κ, q] at this ⊢; linarith
    have hYe : (2 ^ 23 + 12 * exp 20) * κ ^ 3 * q ^ (K + 14) * X =
        (2 ^ 23 + 12 * exp 20) * Y := by unfold Y; ring
    rw [hYe]
    have hY1 : 1 ≤ Y := le_trans hX y4
    have p1 := mul_le_mul_of_nonneg_left y2 he
    have p2 := mul_le_mul_of_nonneg_left y1 he
    have hq2 : q ≤ Y := le_trans (le_mul_of_one_le_left (by linarith) hκ) y3
    linarith
  have := hfin.trans (Nat.le_ceil _)
  exact Nat.cast_le.1 this

/-- **Steps 1–2 take `≤ L_N(1/3, 37)` expected time** for large `N` (PDF p. 48: "enumerating
`F_ι(B)` uses `O(dB²(ln N)²) ≤ L_N(1/3, 36.5)`; character sampling in Step 2 uses
`≤ L_N(1/3, 8)` (Lemma 5.1(3)); total `≤ L_N(1/3, 37)`"). -/
theorem ev_time (K : ℕ) : EvParams fun P =>
    ((110000 * K * lg P.N ^ 4 + K * P.d ^ 5 + 2 * lapT K (lg P.N) +
    2 * gateT K P.d (lg P.N) + K * P.d * P.B ^ 2 * lg P.N ^ 2 + capT K P : ℕ) : ℝ) +
    L13 P.N 7 ≤ L13 P.N 37 := by
  refine (Params.evLargeN.and (ev_poly (c := (2 ^ 24 + 4 * exp 20 ^ 2) * ((K : ℝ) + 1) ^ 3)
    (by positivity) (K + 14) (show (36 : ℝ) < 37 by norm_num))).mono fun P hP ⟨hL, h⟩ => ?_
  have hb := numBase hP hL
  obtain ⟨-, -, hXu, hX, hq, hd, hB⟩ := terms_le hb
  have hdL := d_two_le_lg hP hL
  have hpoly := poly_time K P.d (lg P.N) (by omega)
  have h7 : L13 P.N 7 ≤ L13 P.N 36 := exp_le_exp.2 (by nlinarith [hb.lam_nonneg])
  have hX2 : L13 P.N 18 * L13 P.N 18 = L13 P.N 36 := by rw [L13_mul]; norm_num
  have e : ((110000 * K * lg P.N ^ 4 + K * P.d ^ 5 + 2 * lapT K (lg P.N) +
      2 * gateT K P.d (lg P.N) + K * P.d * P.B ^ 2 * lg P.N ^ 2 + capT K P : ℕ) : ℝ) =
      ((110000 * K * lg P.N ^ 4 + K * P.d ^ 5 + 2 * lapT K (lg P.N) +
        2 * gateT K P.d (lg P.N) : ℕ) : ℝ) + (K : ℝ) * P.d * (P.B : ℝ) ^ 2 * (lg P.N : ℝ) ^ 2 +
      7 * ((K : ℝ) * ((lg (Xu P) : ℝ) + 1) ^ 2) := by
    unfold capT; push_cast; ring
  rw [e]
  refine le_trans ?_ h
  set q : ℝ := (lg P.N : ℝ) + 1
  set X := L13 P.N 18
  set κ : ℝ := (K : ℝ) + 1
  have hκ : 1 ≤ κ := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hq1 : 1 ≤ q := by linarith
  have hX36 : 1 ≤ L13 P.N 36 := one_le_L13 hb (by norm_num)
  set Y := κ ^ 3 * q ^ (K + 14) * L13 P.N 36
  have mq3 : κ ^ 1 * q ^ 3 ≤ κ ^ 3 * q ^ (K + 14) := mono_le hκ hq1 (by norm_num) (by omega)
  have mq2 : κ ^ 1 * q ^ 2 ≤ κ ^ 3 * q ^ (K + 14) := mono_le hκ hq1 (by norm_num) (by omega)
  simp only [pow_one] at mq3 mq2
  have m0 : κ ^ 3 * q ^ (K + 14) ≤ Y := by
    have : 0 ≤ κ ^ 3 * q ^ (K + 14) := by positivity
    nlinarith
  have hX0 : 0 ≤ L13 P.N 36 := by linarith
  have y1 : κ * q ^ 3 * L13 P.N 36 ≤ Y := by unfold Y; gcongr
  have y2 : κ * q ^ 2 ≤ Y := by nlinarith
  have y3 : L13 P.N 36 ≤ Y := by
    have : 1 ≤ κ ^ 3 * q ^ (K + 14) := le_trans (by nlinarith) mq2
    nlinarith
  have hK : (K : ℝ) ≤ κ := by linarith
  have hL : (lg P.N : ℝ) ≤ q := by linarith
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ P.B := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ lg P.N := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ exp 20 := (exp_pos _).le
  have tB : (K : ℝ) * P.d * (P.B : ℝ) ^ 2 * (lg P.N : ℝ) ^ 2 ≤
      κ * q * (2 * exp 20 * X) ^ 2 * q ^ 2 := by
    have hB' : (P.B : ℝ) ≤ 2 * exp 20 * X := by linarith
    gcongr
  have tB' : κ * q * (2 * exp 20 * X) ^ 2 * q ^ 2 = 4 * exp 20 ^ 2 * (κ * q ^ 3 * L13 P.N 36) := by
    rw [← hX2]; ring
  have tcap : 7 * ((K : ℝ) * ((lg (Xu P) : ℝ) + 1) ^ 2) ≤ 7 * (κ * (100 * q) ^ 2) := by
    have h0 : (0 : ℝ) ≤ (lg (Xu P) : ℝ) + 1 := by positivity
    gcongr; linarith
  have tcap' : 7 * (κ * (100 * q) ^ 2) = 70000 * (κ * q ^ 2) := by ring
  have hpoly' : ((110000 * K * lg P.N ^ 4 + K * P.d ^ 5 + 2 * lapT K (lg P.N) +
      2 * gateT K P.d (lg P.N) : ℕ) : ℝ) ≤ 2 ^ 23 * (κ ^ 3 * q ^ (K + 14)) := by
    have := hpoly; simp only [κ, q] at this ⊢; linarith
  have hYe : (2 ^ 24 + 4 * exp 20 ^ 2) * κ ^ 3 * q ^ (K + 14) * L13 P.N 36 =
      (2 ^ 24 + 4 * exp 20 ^ 2) * Y := by unfold Y; ring
  rw [hYe]
  have p1 := mul_le_mul_of_nonneg_left y1 (sq_nonneg (exp 20))
  linarith

/-- **The numerical facts of Steps 1–2 hold for every large `N`.** -/
theorem ev_setupNums (prim : Primitives) : EvParams (SetupNums prim) :=
  (((ev_Ru.and ev_bits).and (ev_sp prim.C)).and (ev_time prim.C)).mono
    fun _ _ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩

/-! ### Steps 1–2 for `P = Params.ofN N` -/

/-- **Steps 1–2, expected time** (proof of Theorem 1.1, Step 4, PDF p. 48: "Steps 1 and 2: Step 1
uses `(ln N)^{O(1)}` bit operations; enumerating `F_ι(B)` uses `O(dB²(ln N)²) ≤ L_N(1/3, 36.5)`;
character sampling in Step 2 uses `≤ L_N(1/3, 8)` (Lemma 5.1(3)); total `≤ L_N(1/3, 37)`"): for
every large `N` on which `Factor` calls `SingleSplit`, Steps 1–2 take expected time
`≤ L_N(1/3, 37)`, and their `ok` outputs satisfy `SetupOK` almost surely. -/
theorem setupC_tb (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    (PhaseC.setupC prim (Params.ofN N)).TB (ENNReal.ofReal (L13 N 37))
      (fun o => ∀ D, o = .ok D → SetupOK (Params.ofN N) D) := by
  obtain ⟨N₁, h1⟩ := ev_setupFacts hC prim
  obtain ⟨N₂, h2⟩ := ev_setupNums prim
  refine ⟨max N₁ N₂, fun N hN hS => ?_⟩
  have hP := Params.ofN_spec N hS.1
  have hPN : (Params.ofN N).N = N := rfl
  exact setupC_tb_of (h1 _ hP (by rw [hPN]; omega)) (h2 _ hP (by rw [hPN]; omega)) hS.2.2.2.2

/-- **Steps 1–2, space** (proof of Theorem 1.1, Step 2, PDF p. 47: "Step 1 uses `(ln N)^{O(1)}`
space; Step 2 uses `O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space (Lemma 5.1(3))"): for every
large `N` on which `Factor` calls `SingleSplit`, on every coin sequence Steps 1–2 halt in space
`≤ L_N(1/3, 19)`, and their `ok` outputs satisfy `SetupOKAll` (with `R_tot ≤ L_N(1/3, 18.1)`,
p. 47, and `M_cap ≤ L_N(1/3, 21.15)`, p. 49). -/
theorem setupC_sb (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    (PhaseC.setupC prim (Params.ofN N)).SB (⌈L13 N 19⌉₊ : ℕ∞)
      (fun o => ∀ D, o = .ok D → SetupOKAll (Params.ofN N) D) := by
  obtain ⟨N₁, h1⟩ := ev_setupFacts hC prim
  obtain ⟨N₂, h2⟩ := ev_setupNums prim
  refine ⟨max N₁ N₂, fun N hN hS => ?_⟩
  have hP := Params.ofN_spec N hS.1
  have hPN : (Params.ofN N).N = N := rfl
  exact setupC_sb_of (h1 _ hP (by rw [hPN]; omega)) (h2 _ hP (by rw [hPN]; omega)) hS.2.2.2.2

end PhaseC

end IntegerFactorization
