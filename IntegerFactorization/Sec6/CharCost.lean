module

public import IntegerFactorization.Sec6.FlPolyCost
public import IntegerFactorization.Sec6.CharLaw

@[expose] public section

/-!
# Expected time and space of one proposal of the `I_ch` sampler (Lemma 5.1(3), PDF pp. 41–42)

Proof of Lemma 5.1(3) (PDF p. 42): "Certify `ℓ` prime deterministically by AKS (Section 2.1) in
`O((log₂ x_ch)¹¹) ≤ L_N(1/3, 6.0)` time and `O((log₂ x_ch)⁷) ≤ L_N(1/3, 3.8)` space […], and
verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃′_ι) = 1` in `𝔽_ℓ[X]` […]. Compute `g(X) := gcd(X^ℓ − X,
f̃_ι(X))` […] and factor `g(X) = ∏(X − s_m)` […] by Cantor–Zassenhaus […]. Output `(ℓ, s_k)` if
`k ≤ r_ℓ`, using deterministic workspace `≤ L_N(1/3, 4)`."

This file composes the charges of one proposal `chProp` (the two capped draws, `ℓ = ⌊x_ch/2⌋ +
1 + v`, AKS, `chPrime`): its expected time and its space on every coin sequence, in terms of a bit
bound `Λ` of every integer it handles (`lg ℓ`, `lg N + 1`, the coefficients of `f̃`), the length
bound `n` of the polynomials (`deg f̃ + 2`) and the Cantor–Zassenhaus cap `T_cz`:

* `Comp.EBnd c e s Q`: `c` is measurable, has expected time `≤ e`, and on every coin sequence
  returns a value in space `≤ s` with a result satisfying `Q`; `EBnd.bind`, `Comp.ebnd_iterate`.
* `ebnd_czRootsC`: Cantor–Zassenhaus root finding, `T_cz` passes of one capped uniform draw and
  one split, then the check by multiplication.
* `ebnd_chProp`: one proposal, expected time `≤ C Λ¹¹ + (n + 7) C Λ² + (T_cz + 1)(C Λ +
  1320 n³ C³ Λ³)` (AKS and the rest) and space `≤ C Λ⁷ + 14 C Λ + 320 n C² Λ`.
-/

namespace IntegerFactorization

open Polynomial MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open FlPoly

namespace Comp

variable {α β : Type}

/-- `c` is measurable, has expected time `≤ e`, and on every coin sequence returns a value in space
`≤ s` with a result satisfying `Q`. -/
def EBnd (c : Comp α) (e : ℝ≥0∞) (s : ℕ) (Q : α → Prop) : Prop :=
  c.Meas ∧ c.expTime ≤ e ∧ ∀ ω, ∃ x k, c ω = some (x, k) ∧ Q x ∧ k.space ≤ s

theorem EBnd.mono {c : Comp α} {e e' : ℝ≥0∞} {s s' : ℕ} {Q Q' : α → Prop} (h : c.EBnd e s Q)
    (he : e ≤ e') (hs : s ≤ s') (hQ : ∀ x, Q x → Q' x) : c.EBnd e' s' Q' :=
  ⟨h.1, h.2.1.trans he, fun ω => by
    obtain ⟨x, k, h1, h2, h3⟩ := h.2.2 ω
    exact ⟨x, k, h1, hQ x h2, h3.trans (by exact_mod_cast hs)⟩⟩

theorem _root_.IntegerFactorization.DetCost.bnd_runSpec {α : Type} [Sized α] {v : α} {t s : ℕ}
    (k : DetCost v t s) : k.runSpec.Bnd t s (fun x => x.1 = v) :=
  fun _ => ⟨⟨v, rfl⟩, ⟨k.time, k.space⟩, rfl, rfl,
    by show (k.time : ℕ∞) ≤ t; exact_mod_cast k.time_le,
    by show (k.space : ℕ∞) ≤ s; exact_mod_cast k.space_le⟩

theorem Bnd.ebnd {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (hm : c.Meas) :
    c.EBnd (t : ℝ≥0∞) s Q :=
  ⟨hm, by simpa using h.expTime_le, fun ω => by
    obtain ⟨x, k, h1, h2, -, h4⟩ := h ω
    exact ⟨x, k, h1, h2, h4⟩⟩

theorem ebnd_pure {a : α} {Q : α → Prop} (h : Q a) : (Comp.pure a).EBnd 0 0 Q :=
  ⟨meas_pure a, by rw [expTime_pure], fun _ => ⟨a, ⟨0, 0⟩, rfl, h, by simp⟩⟩

theorem EBnd.space_le {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q : α → Prop} (h : c.EBnd e s Q)
    (ω : ℕ → Bool) : c.space ω ≤ s := by
  obtain ⟨x, k, h1, -, h3⟩ := h.2.2 ω
  simp only [space, h1, Option.elim_some]; exact h3

theorem EBnd.out {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q : α → Prop} (h : c.EBnd e s Q)
    (ω : ℕ → Bool) (x : α) (hx : c.out ω = some x) : Q x := by
  obtain ⟨y, k, h1, h2, -⟩ := h.2.2 ω
  simp only [Comp.out, h1, Option.map_some, Option.some.injEq] at hx
  exact hx ▸ h2

/-- Add to `Q` a property every output has. -/
theorem EBnd.and_out {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q Q' : α → Prop} (h : c.EBnd e s Q)
    (h' : ∀ ω x, c.out ω = some x → Q' x) : c.EBnd e s (fun x => Q x ∧ Q' x) :=
  ⟨h.1, h.2.1, fun ω => by
    obtain ⟨x, k, h1, h2, h3⟩ := h.2.2 ω
    exact ⟨x, k, h1, ⟨h2, h' ω x (by simp [Comp.out, h1])⟩, h3⟩⟩

/-- **Expected time and space across a bind**: expected times add (`expTime_bind`); the value
`x` (`≤ b` bits) is held while the continuation runs. -/
theorem EBnd.bind [Sized α] {c : Comp α} {f : α → Comp β} {e₁ e₂ : ℝ≥0∞} {s₁ s₂ b : ℕ}
    {Q : α → Prop} {R : β → Prop} (hc : c.EBnd e₁ s₁ Q) (hfm : ∀ x, (f x).Meas)
    (hf : ∀ x, Q x → Sized.bits x ≤ b ∧ (f x).EBnd e₂ s₂ R) :
    (c >>=ᶜ f).EBnd (e₁ + e₂) (max s₁ (b + s₂)) R := by
  refine ⟨meas_bind hc.1 hfm, ?_, fun ω => ?_⟩
  · rw [expTime_bind hc.1 hfm]
    refine add_le_add hc.2.1 ?_
    calc ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure
        ≤ ∫⁻ _ω, e₂ ∂coinMeasure := lintegral_mono fun ω => by
          obtain ⟨x, k, h1, h2, -⟩ := hc.2.2 ω
          simp only [h1, Option.elim_some]
          exact (hf x h2).2.2.1
      _ = e₂ := by simp
  · obtain ⟨x, k, h1, h2, h3⟩ := hc.2.2 (evens ω)
    obtain ⟨hb, hf'⟩ := hf x h2
    obtain ⟨y, k', g1, g2, g4⟩ := hf'.2.2 (odds ω)
    refine ⟨y, ⟨k.time + k'.time, max k.space (Sized.bits x + k'.space)⟩, ?_, g2, ?_⟩
    · simp [Comp.bind, h1, g1]
    · push_cast; exact max_le_max h3 (add_le_add (Nat.cast_le.2 hb) g4)

/-- **The overwrite loop** (`Comp.iterate`): expected times add over the passes, space is the
maximum over the passes of state + pass (as `bnd_iterate`). -/
theorem ebnd_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (hs : ∀ x s, (step x s).Meas) (ok : γ → Prop) (Inv : List γ → σ → Prop) (e : γ → ℝ≥0∞)
    (S N : ℕ)
    (h : ∀ zs x s, ok x → zs.length < N → Inv zs s →
      ∃ sp, Sized.bits s + sp ≤ S ∧ (step x s).EBnd (e x) sp (Inv (x :: zs))) :
    ∀ (xs zs : List γ) (s : σ), (∀ x ∈ xs, ok x) → zs.length + xs.length ≤ N → Inv zs s →
      (iterate step xs s).EBnd (xs.map e).sum S (Inv (xs.reverse ++ zs))
  | [], zs, s, _, _, hI => by
    rw [iterate_nil]
    exact (ebnd_pure (Q := Inv ([].reverse ++ zs)) (by simpa using hI)).mono (by simp)
      (Nat.zero_le _) fun _ h => h
  | x :: xs, zs, s, hok, hlen, hI => by
    simp only [List.length_cons] at hlen
    obtain ⟨sp, hsp, hb⟩ := h zs x s (hok x (by simp)) (by omega) hI
    have ih : ∀ s', Inv (x :: zs) s' →
        (iterate step xs s').EBnd (xs.map e).sum S (Inv (xs.reverse ++ x :: zs)) :=
      fun s' hs' => ebnd_iterate hs ok Inv e S N h xs (x :: zs) s'
        (fun y hy => hok y (by simp [hy])) (by simp only [List.length_cons]; omega) hs'
    refine ⟨meas_iterate step hs _ _, ?_, fun ω => ?_⟩
    · rw [expTime_iterate_cons step hs, List.map_cons, List.sum_cons]
      refine add_le_add hb.2.1 ?_
      calc ∫⁻ ω, ((step x s) ω).elim 0 (fun p => (iterate step xs p.1).expTime) ∂coinMeasure
          ≤ ∫⁻ _ω, (xs.map e).sum ∂coinMeasure := lintegral_mono fun ω => by
            obtain ⟨s', k, h1, h2, -⟩ := hb.2.2 ω
            simp only [h1, Option.elim_some]
            exact (ih s' h2).2.1
        _ = _ := by simp
    · obtain ⟨s', k, h1, h2, h3⟩ := hb.2.2 (evens ω)
      obtain ⟨y, k', g1, g2, g4⟩ := (ih s' h2).2.2 (odds ω)
      refine ⟨y, ⟨k.time + k'.time, max (Sized.bits s + k.space) k'.space⟩, ?_,
        by simpa using g2, ?_⟩
      · simp [iterate_cons, seqWith_eq, seqRest, h1, g1, overCost]
      · refine max_le ?_ g4
        calc (Sized.bits s : ℕ∞) + k.space ≤ Sized.bits s + sp := add_le_add le_rfl h3
          _ ≤ S := by exact_mod_cast hsp

end Comp

namespace Primitives

variable (prim : Primitives)

/-- **The §2.1 capped uniform draw** (PDF p. 8): expected time and deterministic space
`≤ C lg K`, its result in `≤ C lg K` bits (a cap `T = 0` or `K = 0` times out at no cost). -/
theorem ebnd_drawU (K T : ℕ) :
    (prim.drawU K T).EBnd ((prim.C * lg K : ℕ) : ℝ≥0∞) (prim.C * lg K)
      (fun o => Sized.bits o ≤ prim.C * lg K) := by
  unfold drawU
  split_ifs with h
  · obtain ⟨⟨hm, he, hsp⟩, -, -⟩ := (prim.uniformCapped K T h.1 h.2).2
    refine ⟨hm, he, fun ω => ?_⟩
    obtain ⟨v, hv, hb, hs⟩ := hsp ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨⟨x, k⟩, hx, rfl⟩ := hv
    refine ⟨x, k, hx, hb, ?_⟩
    simpa [Comp.space, hx] using hs
  · refine (Comp.ebnd_pure ?_).mono zero_le (Nat.zero_le _) fun _ h => h
    show 1 + 0 ≤ _
    nlinarith [prim.one_le_C, one_le_lg K]

/-- A §2.1 primitive on integers of `≤ M` bits: time `≤ C M²`, space `≤ C M`, result in
`≤ C M` bits. -/
theorem bnd_primM {α : Type} [Sized α] {v : α} {a b : ℤ} {M : ℕ}
    (k : DetCost v (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b)))
    (ha : ilg a ≤ M) (hb : ilg b ≤ M) :
    k.run.Bnd (prim.C * M ^ 2) (prim.C * M) (· = v) ∧ Sized.bits v ≤ prim.C * M := by
  have hm : max (ilg a) (ilg b) ≤ M := max_le ha hb
  have h2 : prim.C * max (ilg a) (ilg b) ^ 2 ≤ prim.C * M ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
  have h1 : prim.C * max (ilg a) (ilg b) ≤ prim.C * M := Nat.mul_le_mul_left _ hm
  exact ⟨(DetCost.bnd_run k).mono h2 h1 fun _ h => h, k.fits.trans h1⟩

end Primitives

/-! ### Cantor–Zassenhaus root finding -/

namespace FlPoly

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem card_sum_val : ∀ l : List (Finset (ZMod p)),
    Multiset.card ((l.map Finset.val).sum) = (l.map Finset.card).sum
  | [] => by simp
  | S :: l => by simp [card_sum_val l]

omit [Fact p.Prime] in
/-- The parts of the Cantor–Zassenhaus state have `|R|` elements in all. -/
theorem czInv_card {R : Finset (ZMod p)} {Sp Sl : List (Finset (ZMod p))}
    (hsum : ((Sp ++ Sl).map Finset.val).sum = R.val) :
    (Sp.map Finset.card).sum + (Sl.map Finset.card).sum = R.card := by
  have := card_sum_val (Sp ++ Sl)
  rw [hsum, List.map_append, List.sum_append] at this
  exact this.symm

end FlPoly

namespace Primitives

variable (prim : Primitives) {p : ℕ} [Fact p.Prime]

theorem bits_prl_sum (l : List (Finset (ZMod p))) (hl : ∀ S ∈ l, 1 ≤ S.card) :
    ((l.map prl).map Sized.bits).sum ≤ 3 * prim.uS p * (l.map Finset.card).sum := by
  induction l with
  | nil => simp
  | cons S l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hl S List.mem_cons_self
    have h2 := ih fun T hT => hl T (List.mem_cons_of_mem _ hT)
    have h3 := prim.bits_rep_le (prodLin S) (m := S.card + 1) (by rw [length_rep_prodLin])
    have h4 : Sized.bits (prl S) ≤ (S.card + 2) * prim.uS p := by unfold prl; nlinarith
    nlinarith

/-- The Cantor–Zassenhaus state for the root set `R` is stored in `≤ (3|R| + 3) W` bits. -/
theorem bits_czState_le (R : Finset (ZMod p)) (st : CZState) (hI : CZInv R st) :
    Sized.bits (some st) ≤ (3 * R.card + 3) * prim.uS p := by
  obtain ⟨Sp, Sl, rfl, hp2, hl1, hsum⟩ := hI
  have hc := czInv_card hsum
  have h1 := prim.bits_prl_sum Sp fun S hS => by have := hp2 S hS; omega
  have h2 := prim.bits_prl_sum Sl fun S hS => by have := hl1 S hS; omega
  have hW := prim.one_le_uS p
  show 1 + ((((Sp.map prl).map Sized.bits).sum + 1) + (((Sl.map prl).map Sized.bits).sum + 1)) ≤ _
  nlinarith

omit [Fact p.Prime] in
theorem card_le_of_czInv {R S : Finset (ZMod p)} {Sp Sl : List (Finset (ZMod p))}
    (hsum : ((S :: Sp ++ Sl).map Finset.val).sum = R.val) : S.card ≤ R.card := by
  have h : S.val ≤ R.val := by
    rw [← hsum, List.cons_append, List.map_cons, List.sum_cons]
    exact Multiset.le_add_right _ _
  exact Multiset.card_le_card h

/-- **One Cantor–Zassenhaus split** of `G ≠ 0` (stored in `≤ n` entries, `n ≥ 2`):
`(X + u)^m mod G`, `− 1`, a gcd, a division; time `≤ 140 n³ lg(m) U`, space `≤ 44 n W`. -/
theorem bnd_czSplitC {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {G : (ZMod p)[X]} (hG : G ≠ 0)
    (hGn : (rep p G).length ≤ n) {u : ℕ} (hu : u < p) :
    (prim.czSplitC p m (rep p G) u).Bnd (140 * n ^ 3 * lg m * prim.uT p) (44 * n * prim.uS p)
      (fun hq => RL p n hq.1 ∧ RL p n hq.2) := by
  have hu' : (0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < p := ⟨by positivity, by exact_mod_cast hu⟩
  have hX : [(u : ℤ), 1] = rep p (X + Polynomial.C (((u : ℤ)) : ZMod p)) := (rep_X_add_C hu').symm
  have hn1 : 1 ≤ n := by omega
  have hXn : (rep p (X + Polynomial.C (((u : ℤ)) : ZMod p))).length ≤ n := by
    rw [← hX]; simp; omega
  have hGR : RL p n (rep p G) := ⟨(good_rep G).1, hGn⟩
  have h1R : Red p [1] := red_cons.2 ⟨⟨by norm_num, by exact_mod_cast one_lt_p (p := p)⟩, red_nil⟩
  have hW := prim.one_le_uS p
  -- the division and the result
  have hdiv : ∀ h : List ℤ, RL p n h →
      (prim.flDivModC p (rep p G) h >>=ᶜ fun qr => Comp.pure (h, qr.1)).Bnd
        (9 * n ^ 2 * prim.uT p) (14 * n * prim.uS p) (fun hq => RL p n hq.1 ∧ RL p n hq.2) :=
    fun h hh => ((prim.bnd_flDivModC hGR.1 hh.1 hn1 ⟨hGn, hh.2⟩).bind
      (b := (2 * n + 2) * prim.uS p) (t₂ := 0) (s₂ := 0) fun qr hqr => ⟨by
        have h1 := prim.bits_red_le hqr.1.1 hqr.1.2
        have h2 := prim.bits_red_le hqr.2.1 hqr.2.2
        show Sized.bits qr.1 + Sized.bits qr.2 ≤ _
        nlinarith, Comp.bnd_pure ⟨hh, hqr.1⟩⟩).mono (by simp)
      (max_le le_rfl (by nlinarith)) fun _ h => h
  have hgcd : ∀ w₁ : List ℤ, RL p n w₁ →
      (prim.flGcdC p (rep p G) w₁ >>=ᶜ fun h => prim.flDivModC p (rep p G) h >>=ᶜ
        fun qr => Comp.pure (h, qr.1)).Bnd (22 * n ^ 3 * prim.uT p + 9 * n ^ 2 * prim.uT p)
        (18 * n * prim.uS p) (fun hq => RL p n hq.1 ∧ RL p n hq.2) :=
    fun w₁ hw₁ => ((prim.bnd_flGcdC hn1 hGR hw₁).bind (b := (n + 1) * prim.uS p)
      fun h hh => ⟨prim.bits_red_le hh.1 hh.2, hdiv h hh⟩).mono le_rfl
      (max_le le_rfl (by nlinarith)) fun _ h => h
  have hsub : ∀ w : List ℤ, Red p w → w.length ≤ n →
      (prim.flSubC p w [1] >>=ᶜ fun w₁ => prim.flGcdC p (rep p G) w₁ >>=ᶜ fun h =>
        prim.flDivModC p (rep p G) h >>=ᶜ fun qr => Comp.pure (h, qr.1)).Bnd
        (3 * n * prim.uT p + (22 * n ^ 3 * prim.uT p + 9 * n ^ 2 * prim.uT p))
        ((19 * n + 1) * prim.uS p) (fun hq => RL p n hq.1 ∧ RL p n hq.2) :=
    fun w hw hwn => ((prim.bnd_flSubC hw h1R (n := n) ⟨hwn, by simp; omega⟩).bind
      (b := (n + 1) * prim.uS p) fun w₁ hw₁ => ⟨prim.bits_red_le hw₁.1 hw₁.2,
        hgcd w₁ hw₁⟩).mono le_rfl (max_le (by nlinarith) (by nlinarith)) fun _ h => h
  unfold czSplitC
  rw [hX]
  refine ((prim.bnd_flPowModC hn1 _ G hG hXn hGn m).bind (b := (n + 1) * prim.uS p)
    fun w hw => ⟨?_, hsub w (by rw [hw.1]; exact (good_rep _).1) (by omega)⟩).mono ?_ ?_
    fun _ h => h
  · rw [hw.1]; exact prim.bits_rep_le _ (by have := hw.2; rw [hw.1] at this; omega)
  · have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have hl := one_le_lg m
    have e1 : n ^ 2 * lg m ≤ n ^ 3 * lg m := Nat.mul_le_mul_right _ h3
    have e2 : n ^ 3 ≤ n ^ 3 * lg m := Nat.le_mul_of_pos_right _ hl
    have e3 : n ^ 3 * prim.uT p ≤ n ^ 3 * lg m * prim.uT p := Nat.mul_le_mul_right _ e2
    have e4 : n ^ 2 * lg m * prim.uT p ≤ n ^ 3 * lg m * prim.uT p := Nat.mul_le_mul_right _ e1
    have e5 : n * prim.uT p ≤ n ^ 3 * prim.uT p := Nat.mul_le_mul_right _ h2
    have e6 : n ^ 2 * prim.uT p ≤ n ^ 3 * prim.uT p := Nat.mul_le_mul_right _ h3
    nlinarith
  · exact max_le (by nlinarith) (by nlinarith)

theorem meas_czPassCont (m : ℕ) (g₁ : List ℤ) (rest lin : List (List ℤ)) (o : Option ℕ) :
    (match o with
      | none => Comp.pure none
      | some u => if u < p then
          prim.czSplitC p m g₁ u >>=ᶜ fun hq => Comp.pure (some (czNext g₁ rest lin hq))
        else Comp.pure none : Comp (Option CZState)).Meas := by
  rcases o with _ | u
  · exact Comp.meas_pure _
  · simp only
    split_ifs
    · exact Comp.meas_bind (prim.det_czSplitC p m g₁ u).meas fun _ => Comp.meas_pure _
    · exact Comp.meas_pure _

/-- **One pass of the Cantor–Zassenhaus loop** from a state with the invariant for `R`
(`|R| + 1 ≤ n`): one capped uniform draw (§2.1, expected `C lg ℓ`) and one split; space
`≤ C lg ℓ + 44 n W`. -/
theorem ebnd_czPass {n : ℕ} (hn : 2 ≤ n) (T m : ℕ) (R : Finset (ZMod p)) (hRn : R.card + 1 ≤ n)
    (o : Option CZState) (ho : o = none ∨ ∃ st, o = some st ∧ CZInv R st) :
    (prim.czPass p T m () o).EBnd ((prim.C * lg p + 140 * n ^ 3 * lg m * prim.uT p : ℕ) : ℝ≥0∞)
      (prim.C * lg p + 44 * n * prim.uS p)
      (fun o' => o' = none ∨ ∃ st, o' = some st ∧ CZInv R st) := by
  rcases ho with rfl | ⟨st, rfl, hI⟩
  · exact (Comp.ebnd_pure (Q := fun o' : Option CZState => o' = none ∨
      ∃ st, o' = some st ∧ CZInv R st) (Or.inl rfl)).mono zero_le (Nat.zero_le _) fun _ h => h
  have hout : ∀ ω o', (prim.czPass p T m () (some st)).out ω = some o' →
      o' = none ∨ ∃ st', o' = some st' ∧ CZInv R st' := fun ω o' h => by
    rcases prim.czPass_out T m R st hI ω o' h with h | ⟨st', h1, h2, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨st', h1, h2⟩
  refine ((?_ : (prim.czPass p T m () (some st)).EBnd _ _ (fun _ => True)).and_out hout).mono
    le_rfl le_rfl fun _ h => h.2
  obtain ⟨Sp, Sl, rfl, hp2, hl1, hsum⟩ := hI
  rcases Sp with _ | ⟨S, Sp⟩
  · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
  have hSR := card_le_of_czInv hsum
  have hSn : (rep p (prodLin S)).length ≤ n := by rw [length_rep_prodLin]; omega
  have hW := prim.one_le_uS p
  have hlgW : prim.C * lg p ≤ prim.uS p := by
    have := prim.lg_le_kap p; unfold uS; exact Nat.mul_le_mul_left _ this
  simp only [List.map_cons, czPass]
  refine ((prim.ebnd_drawU p T).bind (prim.meas_czPassCont m _ _ _) (b := prim.C * lg p)
    (R := fun _ => True)
    (e₂ := ((140 * n ^ 3 * lg m * prim.uT p : ℕ) : ℝ≥0∞)) (s₂ := 44 * n * prim.uS p)
    fun o ho => ⟨ho, ?_⟩).mono (by push_cast; exact le_rfl) (max_le (by omega) le_rfl)
    fun _ _ => trivial
  rcases o with _ | u
  · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
  · simp only
    split_ifs with hu
    · refine (((prim.bnd_czSplitC hn m (prodLin_monic S).ne_zero hSn hu).bind
        (b := (2 * n + 2) * prim.uS p) (t₂ := 0) (s₂ := 0) fun hq hhq => ⟨?_,
          Comp.bnd_pure trivial⟩).ebnd (Comp.meas_bind (prim.det_czSplitC p m _ u).meas
          fun _ => Comp.meas_pure _)).mono (by simp) (max_le le_rfl (by nlinarith))
          fun _ h => h
      have h1 := prim.bits_red_le hhq.1.1 hhq.1.2
      have h2 := prim.bits_red_le hhq.2.1 hhq.2.2
      show Sized.bits hq.1 + Sized.bits hq.2 ≤ _
      nlinarith
    · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h

omit [Fact p.Prime] in
theorem ent_headD {l : List ℤ} (hl : Red p l) (hp : 0 < p) : Ent p (l.headD 0) := by
  rcases l with _ | ⟨a, l⟩
  · show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < p
    exact ⟨le_rfl, by exact_mod_cast hp⟩
  · exact hl a (by simp)

/-- **After the passes**: the roots of the `k ≤ |R|` linear factors, sorted, and the check by
multiplication; time `≤ 37 n³ U`, space `≤ 30 n W` (`|R| + 1 ≤ n`). -/
theorem bnd_czFinishC {n : ℕ} (hn : 2 ≤ n) (R : Finset (ZMod p)) (hRn : R.card + 1 ≤ n)
    (g : List ℤ) (o : Option CZState) (ho : o = none ∨ ∃ st, o = some st ∧ CZInv R st) :
    (prim.czFinishC p g o).Bnd (37 * n ^ 3 * prim.uT p) (30 * n * prim.uS p) (fun _ => True) := by
  have hp0 : 0 < p := by have := two_le_p (p := p); omega
  have hW := prim.one_le_uS p
  rcases ho with rfl | ⟨st, rfl, hI⟩
  · exact (Comp.bnd_pure trivial).mono (Nat.zero_le _) (Nat.zero_le _) fun _ h => h
  obtain ⟨Sp, Sl, rfl, hp2, hl1, hsum⟩ := hI
  rcases Sp with _ | ⟨S, Sp⟩
  swap
  · exact (Comp.bnd_pure trivial).mono (Nat.zero_le _) (Nat.zero_le _) fun _ h => h
  have hc := czInv_card hsum
  have hk : (Sl.map prl).length ≤ R.card := by
    have : (Sl.map Finset.card).sum = Sl.length := by
      rw [List.map_congr_left (fun S hS => hl1 S hS)]; simp
    simp at hc ⊢; omega
  set k := (Sl.map prl).length with hkdef
  set heads := (Sl.map prl).map fun f => f.headD 0
  have hheads : Red p heads := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    obtain ⟨S, -, rfl⟩ := List.mem_map.1 hf
    exact ent_headD (good_rep _).1 hp0
  have hlen : heads.length = k := by simp [heads, hkdef]
  simp only [List.map_nil, czFinishC]
  refine ((prim.bnd_flMapC (tf := prim.uT p) (sf := prim.uS p) le_rfl heads
    fun a ha => prim.bnd_negModC (natAbs_le_of_red hheads a ha)).bind
    (b := (k + 1) * prim.uS p) (t₂ := k * (9 * (2 * k + 2) ^ 2 * prim.uT p))
    (s₂ := 28 * (k + 1) * prim.uS p + prim.uS p) fun rs hrs => ⟨?_, ?_⟩).mono ?_ ?_ fun _ h => h
  · exact prim.bits_red_le hrs.1 (by rw [hrs.2, hlen])
  · set srt := ((rs.map Int.toNat).insertionSort (· ≤ ·)).map (Nat.cast : ℕ → ℤ)
    have hsrt : Red p srt := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [(List.perm_insertionSort _ _).mem_iff] at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have := hrs.1 c hc
      exact ⟨by positivity, by omega⟩
    have hsl : srt.length ≤ k := by simp [srt, hrs.2, hlen]
    refine ((prim.bnd_flProdLinC hsrt hsl).bind (b := (2 * k + 2) * prim.uS p) (t₂ := 0)
      (s₂ := prim.uS p) fun pr hpr => ⟨prim.bits_red_le hpr.1 (by omega), ?_⟩).mono (by simp)
      ?_ fun _ h => h
    · refine (Comp.bnd_pure (a := decide (pr = g)) (Q := fun _ => True) trivial).bind (b := 1)
        (t₂ := 0) (s₂ := 0)
        (fun ok _ => ⟨le_rfl, Comp.bnd_pure trivial⟩) |>.mono (by simp) (by simp; omega)
        fun _ h => h
    · exact max_le (by nlinarith) (by nlinarith)
  · have hk1 : k + 1 ≤ n := by omega
    have h1 : k ≤ n ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) n]
    have h2 : k * (2 * k + 2) ^ 2 ≤ 4 * n ^ 3 := by
      have : (2 * k + 2) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : k * (2 * k + 2) ^ 2 ≤ n * (2 * n) ^ 2 := Nat.mul_le_mul (by omega) this
      nlinarith
    have e1 := Nat.mul_le_mul_right (prim.uT p) h1
    have e2 := Nat.mul_le_mul_right (prim.uT p) h2
    nlinarith
  · have hk1 : k + 1 ≤ n := by omega
    have := Nat.mul_le_mul_right (prim.uS p) hk1
    exact max_le (by nlinarith) (by nlinarith)

/-- **Cantor–Zassenhaus root finding** of `∏_{s ∈ R}(X − s)` (`|R| + 1 ≤ n`, `n ≥ 2`): `T_cz`
passes of expected time `≤ C lg ℓ + 140 n³ lg(m) U` each, then `≤ 37 n³ U`; space
`≤ C lg ℓ + 47 n W`. -/
theorem ebnd_czRootsC {n : ℕ} (hn : 2 ≤ n) (T m Tcz : ℕ) (R : Finset (ZMod p))
    (hRn : R.card + 1 ≤ n) :
    (prim.czRootsC p T m Tcz (prl R)).EBnd
      ((Tcz * (prim.C * lg p + 140 * n ^ 3 * lg m * prim.uT p) + 37 * n ^ 3 * prim.uT p : ℕ) :
        ℝ≥0∞) (prim.C * lg p + 47 * n * prim.uS p) (fun _ => True) := by
  have hW := prim.one_le_uS p
  set I : Option CZState → Prop := fun o => o = none ∨ ∃ st, o = some st ∧ CZInv R st
  have hbits : ∀ o, I o → Sized.bits o ≤ 3 * n * prim.uS p := by
    rintro o (rfl | ⟨st, rfl, hI⟩)
    · show 1 + 0 ≤ _; nlinarith
    · have := prim.bits_czState_le R st hI
      have h3 : (3 * R.card + 3) * prim.uS p ≤ 3 * n * prim.uS p :=
        Nat.mul_le_mul_right _ (by omega)
      exact this.trans h3
  have hloop := Comp.ebnd_iterate (step := prim.czPass p T m)
    (fun x o => (prim.det_czPass_meas T m x o).1) (fun _ => True) (fun _ o => I o)
    (fun _ => ((prim.C * lg p + 140 * n ^ 3 * lg m * prim.uT p : ℕ) : ℝ≥0∞))
    (3 * n * prim.uS p + (prim.C * lg p + 44 * n * prim.uS p)) Tcz
    (fun zs x o _ _ ho => ⟨_, Nat.add_le_add_right (hbits o ho) _,
      prim.ebnd_czPass hn T m R hRn o ho⟩) (List.replicate Tcz ()) [] _ (fun _ _ => trivial)
    (by simp) (Or.inr ⟨_, rfl, czInit_inv R⟩)
  unfold czRootsC
  refine (hloop.bind (fun o => (prim.det_czFinishC p (prl R) o).meas) (b := 3 * n * prim.uS p)
    (e₂ := ((37 * n ^ 3 * prim.uT p : ℕ) : ℝ≥0∞)) (s₂ := 30 * n * prim.uS p) fun o ho =>
    ⟨hbits o ho, (prim.bnd_czFinishC hn R hRn _ o ho).ebnd
      (prim.det_czFinishC p _ o).meas⟩).mono ?_ (max_le (by nlinarith) (by nlinarith)) fun _ h => h
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-! ### One proposal -/

/-- The bits of the Cantor–Zassenhaus output (`none` or the sorted roots, `≤ n` naturals `< ℓ`). -/
theorem bits_czOut_le (R : Finset (ZMod p)) {n : ℕ} (hRn : R.card ≤ n) (o : Option (List ℕ))
    (ho : o = none ∨ o = some (czTarget R)) : Sized.bits o ≤ (n + 2) * prim.uS p := by
  have hW := prim.one_le_uS p
  have h2 : 2 * lg p ≤ prim.uS p := by
    have := prim.lg_le_kap p; have := prim.kap_le_uS p; unfold kap at *; nlinarith [prim.one_le_C]
  rcases ho with rfl | rfl
  · show 1 + 0 ≤ _; nlinarith
  · have hs : ∀ x ∈ czTarget R, Sized.bits x ≤ prim.uS p := by
      intro x hx
      rw [mem_czTarget] at hx
      obtain ⟨a, -, rfl⟩ := hx
      have h1 : (ZMod.val a).size ≤ lg p :=
        (Nat.size_le_size (ZMod.val_lt a).le).trans (le_max_right _ _)
      show (ZMod.val a).size + 1 ≤ _
      have := one_le_lg p
      omega
    have hl : (czTarget R).length ≤ n := by rw [length_czTarget]; exact hRn
    have hsum := List.sum_le_length_nsmul ((czTarget R).map Sized.bits) (prim.uS p) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hs x hx)
    simp only [List.length_map, smul_eq_mul] at hsum
    show 1 + (((czTarget R).map Sized.bits).sum + 1) ≤ _
    nlinarith

theorem ilg_two_le {Λ : ℕ} (h : 2 ≤ Λ) : ilg (2 : ℤ) ≤ Λ := by
  have : ilg (2 : ℤ) = 2 := by decide
  omega

theorem lg_two_mul_le (N : ℕ) : lg (2 * N) ≤ lg N + 1 := by
  unfold lg
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : (2 * N).size ≤ N.size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self N
      omega
    omega

/-- The time count of `chPrime` (the sum of its steps, `lg ℓ ≤ Λ`). -/
theorem chPrime_time_arith (C Λ lgl n U Tcz : ℕ) (hl : lgl ≤ Λ) (hn : 1 ≤ n) (hΛ : 1 ≤ Λ) :
    C * Λ ^ 2 + (C * Λ ^ 2 + (n * (C * Λ ^ 2) + (n * (2 * U) + (22 * n ^ 3 * U +
      (106 * n ^ 2 * lgl * U + (3 * n * U + (22 * n ^ 3 * U + (C * Λ ^ 2 + (C * Λ ^ 2 +
      (Tcz * (C * lgl + 140 * n ^ 3 * lgl * U) + 37 * n ^ 3 * U)))))))))) ≤
      (n + 4) * (C * Λ ^ 2) + (Tcz + 1) * (C * Λ + 330 * n ^ 3 * Λ * U) := by
  have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have e1 : n * U ≤ n ^ 3 * Λ * U := by
    have : n ≤ n ^ 3 * Λ := h1.trans (Nat.le_mul_of_pos_right _ hΛ)
    exact Nat.mul_le_mul_right _ this
  have e2 : n ^ 3 * U ≤ n ^ 3 * Λ * U :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hΛ)
  have e3 : n ^ 2 * lgl * U ≤ n ^ 3 * Λ * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 hl)
  have e4 : n ^ 3 * lgl * U ≤ n ^ 3 * Λ * U :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
  have e5 : Tcz * (C * lgl + 140 * n ^ 3 * lgl * U) ≤ Tcz * (C * Λ + 330 * n ^ 3 * Λ * U) := by
    gcongr; omega
  nlinarith

/-- The space count of `chPrime` (`C lg ℓ ≤ C Λ`, `n ≥ 1`). -/
theorem chPrime_space_arith (c cl n W : ℕ) (hl : cl ≤ c) (hn : 1 ≤ n) :
    c + c + (c + c + ((n + 2) * W + c + (n + 1) * W + ((n + 4) * W + (n + 1) * W +
      (18 * n * W + (n + 1) * W + (42 * n * W + (n + 1) * W + ((2 * n + 4) * W + (n + 1) * W +
      (18 * n * W + (n + 1) * W + (c + c + (c + c + (cl + 47 * n * W)))))))))) ≤
      10 * c + 160 * n * W := by
  have : W ≤ n * W := Nat.le_mul_of_pos_left W hn
  nlinarith

theorem det_flRedC (l : List ℤ) : (prim.flRedC p l).Det := by det_tac
theorem det_flDerivC (l : List ℤ) : (prim.flDerivC p l).Det := by det_tac
theorem det_flGcdC (a b : List ℤ) : (prim.flGcdC p a b).Det := by det_tac
theorem det_flPowModC (b : List ℤ) (e : ℕ) (g : List ℤ) : (prim.flPowModC p b e g).Det := by
  det_tac
theorem det_flSubC (a b : List ℤ) : (prim.flSubC p a b).Det := by det_tac

/-- Measurability of the computations of the proposal (every step is a §2.1 primitive, a routine
of `FlPolyComp`, Cantor–Zassenhaus, `pure`, or a bind of these). -/
macro "meas_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply Comp.meas_pure
  | with_reducible apply DetCost.meas_run
  | with_reducible apply Primitives.meas_subC
  | with_reducible apply Primitives.meas_czRootsC
  | (with_reducible apply Comp.Det.meas; with_reducible apply Primitives.det_flRedC)
  | (with_reducible apply Comp.Det.meas; with_reducible apply Primitives.det_flDerivC)
  | (with_reducible apply Comp.Det.meas; with_reducible apply Primitives.det_flGcdC)
  | (with_reducible apply Comp.Det.meas; with_reducible apply Primitives.det_flPowModC)
  | (with_reducible apply Comp.Det.meas; with_reducible apply Primitives.det_flSubC)
  | with_reducible apply Comp.meas_bind
  | (intro _)
  | split))

/-- **The steps after AKS** (PDF p. 42: "verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃′_ι) = 1` in
`𝔽_ℓ[X]` […]. Compute `g(X) := gcd(X^ℓ − X, f̃_ι(X))` […] and factor `g(X) = ∏(X − s_m)` […] by
Cantor–Zassenhaus"), for a prime `ℓ ≥ n`, `f̃` monic with `deg f̃ + 2 ≤ n`, every integer of `≤ Λ`
bits: the sum of the steps' charges (`chPrime_time_arith`), expected time
`≤ (n + 4) C Λ² + (T_cz + 1)(C Λ + 330 n³ Λ U)`, space `≤ 10 C Λ + 160 n W`. -/
theorem ebnd_chPrime (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) (ℓ : ℕ) [Fact ℓ.Prime]
    (k : ℕ) {n Λ : ℕ} (hdn : f.natDegree + 2 ≤ n) (hnℓ : n ≤ ℓ) (hΛN : lg P.N + 1 ≤ Λ)
    (hΛℓ : lg ℓ ≤ Λ) (hΛf : ∀ a ∈ repZ f, ilg a ≤ Λ) :
    (prim.chPrime P Tcz (repZ f) ℓ k).EBnd
      (((n + 4) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ + 330 * n ^ 3 * Λ * prim.uT ℓ) :
        ℕ) : ℝ≥0∞) (10 * (prim.C * Λ) + 160 * n * prim.uS ℓ) (fun _ => True) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hW := prim.one_le_uS ℓ
  have hΛ2 : 2 ≤ Λ := by have := one_le_lg P.N; omega
  have hCl : prim.C * lg ℓ ≤ prim.C * Λ := Nat.mul_le_mul_left _ hΛℓ
  have hfb0 : f.map (Int.castRingHom (ZMod ℓ)) ≠ 0 := (hf.map _).ne_zero
  have hRn : (rootsF f ℓ).card + 1 ≤ n := by
    have : (rootsF f ℓ).card ≤ f.natDegree := card_rootsF_le f hf ℓ
    omega
  have hlenZ : (repZ f).length ≤ n := by simp [repZ]; omega
  have hfbn : (rep ℓ (f.map (Int.castRingHom (ZMod ℓ)))).length ≤ n := by
    rw [length_rep hfb0, hf.natDegree_map]; omega
  have hXn : (rep ℓ (X : (ZMod ℓ)[X])).length ≤ n := by rw [rep_X]; simp; omega
  have hm2 : ilg (2 : ℤ) ≤ Λ := ilg_two_le hΛ2
  have hmN : ilg (P.N : ℤ) ≤ Λ := by rw [ilg_natCast]; omega
  have hm2N : ilg (2 * (P.N : ℤ)) ≤ Λ := by
    have : ilg (2 * (P.N : ℤ)) = lg (2 * P.N) := by
      rw [show (2 * (P.N : ℤ)) = ((2 * P.N : ℕ) : ℤ) by push_cast; ring, ilg_natCast]
    rw [this]; have := lg_two_mul_le P.N; omega
  have hml : ilg (ℓ : ℤ) ≤ Λ := by rw [ilg_natCast]; exact hΛℓ
  have hm1 : ilg (-1 : ℤ) ≤ Λ := by
    have : ilg (-1 : ℤ) = 1 := by decide
    omega
  have hml1 : ilg ((ℓ : ℤ) + -1) ≤ Λ := by
    have hℓ1 := (Fact.out : ℓ.Prime).one_lt
    have : ((ℓ : ℤ) + -1).natAbs ≤ ℓ := by omega
    exact (lg_mono this).trans hΛℓ
  -- the time and the space of the suffixes (sums of the steps' charges)
  obtain ⟨E9, hE9⟩ : ∃ x, x = Tcz * (prim.C * lg ℓ + 140 * n ^ 3 * lg ℓ * prim.uT ℓ) +
    37 * n ^ 3 * prim.uT ℓ := ⟨_, rfl⟩
  obtain ⟨E8, hE8⟩ : ∃ x, x = prim.C * Λ ^ 2 + E9 := ⟨_, rfl⟩
  obtain ⟨E7, hE7⟩ : ∃ x, x = prim.C * Λ ^ 2 + E8 := ⟨_, rfl⟩
  obtain ⟨E6, hE6⟩ : ∃ x, x = 22 * n ^ 3 * prim.uT ℓ + E7 := ⟨_, rfl⟩
  obtain ⟨E5, hE5⟩ : ∃ x, x = 3 * n * prim.uT ℓ + E6 := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ x, x = 106 * n ^ 2 * lg ℓ * prim.uT ℓ + E5 := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ x, x = 22 * n ^ 3 * prim.uT ℓ + E4 := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x, x = n * (2 * prim.uT ℓ) + E3 := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ x, x = n * (prim.C * Λ ^ 2) + E2 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ x, x = prim.C * Λ ^ 2 + E1 := ⟨_, rfl⟩
  obtain ⟨S9, hS9⟩ : ∃ x, x = prim.C * lg ℓ + 47 * n * prim.uS ℓ := ⟨_, rfl⟩
  obtain ⟨S8, hS8⟩ : ∃ x, x = prim.C * Λ + prim.C * Λ + S9 := ⟨_, rfl⟩
  obtain ⟨S7, hS7⟩ : ∃ x, x = prim.C * Λ + prim.C * Λ + S8 := ⟨_, rfl⟩
  obtain ⟨S6, hS6⟩ : ∃ x, x = 18 * n * prim.uS ℓ + (n + 1) * prim.uS ℓ + S7 := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ x, x = (2 * n + 4) * prim.uS ℓ + (n + 1) * prim.uS ℓ + S6 := ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ x, x = 42 * n * prim.uS ℓ + (n + 1) * prim.uS ℓ + S5 := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ x, x = 18 * n * prim.uS ℓ + (n + 1) * prim.uS ℓ + S4 := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ x, x = (n + 4) * prim.uS ℓ + (n + 1) * prim.uS ℓ + S3 := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ x, x = (n + 2) * prim.uS ℓ + prim.C * Λ + (n + 1) * prim.uS ℓ + S2 :=
    ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ x, x = prim.C * Λ + prim.C * Λ + S1 := ⟨_, rfl⟩
  have hS9b : (n + 2) * prim.uS ℓ ≤ S9 := by
    have : (n + 2) * prim.uS ℓ ≤ 47 * n * prim.uS ℓ := Nat.mul_le_mul_right _ (by omega)
    omega
  -- a bind step: time `t` and space `s` of the step, `b` bits held
  have step : ∀ {α : Type} [Sized α] {c : Comp α} {g : α → Comp (Option (Option (ℕ × ℕ)))}
      {t s b E' S' : ℕ} {Q : α → Prop}, c.Bnd t s Q → c.Meas → (∀ x, (g x).Meas) →
      (∀ x, Q x → Sized.bits x ≤ b ∧ (g x).EBnd (E' : ℝ≥0∞) S' (fun _ => True)) →
      (c >>=ᶜ g).EBnd ((t + E' : ℕ) : ℝ≥0∞) (s + b + S') (fun _ => True) :=
    fun hc hcm hgm hg => ((hc.ebnd hcm).bind hgm hg).mono (by push_cast; exact le_rfl)
      (max_le (by omega) (by omega)) fun _ h => h
  -- Cantor–Zassenhaus and the output
  have hcz : ∀ m : ℕ, m ≤ ℓ →
      (prim.czRootsC ℓ P.Tel m Tcz (prl (rootsF f ℓ)) >>=ᶜ fun o => Comp.pure (match o with
        | none => none
        | some srt => some (if h : k < srt.length then some (ℓ, srt[k]) else none))).EBnd
        (E9 : ℝ≥0∞) S9 (fun _ => True) := by
    intro m hm
    have hlm : lg m ≤ lg ℓ := lg_mono hm
    have hcz0 := (prim.ebnd_czRootsC hn2 P.Tel m Tcz (rootsF f ℓ) hRn).and_out
      (Q' := fun o => o = none ∨ o = some (czTarget (rootsF f ℓ))) fun ω o h => by
        rcases prim.czRootsC_out P.Tel m Tcz (rootsF f ℓ) ω with e | e <;> rw [e] at h <;>
          cases h
        · exact Or.inl rfl
        · exact Or.inr rfl
    refine (hcz0.bind (fun _ => Comp.meas_pure _) (b := (n + 2) * prim.uS ℓ) (e₂ := 0)
      (s₂ := 0) fun o ho => ⟨prim.bits_czOut_le _ (by omega) o ho.2,
        Comp.ebnd_pure trivial⟩).mono ?_ (max_le (le_of_eq hS9.symm) (by simpa using hS9b))
      fun _ h => h
    simp only [add_zero]
    have e1 : n ^ 3 * lg m * prim.uT ℓ ≤ n ^ 3 * lg ℓ * prim.uT ℓ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlm)
    exact_mod_cast (show Tcz * (prim.C * lg ℓ + 140 * n ^ 3 * lg m * prim.uT ℓ) +
      37 * n ^ 3 * prim.uT ℓ ≤ E9 by rw [hE9]; gcongr)
  unfold chPrime
  have hmul := prim.bnd_primM (prim.mulSq 2 P.N) hm2 hmN
  refine (step (E' := E0) (S' := S0) (b := prim.C * Λ) hmul.1 (DetCost.meas_run _)
    (fun _ => by meas_tac)
    fun n2 hn2 =>
    ⟨by rw [hn2]; exact hmul.2, ?_⟩).mono ?_ ?_ fun _ h => h
  · subst hn2
    have hdm := prim.bnd_primM (prim.divmod (2 * (P.N : ℤ)) ℓ (natCast_ne_zero ℓ)) hm2N hml
    refine (step (E' := E1) (S' := S1) (b := prim.C * Λ) hdm.1 (DetCost.meas_run _)
      (fun _ => by meas_tac)
      fun qr hqr => ⟨by rw [hqr]; exact hdm.2, ?_⟩).mono (by rw [hE0]) (by rw [hS0]) fun _ h => h
    split_ifs
    · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
    have hred := (prim.bnd_flRedC (p := ℓ) hlenZ hΛf hΛℓ).det (prim.detVal_flRedC_repZ f)
    refine (step (E' := E2) (S' := S2) (b := (n + 1) * prim.uS ℓ) hred
      (prim.det_flRedC (p := ℓ) _).meas (fun _ => by meas_tac)
      fun fb hfb => ⟨prim.bits_red_le hfb.2.1 hfb.2.2, ?_⟩).mono (by rw [hE1]) (by rw [hS1])
      fun _ h => h
    obtain ⟨rfl, hfbR⟩ := hfb
    refine (step (E' := E3) (S' := S3) (b := (n + 1) * prim.uS ℓ)
      (prim.bnd_flDerivC hfbR.1 hfbR.2 hnℓ) (prim.det_flDerivC (p := ℓ) _).meas
      (fun _ => by meas_tac) fun fd hfd =>
      ⟨prim.bits_red_le hfd.1 hfd.2, ?_⟩).mono (by rw [hE2]) (by rw [hS2]) fun _ h => h
    refine (step (E' := E4) (S' := S4) (b := (n + 1) * prim.uS ℓ) (prim.bnd_flGcdC hn1 hfbR hfd)
      (prim.det_flGcdC (p := ℓ) _ _).meas (fun _ => by meas_tac) fun g' hg' =>
      ⟨prim.bits_red_le hg'.1 hg'.2, ?_⟩).mono (by rw [hE3]) (by rw [hS3]) fun _ h => h
    split_ifs
    · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
    rw [← rep_X ℓ]
    refine (step (E' := E5) (S' := S5) (b := (n + 1) * prim.uS ℓ)
      (prim.bnd_flPowModC hn1 X _ hfb0 hXn hfbn ℓ) (prim.det_flPowModC (p := ℓ) _ _ _).meas
      (fun _ => by meas_tac) fun xl hxl => ⟨?_, ?_⟩).mono
      (by rw [hE4]) (by rw [hS4]) fun _ h => h
    · rw [hxl.1]; exact prim.bits_rep_le _ (by have := hxl.2; rw [hxl.1] at this; omega)
    obtain ⟨rfl, hxln⟩ := hxl
    have hsub := (prim.bnd_flSubC (good_rep (X ^ ℓ % f.map (Int.castRingHom (ZMod ℓ)))).1
      (good_rep X).1 (n := n)
      ⟨by omega, hXn⟩).det (prim.detVal_flSubC (X ^ ℓ % f.map (Int.castRingHom (ZMod ℓ))) X)
    refine (step (E' := E6) (S' := S6) (b := (n + 1) * prim.uS ℓ) hsub
      (prim.det_flSubC (p := ℓ) _ _).meas
      (fun _ => by meas_tac) fun w hw => ⟨prim.bits_red_le hw.2.1 hw.2.2, ?_⟩).mono
      (by rw [hE5]) (by rw [hS5]) fun _ h => h
    obtain ⟨rfl, hwR⟩ := hw
    have hgc := (prim.bnd_flGcdC hn1 hfbR hwR).det (prim.detVal_flGcdC _ _)
    refine (step (E' := E7) (S' := S7) (b := (n + 1) * prim.uS ℓ) hgc
      (prim.det_flGcdC (p := ℓ) _ _).meas
      (fun _ => by meas_tac) fun g hg => ⟨prim.bits_red_le hg.2.1 hg.2.2, ?_⟩).mono
      (by rw [hE6]) (by rw [hS6]) fun _ h => h
    obtain ⟨rfl, -⟩ := hg
    rw [gcd_powmod_eq]
    have hsc := prim.bnd_primM (prim.addSq ℓ (-1)) hml hm1
    refine (step (E' := E8) (S' := S8) (b := prim.C * Λ) hsc.1 (DetCost.meas_run _)
      (fun _ => by meas_tac)
      fun l1 hl1 => ⟨by rw [hl1]; exact hsc.2, ?_⟩).mono (by rw [hE7]) (by rw [hS7])
      fun _ h => h
    subst hl1
    have hd2 := prim.bnd_primM (prim.divmod ((ℓ : ℤ) + -1) 2 two_ne_zero) hml1 hm2
    refine (step (E' := E9) (S' := S9) (b := prim.C * Λ) hd2.1 (DetCost.meas_run _)
      (fun _ => by meas_tac)
      fun mq hmq => ⟨by rw [hmq]; exact hd2.2, ?_⟩).mono (by rw [hE8]) (by rw [hS8])
      fun _ h => h
    subst hmq
    exact hcz _ (by have := (Fact.out : ℓ.Prime).one_lt; omega)
  · rw [hE0, hE1, hE2, hE3, hE4, hE5, hE6, hE7, hE8, hE9]
    exact_mod_cast chPrime_time_arith prim.C Λ (lg ℓ) n (prim.uT ℓ) Tcz hΛℓ hn1 (by omega)
  · rw [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]
    exact chPrime_space_arith _ _ n _ hCl hn1

theorem uT_le {ℓ Λ : ℕ} (h : lg ℓ ≤ Λ) : prim.uT ℓ ≤ prim.C * (2 * prim.C * Λ) ^ 2 := by
  unfold uT kap
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2)

theorem uS_le {ℓ Λ : ℕ} (h : lg ℓ ≤ Λ) : prim.uS ℓ ≤ prim.C * (2 * prim.C * Λ) := by
  unfold uS kap
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

/-- **The proposal after the draws** (PDF p. 42): `ℓ = ⌊x_ch/2⌋ + 1 + v` (one §2.1 addition), AKS
(§2.1: `O((log₂ n)¹¹)` time, `O((log₂ n)⁷)` space) and `chPrime`, every integer of `≤ Λ` bits
(`lg x_ch ≤ Λ`): expected time `≤ C Λ¹¹ + (n + 5) C Λ² + (T_cz + 1)(C Λ + 330 n³ Λ U_Λ)`, space
`≤ C Λ⁷ + 12 C Λ + 160 n W_Λ` (`U_Λ = C (2CΛ)²`, `W_Λ = C (2CΛ)`). -/
theorem ebnd_chBody (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) (v k : ℕ) {n Λ : ℕ}
    (hdn : f.natDegree + 2 ≤ n) (hnx : n ≤ P.xch / 2) (hΛN : lg P.N + 1 ≤ Λ)
    (hΛx : lg P.xch ≤ Λ) (hΛf : ∀ a ∈ repZ f, ilg a ≤ Λ) :
    (prim.chBodyAt P Tcz (repZ f) v k).EBnd
      ((prim.C * Λ ^ 11 + ((n + 5) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ +
        330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2))) : ℕ) : ℝ≥0∞)
      (prim.C * Λ ^ 7 + 12 * (prim.C * Λ) + 160 * n * (prim.C * (2 * prim.C * Λ)))
      (fun _ => True) := by
  have hC := prim.one_le_C
  have hΛ1 : 1 ≤ Λ := by have := one_le_lg P.N; omega
  have hcΛ : 1 ≤ prim.C * Λ := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold chBodyAt chBody
  split_ifs with hvk
  swap
  · exact (Comp.ebnd_pure (Q := fun _ => True) trivial).mono zero_le (Nat.zero_le _)
      fun _ h => h
  have hx1 : 1 ≤ P.xch := by omega
  have hx2 : ilg (((P.xch / 2 + 1 : ℕ) : ℤ)) ≤ Λ := by
    rw [ilg_natCast]; exact (lg_mono (by omega)).trans hΛx
  have hv : ilg (v : ℤ) ≤ Λ := by
    rw [ilg_natCast]; exact (lg_mono (by omega)).trans hΛx
  have hadd := prim.bnd_primM (prim.addSq ((P.xch / 2 + 1 : ℕ) : ℤ) v) hx2 hv
  -- measurability of the steps after the addition
  have hm : ∀ lz : ℤ, (if h2 : 2 ≤ lz.toNat then (prim.aks lz.toNat h2).runSpec >>=ᶜ fun b =>
      (if hb : b.1 = true then
          haveI : Fact lz.toNat.Prime := ⟨of_decide_eq_true (b.2 ▸ hb)⟩
          prim.chPrime P Tcz (repZ f) lz.toNat k
        else Comp.pure (some none)) else Comp.pure (some none)).Meas := by
    intro lz
    by_cases h2 : 2 ≤ lz.toNat
    · rw [dite_eq_left h2]
      refine Comp.meas_bind (DetCost.meas_runSpec _) fun b => ?_
      by_cases hb : b.1 = true
      · rw [dite_eq_left hb]
        exact (@Primitives.mh_chPrime prim P Tcz (repZ f) lz.toNat
          ⟨of_decide_eq_true (b.2 ▸ hb)⟩ k).1
      · rw [dite_eq_right hb]; exact Comp.meas_pure _
    · rw [dite_eq_right h2]; exact Comp.meas_pure _
  refine ((hadd.1.ebnd (DetCost.meas_run _)).bind hm (b := prim.C * Λ)
    (e₂ := ((prim.C * Λ ^ 11 + ((n + 4) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ +
        330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2))) : ℕ) : ℝ≥0∞))
    (s₂ := prim.C * Λ ^ 7 + 10 * (prim.C * Λ) + 1 + 160 * n * (prim.C * (2 * prim.C * Λ)))
    fun lz hlz => ⟨by rw [hlz]; exact hadd.2, ?_⟩).mono ?_ ?_ fun _ h => h
  · subst hlz
    have hl : (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat = P.xch / 2 + 1 + v := by omega
    rw [hl]
    have hlx : P.xch / 2 + 1 + v ≤ P.xch := by omega
    have hlΛ : lg (P.xch / 2 + 1 + v) ≤ Λ := (lg_mono hlx).trans hΛx
    by_cases h2 : 2 ≤ P.xch / 2 + 1 + v
    swap
    · rw [dite_eq_right h2]
      exact (Comp.ebnd_pure (Q := fun _ => True) trivial).mono zero_le (Nat.zero_le _)
        fun _ h => h
    rw [dite_eq_left h2]
    have hak := (DetCost.bnd_runSpec (prim.aks (P.xch / 2 + 1 + v) h2)).mono
      (Nat.mul_le_mul_left prim.C (Nat.pow_le_pow_left hlΛ 11))
      (Nat.mul_le_mul_left prim.C (Nat.pow_le_pow_left hlΛ 7)) fun _ h => h
    refine ((hak.ebnd (DetCost.meas_runSpec _)).bind (b := 1)
      (e₂ := (((n + 4) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ +
          330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2)) : ℕ) : ℝ≥0∞))
      (s₂ := 10 * (prim.C * Λ) + 160 * n * (prim.C * (2 * prim.C * Λ))) (fun b => ?_)
      fun b hb' => ⟨le_rfl, ?_⟩).mono ?_ ?_ fun _ h => h
    · by_cases hb : b.1 = true
      · rw [dite_eq_left hb]
        exact (@Primitives.mh_chPrime prim P Tcz (repZ f) _
          ⟨of_decide_eq_true (b.2 ▸ hb)⟩ k).1
      · rw [dite_eq_right hb]; exact Comp.meas_pure _
    · obtain ⟨b, hb⟩ := b
      subst hb'
      by_cases hpr : (P.xch / 2 + 1 + v).Prime
      · rw [dite_eq_left (by simpa using hpr)]
        have := Fact.mk hpr
        refine (prim.ebnd_chPrime P Tcz f hf (P.xch / 2 + 1 + v) k hdn (by omega) hΛN hlΛ
          hΛf).mono ?_ ?_ fun _ h => h
        · have h1 := prim.uT_le hlΛ
          exact_mod_cast (show (n + 4) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ +
            330 * n ^ 3 * Λ * prim.uT (P.xch / 2 + 1 + v)) ≤ (n + 4) * (prim.C * Λ ^ 2) +
            (Tcz + 1) * (prim.C * Λ + 330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2)) by
            gcongr)
        · have h1 := prim.uS_le hlΛ
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
      · rw [dite_eq_right (by simpa using hpr)]
        exact (Comp.ebnd_pure (Q := fun _ => True) trivial).mono zero_le (Nat.zero_le _)
          fun _ h => h
    · push_cast; exact le_rfl
    · exact max_le (by omega) (by omega)
  · push_cast; ring_nf; exact le_rfl
  · exact max_le (by omega) (by omega)

theorem meas_chPropCont (P : Params) (Tcz : ℕ) (ft : List ℤ) (ov : Option ℕ) :
    (prim.drawU P.d P.Tel >>=ᶜ fun ok => match ov, ok with
      | some v, some k => prim.chBodyAt P Tcz ft v k
      | _, _ => Comp.pure none).Meas := by
  refine Comp.meas_bind (prim.meas_drawU _ _) fun ok => ?_
  rcases ov with _ | v <;> rcases ok with _ | k
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _
  · exact Comp.meas_pure _
  · exact (prim.mh_chBody P Tcz ft _ _ v k).1

/-- **One proposal** of the `I_ch` sampler (PDF p. 42): two capped uniform draws (`v`, `k`), then
`chBody`; expected time `≤ C Λ¹¹ + (n + 7) C Λ² + (T_cz + 1)(C Λ + 330 n³ Λ U_Λ)`, space
`≤ C Λ⁷ + 14 C Λ + 160 n W_Λ` (`lg x_ch, lg d ≤ Λ`). -/
theorem ebnd_chProp (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) {n Λ : ℕ}
    (hdn : f.natDegree + 2 ≤ n) (hnx : n ≤ P.xch / 2) (hΛN : lg P.N + 1 ≤ Λ)
    (hΛx : lg P.xch ≤ Λ) (hΛd : lg P.d ≤ Λ) (hΛf : ∀ a ∈ repZ f, ilg a ≤ Λ) :
    (prim.chPropAt P Tcz (repZ f)).EBnd
      ((prim.C * Λ ^ 11 + ((n + 7) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ +
        330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2))) : ℕ) : ℝ≥0∞)
      (prim.C * Λ ^ 7 + 14 * (prim.C * Λ) + 160 * n * (prim.C * (2 * prim.C * Λ)))
      (fun _ => True) := by
  have hΛ1 : 1 ≤ Λ := by have := one_le_lg P.N; omega
  have hK : prim.C * lg (P.xch - P.xch / 2) ≤ prim.C * Λ :=
    Nat.mul_le_mul_left _ ((lg_mono (Nat.sub_le _ _)).trans hΛx)
  have hd : prim.C * lg P.d ≤ prim.C * Λ := Nat.mul_le_mul_left _ hΛd
  have hd1 := (prim.ebnd_drawU (P.xch - P.xch / 2) P.Tel).mono
    (e' := ((prim.C * Λ : ℕ) : ℝ≥0∞)) (s' := prim.C * Λ) (by exact_mod_cast hK) hK
    fun _ h => h.trans hK
  have hd2 := (prim.ebnd_drawU P.d P.Tel).mono
    (e' := ((prim.C * Λ : ℕ) : ℝ≥0∞)) (s' := prim.C * Λ) (by exact_mod_cast hd) hd
    fun _ h => h.trans hd
  have hb := fun v k => prim.ebnd_chBody P Tcz f hf v k hdn hnx hΛN hΛx hΛf
  have hΛ2 : prim.C * Λ ≤ prim.C * Λ ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) Λ)
  unfold chPropAt chProp
  refine (hd1.bind (prim.meas_chPropCont P Tcz (repZ f)) (b := prim.C * Λ)
    (e₂ := ((prim.C * Λ + (prim.C * Λ ^ 11 + ((n + 5) * (prim.C * Λ ^ 2) + (Tcz + 1) *
      (prim.C * Λ + 330 * n ^ 3 * Λ * (prim.C * (2 * prim.C * Λ) ^ 2)))) : ℕ) : ℝ≥0∞))
    (s₂ := prim.C * Λ + (prim.C * Λ ^ 7 + 12 * (prim.C * Λ) +
      160 * n * (prim.C * (2 * prim.C * Λ)))) fun ov hov => ⟨hov, ?_⟩).mono ?_ ?_ fun _ h => h
  · refine (hd2.bind (fun ok => ?_) (b := prim.C * Λ) fun ok hok => ⟨hok, ?_⟩).mono
      (by push_cast; exact le_rfl) (max_le (by omega) le_rfl) fun _ h => h
    · rcases ov with _ | v <;> rcases ok with _ | k
      · exact Comp.meas_pure _
      · exact Comp.meas_pure _
      · exact Comp.meas_pure _
      · exact (prim.mh_chBody P Tcz _ _ _ v k).1
    · rcases ov with _ | v <;> rcases ok with _ | k
      · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
      · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
      · exact (Comp.ebnd_pure trivial).mono zero_le (Nat.zero_le _) fun _ h => h
      · exact (hb v k).mono (by push_cast; exact le_rfl) le_rfl fun _ h => h
  · push_cast
    have : ((prim.C : ℝ≥0∞) * Λ) ≤ (prim.C : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ 2 := by exact_mod_cast hΛ2
    calc _ = (prim.C : ℝ≥0∞) * Λ + (prim.C : ℝ≥0∞) * Λ + (prim.C * Λ ^ 11 +
          ((n + 5) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ + 330 * n ^ 3 * Λ *
          (prim.C * (2 * prim.C * Λ) ^ 2)))) := by ring
      _ ≤ (prim.C : ℝ≥0∞) * Λ ^ 2 + (prim.C : ℝ≥0∞) * Λ ^ 2 + (prim.C * Λ ^ 11 +
          ((n + 5) * (prim.C * Λ ^ 2) + (Tcz + 1) * (prim.C * Λ + 330 * n ^ 3 * Λ *
          (prim.C * (2 * prim.C * Λ) ^ 2)))) := by gcongr
      _ = _ := by ring
  · exact max_le (by omega) (by omega)

end Primitives

end IntegerFactorization
