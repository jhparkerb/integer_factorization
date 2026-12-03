import IntegerFactorization.Sec6.PhaseC

/-!
# The values of the Comp phase's deterministic steps (Definition 6.1, PDF pp. 45–46)

The deterministic steps of `phaseC` (Sec6/PhaseTrialC.lean, Sec6/PhaseC.lean) are compositions of
§2.1 primitives. This file proves that they compute the values `Phase.parity`, `Phase.finish` and
`Phase.Yval` (Sec6/Phase.lean) that Definition 6.1 prescribes, so that the paper's probability
argument (proof of Theorem 1.1, Step 3, PDF pp. 47–48) applies to them.

* **The parity vector** (Step 3(c), PDF p. 46): "the parity vector `v_m ∈ 𝔽₂^{D_row}` consisting
  of `(e_{m,1}, e_{m,2}, e_{m,g}) mod 2`, `(u_{m,p} mod 2)_{p ≤ B}`,
  `(∑_ν l_{𝔭,A_ι}(γ_ι(a_{m,ι,ν}, b_{m,ι,ν})) mod 2)_{𝔭 ∈ F_ι(B)}` (read directly via Lemma
  5.1(1)), and `(1_{∏_ν χ_{ℓ_{ι,j}, s_{ι,j}}(γ_ι(a_{m,ι,ν}, b_{m,ι,ν})) = −1})_{ι, j}`":
  `out_parityC` (`parityC` on the enumerated primes and factor bases is `Phase.parity`), for
  characters in `I_ch(ι)` and relations whose pairs `(a, b)` are coprime.
* **Steps 4–5** (PDF p. 46): `out_step45C` — on the `R_tot` accepted records whose stored parity
  vectors are `Phase.parity` (and `D_row = R_tot − 3` as stored), `step45C` returns the value
  `step45V`: Step 4 is `Phase.finish` with the paper's finisher (`paperFinisher`: Gaussian
  elimination and Lemma 5.2), and Step 5 is "compute `Z := ∏_{m ∈ T_x} z_m mod N` and
  `d* := gcd(Z − Y, N)`. If `1 < d* < N`, return `d*`; otherwise restart the outer phase."
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase Polynomial

namespace PhaseC

variable (prim : Primitives)

/-! ### Sums and lists -/

theorem foldl_add_eq (l : List ℤ) : ∀ s : ℤ, l.foldl (fun s x => s + x) s = s + l.sum := by
  induction l with
  | nil => intro s; simp
  | cons x l ih => intro s; rw [List.foldl_cons, ih, List.sum_cons]; ring

/-- `sumC l` computes `∑ l`. -/
theorem out_sumC (l : List ℤ) (ω : ℕ → Bool) : (sumC prim l).out ω = some l.sum := by
  unfold sumC
  have h := Comp.out_iterate_foldl (sumPass prim) (fun x s => s + x) (fun x s ω => rfl) l 0 ω
  rw [h, foldl_add_eq, zero_add]

/-- `sum2C l` computes `∑ l mod 2`. -/
theorem out_sum2C (l : List ℤ) (ω : ℕ → Bool) : (sum2C prim l).out ω = some (l.sum : ZMod 2) := by
  unfold sum2C
  rw [Comp.out_bind_pure_of (out_sumC prim l)]

theorem foldl_append_map {γ β : Type} (g : γ → β) (l : List γ) : ∀ acc : List β,
    l.foldl (fun s x => s ++ [g x]) acc = acc ++ l.map g := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; rw [List.foldl_cons, ih]; simp

/-- `listC f l` computes `[g x | x ∈ l]` when each `f x` computes `g x`. -/
theorem out_listC {γ β : Type} [Sized β] {f : γ → Comp β} (g : γ → β)
    (hf : ∀ x ω, (f x).out ω = some (g x)) (l : List γ) (ω : ℕ → Bool) :
    (listC f l).out ω = some (l.map g) := by
  unfold listC
  have hp : ∀ x s ω, (listPass f x s).out ω = some (s ++ [g x]) := fun x s ω => by
    unfold listPass
    rw [Comp.out_bind_pure_of (hf x)]
  rw [Comp.out_iterate_foldl _ (fun x s => s ++ [g x]) hp, foldl_append_map, List.nil_append]

/-- `listC f l` computes `[g x | x ∈ l]` when `f x` computes `g x` for every `x ∈ l`. -/
theorem out_listC_mem {γ β : Type} [Sized β] {f : γ → Comp β} (g : γ → β) (l : List γ)
    (hf : ∀ x ∈ l, ∀ ω, (f x).out ω = some (g x)) (ω : ℕ → Bool) :
    (listC f l).out ω = some (l.map g) := by
  have hp : ∀ x ∈ l, ∀ s ω, (listPass f x s).out ω = some (s ++ [g x]) := fun x hx s ω => by
    unfold listPass
    rw [Comp.out_bind_pure_of (hf x hx)]
  suffices key : ∀ (l' : List γ), (∀ x ∈ l', x ∈ l) → ∀ (s : List β) ω,
      (Comp.iterate (listPass f) l' s).out ω = some (s ++ l'.map g) by
    simpa [listC] using key l (fun x hx => hx) [] ω
  intro l'
  induction l' with
  | nil => intro _ s ω; simp [Comp.iterate_nil, Comp.out, Comp.pure]
  | cons x l' ih =>
    intro hl s ω
    rw [Comp.out_iterate_cons, hp x (hl x (List.mem_cons_self ..)), Option.bind_some,
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    simp

theorem sum_flatMap_int {γ : Type} (l : List γ) (f : γ → List ℤ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_expCTerms (r : PRel) (ι : Side) : (cdExponentTerms r ι).sum = cdExponent r ι := by
  unfold cdExponentTerms cdExponent
  rw [sum_flatMap_int]
  congr 1

theorem sum_expGTerms (r : PRel) : (expGTerms r).sum = expG r := rfl

/-! ### `v_p` and the factor-base coordinates -/

/-- `v_p(m) ≤ lg m` for a prime `p`. -/
theorem factorization_le_lg {p : ℕ} (hp : p.Prime) (m : ℕ) : m.factorization p ≤ lg m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : p ^ m.factorization p ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
  have h3 : m < 2 ^ m.size := Nat.lt_size_self m
  have : m.factorization p < m.size :=
    (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).1 (lt_of_le_of_lt (h2.trans h1) h3)
  unfold lg
  omega

/-- `vpC p n` computes `v_p(|n|)` for a prime `p`. -/
theorem out_vpC {p : ℕ} (hp : p.Prime) (n : ℤ) (ω : ℕ → Bool) :
    (vpC prim p n).out ω = some (n.natAbs.factorization p) := by
  unfold vpC
  split_ifs with h
  · subst h; simp [Comp.out, Comp.pure]
  · rw [prim.out_vcapC hp _ _ _ h, zero_add, min_eq_right (factorization_le_lg hp _)]

/-- `uEntryC r p` computes `u_{m,p} mod 2` (`Phase.expU`). -/
theorem out_uEntryC (r : PRel) {p : ℕ} (hp : p.Prime) (ω : ℕ → Bool) :
    (uEntryC prim r p).out ω = some (expU r p : ZMod 2) := by
  unfold uEntryC
  rw [Comp.out_bind, out_listC (fun x : ℕ × DescRel =>
      -(if x.1 ∈ r.A then (1 : ℤ) else -1) * (x.2.nrat.natAbs.factorization p : ℤ)) (fun x ω => by
        rw [Comp.out_bind_pure_of (out_vpC prim hp _), Int.natAbs_natCast]) _ _, Option.bind_some,
    Comp.out_bind_pure_of (out_sumC prim _)]
  rfl

variable {P : Params} (σ : Setup P)

/-- If `p` divides `f_ι(a, b)` and `b`, then `p ∣ c_{ι,d} a^d`
(`f_ι(a, b) ≡ c_{ι,d} a^d (mod b)`). -/
theorem dvd_cd_of_dvd_fs (ι : Side) {p : ℕ} (w : ℤ × ℤ) (hn : (p : ℤ) ∣ σ.X.fs ι w)
    (hb : (p : ℤ) ∣ w.2) : (p : ℤ) ∣ cdS σ ι * w.1 ^ σ.C.d := by
  have hb0 : ((w.2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn ⊢
  have e : ((σ.X.fs ι w : ℤ) : ZMod p) = ((cdS σ ι * w.1 ^ σ.C.d : ℤ) : ZMod p) := by
    unfold DescCtx.fs PolyCtx.f cdS DescCtx.cds PolyCtx.cd
    rw [Fin.sum_univ_castSucc]
    push_cast
    rw [hb0]
    have hz : ∀ i : Fin σ.X.C.d, ((σ.X.C.coeff (σ.X.vec ι) (Fin.castSucc i) : ZMod p) *
        (w.1 : ZMod p) ^ ((Fin.castSucc i : Fin (σ.X.C.d + 1)) : ℕ) *
        (0 : ZMod p) ^ (σ.X.C.d - ((Fin.castSucc i : Fin (σ.X.C.d + 1)) : ℕ))) = 0 := by
      intro i
      have : σ.X.C.d - ((Fin.castSucc i : Fin (σ.X.C.d + 1)) : ℕ) ≠ 0 := by
        simp only [Fin.coe_castSucc]; omega
      rw [zero_pow this, mul_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, zero_add]
    simp [Setup.X]
  rw [← e]; exact hn

theorem not_dvd_b_of_dvd_fs (ι : Side) {p : ℕ} (hp : p.Prime) (w : ℤ × ℤ)
    (hw : Int.gcd w.1 w.2 = 1) (hcd : ¬ (p : ℤ) ∣ cdS σ ι) (hn : (p : ℤ) ∣ σ.X.fs ι w) :
    ¬ (p : ℤ) ∣ w.2 := by
  intro hb
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpZ.dvd_or_dvd (dvd_cd_of_dvd_fs σ ι w hn hb) with h | h
  · exact hcd h
  · have ha := hpZ.dvd_of_dvd_pow h
    have : (p : ℤ) ∣ (Int.gcd w.1 w.2 : ℤ) := Int.dvd_coe_gcd ha hb
    rw [hw, Nat.cast_one] at this
    exact hpZ.not_unit (isUnit_of_dvd_one this)

/-- `lvalC` computes `l_{𝔭,A_ι}(γ_ι(a, b))` (`Phase.lval`) for `𝔭 = (p, θ − s)` with `p` prime,
`s < p`, `p ∤ c_{ι,d}` (a factor-base entry) and `gcd(a, b) = 1`. -/
theorem out_lvalC (ι : Side) (ps : ℕ × ℕ) (hp : ps.1.Prime) (hs : ps.2 < ps.1)
    (hcd : ¬ (ps.1 : ℤ) ∣ cdS σ ι) (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (ω : ℕ → Bool) :
    (lvalC prim σ ι ps w).out ω = some (lval σ ι ps w : ℤ) := by
  have := Fact.mk hp
  unfold lvalC lval
  rw [Comp.out_bind, σ.X.out_fC prim, Option.bind_some, Comp.out_bind, prim.out_dvdC,
    Option.bind_some]
  by_cases hd : (ps.1 : ℤ) ∣ σ.X.fs ι w
  · have hb := not_dvd_b_of_dvd_fs σ ι hp w hw hcd hd
    simp only [hd, decide_true, ↓reduceIte, Comp.out_bind, DetCost.out_run, Option.bind_some,
      prim.out_resC hp _ _ hb, true_and]
    have key : DescCtx.childRes ps.1 (cdS σ ι * w.1, w.2) = ps.2 ↔
        ((ps.2 : ZMod ps.1) = (cdS σ ι * w.1 : ZMod ps.1) * (w.2 : ZMod ps.1)⁻¹) := by
      unfold DescCtx.childRes
      constructor
      · intro h
        rw [← h, ZMod.natCast_zmod_val]
        push_cast; ring
      · intro h
        rw [show ((((cdS σ ι * w.1 : ℤ) : ZMod ps.1) * ((w.2 : ℤ) : ZMod ps.1)⁻¹)) =
          (ps.2 : ZMod ps.1) by rw [h]; push_cast; ring]
        exact ZMod.val_natCast_of_lt hs
    by_cases hr : DescCtx.childRes ps.1 (cdS σ ι * w.1, w.2) = ps.2
    · rw [if_pos hr, if_pos (key.1 hr), Comp.out_bind_pure_of (out_vpC prim hp _)]
    · rw [if_neg hr, if_neg fun h => hr (key.2 h)]
      rfl
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]
    rfl

/-! ### The characters -/

/-- The Legendre symbol by Euler's criterion: `legC t ℓ` computes `(t/ℓ)` for an odd prime `ℓ`. -/
theorem out_legC (t : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (ω : ℕ → Bool) :
    (legC prim t ℓ).out ω = some (jacobiSym t ℓ) := by
  have := Fact.mk hℓ
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hodd : ℓ % 2 = 1 := (hℓ.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun _ =>
    Nat.odd_iff.1 (hℓ.odd_of_ne_two h2))
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  set a : ℕ := (t % ℓ).toNat with ha
  have hmod0 : 0 ≤ t % ℓ := Int.emod_nonneg _ hℓ0
  have hmodlt : t % ℓ < ℓ := Int.emod_lt_of_pos _ (by exact_mod_cast hℓ.pos)
  have halt : a < ℓ := by omega
  have hacast : (a : ZMod ℓ) = (t : ZMod ℓ) := by
    have : ((a : ℕ) : ℤ) = t % ℓ := Int.toNat_of_nonneg hmod0
    rw [← Int.cast_natCast, this, ZMod.intCast_mod]
  have he : (((ℓ : ℤ) - 1) / 2).toNat = ℓ / 2 := by omega
  unfold legC
  simp only [Comp.out_bind, prim.out_divC, Option.bind_some, prim.out_subC]
  rw [dif_pos ⟨hℓ.two_le, halt⟩]
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, he]
  -- `r = a^{ℓ/2} mod ℓ` is the residue of the Legendre symbol
  set r : ℕ := a ^ (ℓ / 2) % ℓ with hr
  have hrl : r < ℓ := Nat.mod_lt _ hℓ.pos
  have hrcast : (r : ZMod ℓ) = ((legendreSym ℓ t : ℤ) : ZMod ℓ) := by
    rw [legendreSym.eq_pow, hr, ← hacast, ZMod.natCast_mod]; push_cast; rfl
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hval : r = (((legendreSym ℓ t : ℤ) : ZMod ℓ)).val := by
    rw [← hrcast, ZMod.val_natCast_of_lt hrl]
  show some (if r = 1 then (1 : ℤ) else if r = 0 then 0 else -1) = some (legendreSym ℓ t)
  by_cases h0 : (t : ZMod ℓ) = 0
  · have hl : legendreSym ℓ t = 0 := (legendreSym.eq_zero_iff ℓ t).2 h0
    rw [hl] at hval
    simp only [Int.cast_zero, ZMod.val_zero] at hval
    rw [hval, hl]; simp
  · rcases legendreSym.eq_one_or_neg_one ℓ h0 with hl | hl
    · rw [hl] at hval
      simp only [Int.cast_one] at hval
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
      rw [hval, hl]; simp
    · have hrc : (r : ZMod ℓ) = -1 := by rw [hrcast, hl]; simp
      have h1 : r ≠ 1 := by
        intro h
        rw [h, Nat.cast_one] at hrc
        have h2' : ((2 : ℕ) : ZMod ℓ) = 0 := by push_cast; linear_combination hrc
        rw [ZMod.natCast_eq_zero_iff] at h2'
        have := Nat.le_of_dvd (by norm_num) h2'
        omega
      have h0' : r ≠ 0 := by
        intro h
        rw [h, Nat.cast_zero] at hrc
        exact one_ne_zero (neg_eq_zero.1 hrc.symm)
      rw [if_neg h1, if_neg h0', hl]

/-- `χ_{ℓ,s}(γ_ι(a, b))` is the Legendre symbol `((c_{ι,d} a − b s)/ℓ)`. -/
theorem out_chiC (ι : Side) (ls : ℕ × ℕ) (hℓ : ls.1.Prime) (h2 : ls.1 ≠ 2) (w : ℤ × ℤ)
    (ω : ℕ → Bool) :
    (chiC prim σ ι ls w).out ω = some (jacobiSym (cdS σ ι * w.1 - w.2 * ls.2) ls.1) := by
  unfold chiC
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_subC]
  exact out_legC prim _ hℓ h2 _

/-- `chEntryC` computes the character coordinate `1_{∏_ν χ_{ℓ,s}(γ_ι(a_ν, b_ν)) = −1}`. -/
theorem out_chEntryC (r : PRel) (ι : Side) (ls : ℕ × ℕ) (hℓ : ls.1.Prime) (h2 : ls.1 ≠ 2)
    (ω : ℕ → Bool) :
    (chEntryC prim σ ι (sideList r ι) ls).out ω =
      some (if charProd σ r ι ls = -1 then (1 : ZMod 2) else 0) := by
  unfold chEntryC
  rw [Comp.out_bind, out_listC _ (fun x ω => out_chiC prim σ ι ls hℓ h2 x.1 ω) _ _,
    Option.bind_some]
  rfl

/-- A character pair of `I_ch` has an odd prime `ℓ`. -/
theorem prime_of_mem_IchV {C : PolyCtx} {c : C.Vec} {ls : ℕ × ℕ} (h : ls ∈ IchV C c) :
    ls.1.Prime ∧ ls.1 ≠ 2 := by
  unfold IchV at h
  simp only [Finset.mem_filter] at h
  obtain ⟨-, -, hp, hnd, -⟩ := h
  refine ⟨hp, fun h2 => hnd ?_⟩
  rw [h2]
  exact ⟨C.N * (C.ftil c).discr, by push_cast; ring⟩

/-! ### The parity vector -/

theorem mem_primesB {p : ℕ} (h : p ∈ primesB (P := P)) : p.Prime := by
  unfold primesB at h
  rw [Finset.mem_sort] at h
  exact (Finset.mem_filter.1 h).2

theorem mem_factorBase {ι : Side} {ps : ℕ × ℕ} (h : ps ∈ factorBase σ ι) :
    ps.1.Prime ∧ ¬ (ps.1 : ℤ) ∣ cdS σ ι ∧ ps.2 < ps.1 := by
  unfold factorBase at h
  rw [Finset.mem_toList, Finset.mem_filter] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `fbEntryC` computes the `𝔭`-coordinate `(∑_ν l_{𝔭,A_ι}(γ_ι(a_ν, b_ν))) mod 2`. -/
theorem out_fbEntryC (r : PRel) (ι : Side) (ps : ℕ × ℕ) (hps : ps ∈ factorBase σ ι)
    (hpair : ∀ x ∈ sideList r ι, Int.gcd x.1.1 x.1.2 = 1) (ω : ℕ → Bool) :
    (fbEntryC prim σ ι (sideList r ι) ps).out ω =
      some (((sideList r ι).map fun x => (lval σ ι ps x.1 : ZMod 2)).sum) := by
  obtain ⟨hp, hcd, hs⟩ := mem_factorBase σ hps
  unfold fbEntryC
  rw [Comp.out_bind, out_listC_mem (fun x => (lval σ ι ps x.1 : ℤ)) _
      (fun x hx ω => out_lvalC prim σ ι ps hp hs hcd x.1 (hpair x hx) ω) _, Option.bind_some,
    Comp.out_bind_pure_of (out_sumC prim _)]
  congr 1
  push_cast
  rw [List.map_map]
  rfl

/-- **The parity vector** (Definition 6.1, Step 3(c), PDF p. 46): on the enumerated primes
`p ≤ B` and factor bases `F₁(B)`, `F₂(B)`, for characters in `I_ch(ι)` (Lemma 5.1(3)) and a
relation whose pairs `(a, b)` are coprime, `parityC` computes `Phase.parity`. -/
theorem out_parityC (r : PRel) (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁)
    (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂)
    (hpair : ∀ ι, ∀ x ∈ sideList r ι, Int.gcd x.1.1 x.1.2 = 1) (ω : ℕ → Bool) :
    (parityC prim σ (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) r).out ω =
      some (parity σ r) := by
  unfold parityC
  simp only [Comp.out_bind, out_sum2C, Option.bind_some, sum_expCTerms, sum_expGTerms]
  rw [out_listC_mem (fun p => (expU r p : ZMod 2)) _
      (fun p hp ω => out_uEntryC prim r (mem_primesB hp) ω) _, Option.bind_some,
    out_listC_mem _ _ (fun ps hps ω => out_fbEntryC prim σ r .one ps hps (hpair .one) ω) _,
    Option.bind_some,
    out_listC_mem _ _ (fun ps hps ω => out_fbEntryC prim σ r .two ps hps (hpair .two) ω) _,
    Option.bind_some,
    out_listC_mem (fun ls => if charProd σ r .one ls = -1 then (1 : ZMod 2) else 0) _
      (fun ls hls ω => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hls
        exact out_chEntryC prim σ r .one _ (prime_of_mem_IchV (hch₁ j)).1
          (prime_of_mem_IchV (hch₁ j)).2 ω) _, Option.bind_some,
    out_listC_mem (fun ls => if charProd σ r .two ls = -1 then (1 : ZMod 2) else 0) _
      (fun ls hls ω => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hls
        exact out_chEntryC prim σ r .two _ (prime_of_mem_IchV (hch₂ j)).1
          (prime_of_mem_IchV (hch₂ j)).2 ω) _, Option.bind_some]
  simp only [Comp.out, Comp.pure, Option.map_some, List.map_ofFn]
  unfold parity
  rfl

/-! ### Steps 4–5 -/

open Classical in
/-- **The value of Steps 4–5** on the accepted pairs `L` (PDF p. 46): Step 4 with the paper's
finisher (`Phase.finish (paperFinisher P)`), then Step 5 on the sealed array `zs` at the accepted
indices `ms`: `Z = ∏_{i ∈ T} z_{m_i}`, `d* = gcd(Z − Y, N)`, returned if `1 < d* < N`. -/
noncomputable def step45V (zs ms : List ℕ) (L : List (ZMod P.N × PRel)) : DOut Bool :=
  match finish (paperFinisher P) σ L with
  | none => .fail
  | some (T, Y) =>
    let Z : ZMod P.N := ∏ i ∈ T, ((zs.getD (ms.getD i 0) 0 : ℕ) : ZMod P.N)
    let d := Nat.gcd (Z - Y).val P.N
    if 1 < d ∧ d < P.N then .split d else .fail

theorem gaussKernel_castD {R D D' : ℕ} (h : D = D') (V : Fin R → Fin D' → ZMod 2) :
    Gauss.gaussKernel (fun r i => V r (Fin.cast h i)) = Gauss.gaussKernel V := by
  subst h; rfl

/-- The stored parity matrix is `Vmat` when every stored vector is `Phase.parity`. -/
theorem storedV_eq (acc : List (ℕ × Acc)) {Dr : ℕ} (hD : Dr = Drow σ)
    (hpv : ∀ x ∈ acc, x.2.2.2 = parity σ (accRel x.2)) :
    storedV acc Dr = fun r i => Vmat σ (accList (P := P) acc) r (Fin.cast hD i) := by
  funext r i
  have hr : (r : ℕ) < acc.length := by simpa [accList] using r.2
  have e : (acc.map fun x => x.2.2.2).getD r [] = parity σ (accRel acc[(r : ℕ)].2) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map,
      hpv _ (List.getElem_mem _)]
  unfold storedV
  rw [e]
  have e2 : (accList (P := P) acc)[r] = ((acc[(r : ℕ)].2.1 : ZMod P.N), accRel acc[(r : ℕ)].2) :=
    List.getElem_map _
  unfold Vmat
  rw [e2]
  rfl

/-- Lemma 5.2 on side `ι` returns the paper finisher's square root. -/
theorem out_sqrtSideC [StatedStepCosts prim.C] (ι : Side) (ab : List (ℤ × ℤ)) (ω : ℕ → Bool) :
    (sqrtSideC prim σ ι ab).out ω = some ((paperFinisher P).sqrt σ ι ab) := by
  unfold sqrtSideC
  show _ = some (match formOf σ ι with | none => none | some F => sqrtCVList F P.N P.M ab)
  rcases formOf σ ι with _ | F
  · rfl
  · rfl

/-- The `λ` candidate: `(λ, β̂₁, β̂₂)` if Lemma 5.2 returns both square roots. -/
noncomputable def lamV (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])) :=
  match (paperFinisher P).sqrt σ .one (pairs (rsOf L (xvec xs lam)) .one),
      (paperFinisher P).sqrt σ .two (pairs (rsOf L (xvec xs lam)) .two) with
  | some β₁, some β₂ => some (lam, (β₁, β₂))
  | _, _ => none

/-- One pass of the "first success" loop. -/
def firstStep {α β : Type} (f : α → Option β) (st : Option β) (a : α) : Option β :=
  match st with
  | some x => some x
  | none => f a

theorem foldl_firstStep {α β : Type} (f : α → Option β) : ∀ (l : List α) (s : Option β),
    l.foldl (firstStep f) s = match s with
      | some x => some x
      | none => (l.filterMap f).head?
  | [], s => by cases s <;> rfl
  | a :: l, s => by
    rw [List.foldl_cons, foldl_firstStep f l]
    cases s with
    | some x => rfl
    | none =>
      simp only [firstStep]
      cases h : f a with
      | none => simp [h]
      | some y => simp [h]

theorem out_lamPass [StatedStepCosts prim.C] (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) (ω : ℕ → Bool) :
    (lamPass prim σ L xs lam st).out ω = some (firstStep (lamV σ L xs) st lam) := by
  rcases st with _ | f
  · simp only [lamPass, Comp.out_bind, out_sqrtSideC prim, Option.bind_some, firstStep, lamV]
    rcases (paperFinisher P).sqrt σ .one _ with _ | β₁ <;>
      rcases (paperFinisher P).sqrt σ .two _ with _ | β₂ <;> rfl
  · rfl

/-- The finisher's candidate for `λ` is the `λ` candidate's `(T_x, Y)`. -/
theorem candOf_eq (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2) :
    candOf (paperFinisher P) σ L xs = fun lam => (lamV σ L xs lam).map fun t =>
      (Tset (xvec xs t.1), Yval σ (rsOf L (xvec xs t.1)) fun ι => match ι with
        | .one => t.2.1 | .two => t.2.2) := by
  funext lam
  unfold candOf lamV
  rcases (paperFinisher P).sqrt σ .one _ with _ | β₁ <;>
    rcases (paperFinisher P).sqrt σ .two _ with _ | β₂ <;> rfl

/-! ### The value of `yzComp` -/

section Residues

variable {N : ℕ}

theorem res_cast [NeZero N] (v : ZMod N) : (((v.val : ℤ)) : ZMod N) = v := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem out_modC_res (hN : N ≠ 0) (p : ℤ) (ω : ℕ → Bool) :
    (prim.modC p N).out ω = some (((p : ZMod N).val : ℤ)) := by
  have : NeZero N := ⟨hN⟩
  rw [prim.out_modC, Primitives.modV, if_neg (by exact_mod_cast hN), ZMod.val_intCast]

theorem out_mulModC (hN : N ≠ 0) (a b : ℤ) (ω : ℕ → Bool) :
    (mulModC prim N a b).out ω = some ((((a * b : ℤ) : ZMod N)).val : ℤ) := by
  rw [mulModC, Comp.out_bind, DetCost.out_run, Option.bind_some, out_modC_res prim hN]

theorem out_invModC (hN : N ≠ 0) (a : ℤ) (hu : IsUnit (a : ZMod N)) (ω : ℕ → Bool) :
    (invModC prim N a).out ω = some ((((a : ZMod N))⁻¹).val : ℤ) := by
  have : NeZero N := ⟨hN⟩
  rw [invModC, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some,
    out_modC_res prim hN]
  obtain ⟨h1, h2⟩ := (prim.xgcd a N).spec
  have hg : Int.gcd a N = 1 := by
    have := (ZMod.isUnit_intCast_iff_isCoprime a N).1 hu
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm] at this
    exact this
  have h1' : (prim.xgcd a N).val.1 = 1 := by rw [h1, hg]
  rw [h1', Nat.cast_one] at h2
  have h3 : (a : ZMod N) * ((prim.xgcd a N).val.2.1 : ZMod N) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) h2
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero] at this
    rw [mul_comm]; exact this
  rw [ZMod.inv_eq_of_mul_eq_one N _ _ h3]

theorem out_modpowC (hN : 2 ≤ N) (u : ZMod N) (k : ℕ) (ω : ℕ → Bool) :
    (modpowC prim N (u.val : ℤ) k).out ω = some (((u ^ k).val : ℤ)) := by
  have : NeZero N := ⟨by omega⟩
  have h : 2 ≤ N ∧ ((u.val : ℤ)).toNat < N := ⟨hN, by rw [Int.toNat_natCast]; exact ZMod.val_lt u⟩
  rw [modpowC, dif_pos h, Comp.out_bind_pure_of (DetCost.out_run _)]
  congr 2
  rw [Int.toNat_natCast, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem out_zpowC (hN : 2 ≤ N) (x e : ℤ) (hu : e < 0 → IsUnit (x : ZMod N)) (ω : ℕ → Bool) :
    (zpowC prim N x e).out ω = some ((zpowN (x : ZMod N) e).val : ℤ) := by
  unfold zpowC
  rw [Comp.out_bind]
  by_cases he : 0 ≤ e
  · rw [if_pos he, out_modC_res prim (by omega), Option.bind_some,
      out_modpowC prim hN, zpowN, if_pos he, show e.natAbs = e.toNat by omega]
  · rw [if_neg he, out_invModC prim (by omega) _ (hu (by omega)),
      Option.bind_some, out_modpowC prim hN, zpowN, if_neg he, show e.natAbs = (-e).toNat by omega]

theorem out_halfSumC (l : List ℤ) (ω : ℕ → Bool) :
    (halfSumC prim l).out ω = some (l.sum / 2) := by
  unfold halfSumC
  rw [Comp.out_bind, out_sumC, Option.bind_some, Comp.out_bind_pure_of (DetCost.out_run _)]

theorem out_prodModC (hN : 2 ≤ N) (l : List ℤ) (ω : ℕ → Bool) :
    (prodModC prim N l).out ω = some (((l.map (Int.cast : ℤ → ZMod N)).prod).val : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  unfold prodModC
  rw [Comp.out_iterate_foldl (prodModPass prim N)
    (fun x acc => ((((acc * x : ℤ)) : ZMod N).val : ℤ))
    (fun x acc ω => out_mulModC prim (by omega) acc x ω)]
  have key : ∀ (l : List ℤ) (u : ZMod N),
      l.foldl (fun acc x => (((acc * x : ℤ) : ZMod N).val : ℤ)) (u.val : ℤ) =
        ((u * (l.map (Int.cast : ℤ → ZMod N)).prod).val : ℤ) := by
    intro l
    induction l with
    | nil => intro u; simp
    | cons x l ih =>
      intro u
      rw [List.foldl_cons, Int.cast_mul, res_cast, ih, List.map_cons, List.prod_cons, mul_assoc]
  have := key l 1
  rw [ZMod.val_one, one_mul, Nat.cast_one] at this
  rw [this]

theorem out_hornModC (hN : 2 ≤ N) (β : ℤ[X]) (t : ℤ) (ω : ℕ → Bool) :
    (hornModC prim N β t).out ω = some ((((β.eval t : ℤ) : ZMod N)).val : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  unfold hornModC
  rw [Comp.out_iterate_foldl (hornModPass prim N t)
    (fun c acc => ((((acc * t + c : ℤ)) : ZMod N).val : ℤ))
    (fun c acc ω => by
      rw [hornModPass, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
        DetCost.out_run, Option.bind_some, out_modC_res prim (by omega)])]
  have key : ∀ (k : ℕ) (u : ZMod N),
      ((List.range k).reverse.map β.coeff).foldl
          (fun acc c => ((((acc * t + c : ℤ)) : ZMod N).val : ℤ)) (u.val : ℤ) =
        ((u * (t : ZMod N) ^ k + ∑ i ∈ Finset.range k, (β.coeff i : ZMod N) * (t : ZMod N) ^ i).val
          : ℤ) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons, ih, Finset.sum_range_succ]
      congr 2
      rw [Int.cast_add, Int.cast_mul, res_cast]
      ring
  have := key (β.natDegree + 1) 0
  rw [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add] at this
  rw [this, eval_eq_sum_range]
  push_cast
  rfl

end Residues

theorem out_gamInvC (hN : P.N ≠ 0) (m : ℤ) (ι : Side) (ab : ℤ × ℤ)
    (hu : IsUnit (((cdS σ ι * (ab.1 - ab.2 * m) : ℤ)) : ZMod P.N)) (ω : ℕ → Bool) :
    (gamInvC prim σ m ι ab).out ω =
      some (((((cdS σ ι * (ab.1 - ab.2 * m) : ℤ)) : ZMod P.N)⁻¹).val : ℤ) := by
  rw [gamInvC, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind, prim.out_subC,
    Option.bind_some, Comp.out_bind, DetCost.out_run, Option.bind_some,
    out_invModC prim hN _ hu]

theorem one_le_d : 1 ≤ σ.C.d := by
  show 1 ≤ σ.C.P.d
  unfold Params.d; omega

theorem out_sideYC (hN : 2 ≤ P.N) (rs : List PRel) (ι : Side) (β : ℤ[X])
    (hd : IsUnit (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) :
      ZMod P.N))
    (hγ : ∀ r ∈ rs, ∀ y ∈ sideList r ι, IsUnit (γv σ ι y.1)) (ω : ℕ → Bool) :
    (sideYC prim σ σ.C.mN rs ι β).out ω = some
      ((((β.eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) *
        (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) :
          ZMod P.N)⁻¹ *
        (((rs.flatMap fun r => sideList r ι).filter (fun x => x.2 = -1)).map fun x =>
          ((cdS σ ι * (x.1.1 - x.1.2 * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N)⁻¹).prod).val : ℤ) := by
  have : NeZero P.N := ⟨by omega⟩
  rw [sideYC, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    out_hornModC prim hN, Option.bind_some, Comp.out_bind, out_fdC prim σ.C (σ.X.vec ι),
    ← eval_derivative_ftil σ.C (σ.X.vec ι) _ (one_le_d σ), Option.bind_some, Comp.out_bind,
    out_invModC prim (by omega) _ hd, Option.bind_some, Comp.out_bind,
    out_listC_mem (fun y : (ℤ × ℤ) × ℤ =>
      (((((cdS σ ι * (y.1.1 - y.1.2 * (σ.C.mN : ℤ)) : ℤ)) : ZMod P.N)⁻¹).val : ℤ))
      _ (fun y hy ω => out_gamInvC prim σ (by omega) _ ι y.1 ?_ ω), Option.bind_some,
    out_prodModC prim hN]
  · simp only [List.map_cons, List.prod_cons, res_cast, List.map_map, Function.comp_def]
    rw [mul_assoc]
  · obtain ⟨hy, -⟩ := List.mem_filter.1 hy
    obtain ⟨r, hr, hy⟩ := List.mem_flatMap.1 hy
    exact hγ r hr y hy

theorem out_primeYC (hN : 2 ≤ P.N) (rs : List PRel) {p : ℕ} (hp : p.Prime)
    (hu : IsUnit (((p : ℤ)) : ZMod P.N)) (ω : ℕ → Bool) :
    (primeYC prim (P := P) rs p).out ω =
      some ((zpowN (((p : ℤ)) : ZMod P.N) ((rs.map fun r => expU r p).sum / 2)).val : ℤ) := by
  rw [primeYC, Comp.out_bind, out_listC (fun x : PRel × (ℕ × DescRel) =>
      -(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * (x.2.2.nrat.natAbs.factorization p : ℤ))
      (fun x ω => Comp.out_bind_pure_of (out_vpC prim hp _) _ ω), Option.bind_some,
    Comp.out_bind, out_halfSumC, Option.bind_some, out_zpowC prim hN _ _ (fun _ => hu)]
  congr 4
  rw [List.map_flatMap, sum_flatMap_int]
  congr 1
  refine congrArg (fun l : List ℤ => l.sum) (List.map_congr_left fun r _ => ?_)
  simp [expU, List.map_map, Function.comp_def]

/-- The hypotheses under which `yzComp` computes `Y`: `N ≥ 2`, the bases raised in `Y` are units
(`UnitsOK`), and so are `f̃′_ι(c_{ι,d} m_N)` and the values `c_{ι,d}(a − b m_N)` of the pairs of
the relations `rs` (all true on the good event of the proof of Theorem 1.1, Step 3). -/
structure YOK (rs : List PRel) : Prop where
  two_le : 2 ≤ P.N
  units : UnitsOK σ
  deriv : ∀ ι, IsUnit
    (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N)
  gam : ∀ r ∈ rs, ∀ ι, ∀ y ∈ sideList r ι, IsUnit (γv σ ι y.1)

theorem out_yC (pl : List ℕ) (hpl : pl = primesB (P := P)) (rs : List PRel) (β₁ β₂ : ℤ[X])
    (h : YOK σ rs) (ω : ℕ → Bool) :
    (yC prim σ pl rs β₁ β₂).out ω =
      some ((Yval σ rs fun ι => match ι with | .one => β₁ | .two => β₂).val : ℤ) := by
  subst hpl
  have hN := h.two_le
  have : NeZero P.N := ⟨by omega⟩
  have hNC : σ.C.N = P.N := by rw [PolyCtx.N, σ.hP]
  have hcop : Nat.Coprime σ.C.g₁ σ.C.N := by
    rw [hNC]
    have := h.units.g1
    rw [Int.cast_natCast] at this
    exact (ZMod.isUnit_iff_coprime _ _).1 this
  unfold yC
  rw [Comp.out_bind, σ.C.out_mNC prim (by omega) hcop, Option.bind_some,
    Comp.out_bind, out_halfSumC, Option.bind_some,
    Comp.out_bind, out_zpowC prim hN _ _ (fun _ => h.units.cd1), Option.bind_some,
    Comp.out_bind, out_halfSumC, Option.bind_some,
    Comp.out_bind, out_zpowC prim hN _ _ (fun _ => h.units.cd2), Option.bind_some,
    Comp.out_bind, out_halfSumC, Option.bind_some,
    Comp.out_bind, out_zpowC prim hN _ _ (fun _ => h.units.g1), Option.bind_some,
    Comp.out_bind, out_listC_mem (fun p : ℕ =>
      ((zpowN (((p : ℤ)) : ZMod P.N) ((rs.map fun r => expU r p).sum / 2)).val : ℤ)) _
      (fun p hp ω => out_primeYC prim hN rs (mem_primesB hp) (h.units.primes p hp) ω),
    Option.bind_some,
    Comp.out_bind, out_sideYC prim σ hN rs .one β₁ (h.deriv _) (fun r hr => h.gam r hr _),
    Option.bind_some,
    Comp.out_bind, out_sideYC prim σ hN rs .two β₂ (h.deriv _) (fun r hr => h.gam r hr _),
    Option.bind_some, out_prodModC prim hN]
  simp only [sum_flatMap_int, sum_expCTerms, sum_expGTerms, List.map_cons, List.prod_cons,
    res_cast, List.map_map, Function.comp_def]
  unfold Yval
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring_nf

open Classical in
/-- `∏_{m ∈ T_x}` as the product over the increasing list of positions. -/
theorem prod_Tset {M : Type} [CommMonoid M] {R : ℕ} (x : Fin R → ZMod 2) (f : ℕ → M) :
    ∏ i ∈ Tset x, f i = ((tList x).map f).prod := by
  have hnd : (tList x).Nodup :=
    List.Nodup.map Fin.val_injective (List.Nodup.filter _ (List.nodup_finRange R))
  have hT : Tset x = (tList x).toFinset := by
    ext i
    simp [Tset, tList]
  rw [hT, List.prod_toFinset f hnd]

theorem mem_rsOf {L : List (ZMod P.N × PRel)} {x : Fin L.length → ZMod 2} {r : PRel}
    (h : r ∈ rsOf L x) : r ∈ L.map Prod.snd := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨L[i], List.getElem_mem _, rfl⟩

/-- **The value of `yzComp`** is `yzVal` (Steps 4–5's `Y`, checks, `Z`, `d*`), under `YOK` for
the relations of `T_x`. -/
theorem out_yzComp (pl : List ℕ) (hpl : pl = primesB (P := P)) (zs ms : List ℕ)
    (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X])
    (h : YOK σ (rsOf L (xvec xs lam))) (ω : ℕ → Bool) :
    (yzComp prim σ pl zs ms L xs lam β₁ β₂).out ω = some (yzVal σ zs ms L xs lam β₁ β₂) := by
  have hN := h.two_le
  have : NeZero P.N := ⟨by omega⟩
  unfold yzComp yzVal
  rw [Comp.out_bind, out_yC prim σ _ hpl _ _ _ h, Option.bind_some, Comp.out_bind, prim.out_gcdC,
    Option.bind_some, Comp.out_bind, out_mulModC prim (by omega), Option.bind_some,
    Comp.out_bind, out_prodModC prim hN, Option.bind_some]
  dsimp only
  generalize Yval σ (rsOf L (xvec xs lam)) (fun ι => match ι with | .one => β₁ | .two => β₂) = Y
  have hc : (Int.gcd (Y.val : ℤ) (P.N : ℤ) = 1 ∧
      ((((Y.val : ℤ) * (Y.val : ℤ) : ℤ) : ZMod P.N).val : ℤ) =
        ((((tList (xvec xs lam)).map fun i => (((L.map Prod.fst).getD i 1).val : ℤ)).map
          (Int.cast : ℤ → ZMod P.N)).prod.val : ℤ)) ↔
      (IsUnit Y ∧ Y ^ 2 = ∏ i ∈ Tset (xvec xs lam), (L.map Prod.fst).getD i 1) := by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val, Nat.cast_inj,
      (ZMod.val_injective P.N).eq_iff, Int.cast_mul, res_cast, prod_Tset, List.map_map,
      Function.comp_def]
    simp only [res_cast, sq]
  by_cases hY : IsUnit Y ∧ Y ^ 2 = ∏ i ∈ Tset (xvec xs lam), (L.map Prod.fst).getD i 1
  · rw [if_pos (hc.2 hY), if_pos hY, Comp.out_bind, out_prodModC prim hN, Option.bind_some,
      Comp.out_bind, prim.out_subC, Option.bind_some,
      Comp.out_bind_pure_of (prim.out_gcdC _ _)]
    have hd : Int.gcd ((((((tList (xvec xs lam)).map fun i =>
          ((zs.getD (ms.getD i 0) 0 : ℕ) : ℤ)).map (Int.cast : ℤ → ZMod P.N)).prod.val : ℤ)) -
          (Y.val : ℤ)) (P.N : ℤ) =
        Nat.gcd ((∏ i ∈ Tset (xvec xs lam), ((zs.getD (ms.getD i 0) 0 : ℕ) : ZMod P.N)) - Y).val
          P.N := by
      rw [← Int.gcd_emod, ← ZMod.val_intCast, Int.gcd_natCast_natCast]
      congr 2
      rw [Int.cast_sub, res_cast, res_cast, prod_Tset, List.map_map, Function.comp_def]
      simp only [Int.cast_natCast]
    rw [hd]
  · rw [if_neg (mt hc.1 hY), if_neg hY]
    rfl

/-- **Steps 4–5** (Definition 6.1, PDF p. 46) compute `step45V`: when the stored `D_row` is
`R_tot − 3 = D_row(σ)` and every stored parity vector is `Phase.parity` of its relation,
`step45C` is Step 4 with the paper's finisher (`Phase.finish (paperFinisher P)`) followed by
Step 5 (`YOK` for the accepted relations: `Y` is computed in `G_N`). -/
theorem out_step45C [StatedStepCosts prim.C] (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc))
    (hD : D.2.1.1 - 3 = Drow D.1) (hpl : D.2.2.1 = primesB (P := P))
    (hpv : ∀ x ∈ acc, x.2.2.2 = parity D.1 (accRel x.2))
    (hY : YOK D.1 ((accList (P := P) acc).map Prod.snd)) (ω : ℕ → Bool) :
    (step45C prim D zs acc).out ω =
      some (step45V D.1 zs (acc.map Prod.fst) (accList (P := P) acc)) := by
  have hk : Gauss.gaussKernel (storedV acc (D.2.1.1 - 3)) =
      (paperFinisher P).kernel D.1 (Vmat D.1 (accList (P := P) acc)) := by
    rw [storedV_eq D.1 acc hD hpv]
    exact gaussKernel_castD hD _
  have hdr : (((D.2.1.1 : ℕ) : ℤ) - 3).toNat = D.2.1.1 - 3 := by omega
  unfold step45C step45V
  rw [finish_eq]
  rw [Comp.out_bind, prim.out_subC, Option.bind_some]
  dsimp only
  rw [hdr]
  simp only [Comp.out_bind]
  change ((Comp.pure (Gauss.gaussKernel (storedV acc (D.2.1.1 - 3)))).out
    (evens (odds ω))).bind _ = _
  rw [hk]
  generalize (paperFinisher P).kernel D.1 (Vmat D.1 (accList (P := P) acc)) = k
  rcases k with _ | xs
  · rfl
  · rw [show (Comp.pure (some xs) : Comp _).out (evens (odds ω)) = some (some xs) from rfl,
      Option.bind_some]
    dsimp only
    rw [Comp.out_bind, Comp.out_iterate_foldl _ (fun lam st => firstStep (lamV D.1 _ xs) st lam)
      (out_lamPass prim D.1 _ xs), Option.bind_some]
    have hf : lambdas.foldl (fun st lam => firstStep (lamV D.1 _ xs) st lam) none =
        (lambdas.filterMap (lamV D.1 (accList (P := P) acc) xs)).head? :=
      foldl_firstStep _ lambdas none
    rw [hf, candOf_eq, ← List.map_filterMap, List.head?_map]
    generalize (lambdas.filterMap (lamV D.1 (accList (P := P) acc) xs)).head? = o
    rcases o with _ | ⟨lam, β₁, β₂⟩
    · rfl
    · simp only [Option.map_some]
      rw [out_yzComp prim D.1 _ hpl _ _ _ xs lam β₁ β₂ ⟨hY.two_le, hY.units, hY.deriv,
        fun r hr => hY.gam r (mem_rsOf hr)⟩]
      unfold yzVal
      dsimp only
      split_ifs <;> (try dsimp only) <;> (try split_ifs) <;>
        first | rfl | (exfalso; contradiction)

end PhaseC

end IntegerFactorization
