module

public import IntegerFactorization.Sec5.Certification

@[expose] public section

/-!
# Parity of the lengths of `Γ = ∏ γ(a_ν, b_ν)^{σ_ν}` at a maximal ideal of `A = ℤ[θ]`

Ideal-level half of the length bookkeeping of Step 4 (Lemma 5.1(1)); no setup `σ` involved.
For a maximal `𝔭 ∋ p`, `p ∤ c_d`, the length `l_𝔭(γ(a, b))` is `v_p(f(a, b))` at
`𝔭₀(p, a, b) = (p, θ − s₀)` and `0` at every other prime. Hence `l_𝔭(Γ)` is, modulo `2`, either
`0` (no entry has `𝔭₀ = 𝔭`) or the sum `∑_ν lvF(p, t, a_ν, b_ν)` for the class `t = s₀` of `𝔭`.
-/

namespace IntegerFactorization

open NumberField Polynomial

section IdealPar

/-- A maximal ideal of `A = ℤ[θ]` contains a prime number. -/
theorem exists_prime_mem {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ (p : monoOrder θ) ∈ 𝔭 := by
  have : Algebra.IsIntegral ℤ (monoOrder θ) := inferInstance
  have hm : (𝔭.comap (algebraMap ℤ (monoOrder θ))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (fun x => Algebra.IsIntegral.isIntegral x) 𝔭
  obtain ⟨g, hg⟩ :=
      (IsPrincipalIdealRing.principal (𝔭.comap (algebraMap ℤ (monoOrder θ)))).principal
  have hI0 : 𝔭.comap (algebraMap ℤ (monoOrder θ)) ≠ ⊥ := by
    intro h0
    rw [h0] at hm
    have := hm.1.2 (Ideal.span {(2 : ℤ)}) (by
      rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]; norm_num)
    rw [Ideal.span_singleton_eq_top] at this
    exact absurd this (by norm_num [Int.isUnit_iff])
  have hg0 : g ≠ 0 := by
    intro h; apply hI0; rw [hg, h]; simp
  have hprime : Prime g := by
    rw [← Ideal.span_singleton_prime hg0, show Ideal.span {g} = _ from hg.symm]; exact hm.isPrime
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hprime, ?_⟩
  have hmem : algebraMap ℤ (monoOrder θ) g ∈ 𝔭 := by
    have : g ∈ 𝔭.comap (algebraMap ℤ (monoOrder θ)) := by
      rw [hg]; exact Ideal.mem_span_singleton_self g
    exact this
  rcases Int.natAbs_eq g with h | h
  · have e : ((g.natAbs : ℕ) : monoOrder θ) = algebraMap ℤ (monoOrder θ) g := by
      rw [← Int.cast_natCast, ← h]; simp
    rw [e]; exact hmem
  · have e : ((g.natAbs : ℕ) : monoOrder θ) = -algebraMap ℤ (monoOrder θ) g := by
      have h' : ((g.natAbs : ℕ) : ℤ) = -g := by omega
      rw [← Int.cast_natCast, h']; simp
    rw [e]; exact 𝔭.neg_mem hmem

/-- The length of a nonzero `a ∈ A` seen in `K`. -/
theorem lenK_coe {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsPrime) {a : monoOrder θ} (ha : a ≠ 0) :
    lenK θ 𝔭 h𝔭 ((a : 𝓞 K) : K) = ((lenAt 𝔭 h𝔭 a).toNat : ℤ) := by
  have := h𝔭
  have h := Lengths.lenK_eq θ 𝔭 (x := ((a : 𝓞 K) : K)) (a := a) (b := 1) ha one_ne_zero (by simp)
  rw [h, Lengths.lenAt_one]
  simp

/-- `lenK` of a signed product (signs `±1`) of nonzero elements. -/
theorem lenK_prod_zpow {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal)
    (ents : List ((ℤ × ℤ) × ℤ)) (g : (ℤ × ℤ) × ℤ → K) (hg : ∀ e ∈ ents, g e ≠ 0)
    (hs : ∀ e ∈ ents, e.2 = 1 ∨ e.2 = -1) :
    lenK θ 𝔭 h𝔭.isPrime (ents.map fun e => g e ^ e.2).prod =
      (ents.map fun e => e.2 * lenK θ 𝔭 h𝔭.isPrime (g e)).sum := by
  induction ents with
  | nil => simpa using lenK_one θ hθ 𝔭 h𝔭
  | cons e es ih =>
    have hge := hg e List.mem_cons_self
    have hrest : (es.map fun e => g e ^ e.2).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro h0
      obtain ⟨e', he', h0'⟩ := List.mem_map.1 h0
      exact zpow_ne_zero _ (hg e' (List.mem_cons_of_mem _ he')) h0'
    have ih' := ih (fun e he => hg e (List.mem_cons_of_mem _ he))
      (fun e he => hs e (List.mem_cons_of_mem _ he))
    rw [List.map_cons, List.prod_cons, lenK_mul θ hθ 𝔭 h𝔭 _ _ (zpow_ne_zero _ hge) hrest, ih',
      List.map_cons, List.sum_cons]
    rcases hs e List.mem_cons_self with h | h
    · rw [h, zpow_one, one_mul]
    · rw [h, zpow_neg_one, lenK_inv θ hθ 𝔭 h𝔭 _ hge]; ring

namespace FormField

variable (F : FormField)

/-- `lv_F(p, t, a, b)`: `v_p(f(a, b))` if `p ∣ f(a, b)` and `t ≡ c_d a b⁻¹ (mod p)`, else `0`. -/
noncomputable def lvF (p t : ℕ) (a b : ℤ) : ℕ :=
  by classical exact
    if (p : ℤ) ∣ F.fab a b ∧
        ((t : ℕ) : ZMod p) = (F.cd : ZMod p) * (a : ZMod p) * (b : ZMod p)⁻¹
    then padicValInt p (F.fab a b) else 0

/-- Distinct `s` give distinct ideals `𝔭₀ = (p, θ − s)`. -/
theorem pOf_inj {p : ℕ} (hp : p.Prime) (a b a' b' : ℤ)
    (hmax : (F.pOf p a b).IsMaximal) (h : F.pOf p a b = F.pOf p a' b') :
    F.sOf p a b = F.sOf p a' b' := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hs1 : F.θA - ((F.sOf p a b : ℕ) : monoOrder F.θ) ∈ F.pOf p a b :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hs2 : F.θA - ((F.sOf p a' b' : ℕ) : monoOrder F.θ) ∈ F.pOf p a b := by
    rw [h]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : ((F.sOf p a' b' : ℕ) : monoOrder F.θ) - ((F.sOf p a b : ℕ) : monoOrder F.θ) ∈
      F.pOf p a b := by
    have := Ideal.sub_mem _ hs1 hs2
    simpa using this
  have hpm : (p : monoOrder F.θ) ∈ F.pOf p a b := Ideal.subset_span (Set.mem_insert _ _)
  by_contra hne
  have hl1 : F.sOf p a b < p := by unfold FormField.sOf; exact ZMod.val_lt _
  have hl2 : F.sOf p a' b' < p := by unfold FormField.sOf; exact ZMod.val_lt _
  have hndvd : ¬ (p : ℤ) ∣ ((F.sOf p a' b' : ℕ) : ℤ) - (F.sOf p a b : ℕ) := by
    intro hdv
    have h1 : ((F.sOf p a' b' : ℕ) : ZMod p) = ((F.sOf p a b : ℕ) : ZMod p) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdv
      push_cast at this
      linear_combination this
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.mod_eq_of_lt hl2, Nat.mod_eq_of_lt hl1] at h1
    exact hne h1.symm
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hndvd
  have h1 : (1 : monoOrder F.θ) ∈ F.pOf p a b := by
    have := congrArg (Int.cast : ℤ → monoOrder F.θ) huv
    push_cast at this
    rw [← this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hd)
  exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem γ_ne_zero (hF : F.Hyp) (a b : ℤ) (hf : F.fab a b ≠ 0) : F.γ a b ≠ 0 := by
  intro h0
  have h := F.norm_γ hF a b
  rw [h0] at h
  have hcd : F.cd ≠ 0 := by have := hF.2.2.2.2.1; omega
  simp only [ZeroMemClass.coe_zero, Algebra.norm_zero] at h
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact hcd (pow_eq_zero_iff (by have := hF.2.2.2.1; omega) |>.1 h1)
  · exact hf h1

theorem γK_ne_zero (hF : F.Hyp) (a b : ℤ) (hf : F.fab a b ≠ 0) : F.γK a b ≠ 0 := by
  intro h0
  apply F.γ_ne_zero hF a b hf
  apply Subtype.ext
  apply RingOfIntegers.coe_injective
  simpa [FormField.γK] using h0

/-- Length of `γ(a, b)` at a maximal `𝔭 ∋ p` (Lemma 5.1(1)). -/
theorem lenK_γ (hC : ClassicalInputs)
    (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) (hf : F.fab a b ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpc : ¬ (p : ℤ) ∣ F.cd) (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal)
    (hpm : (p : monoOrder F.θ) ∈ 𝔭) :
    lenK F.θ 𝔭 h𝔭.isPrime (F.γK a b) =
      if (p : ℤ) ∣ F.fab a b ∧ 𝔭 = F.pOf p a b then (padicValInt p (F.fab a b) : ℤ) else 0 := by
  have hγ0 := F.γ_ne_zero hF a b hf
  have hl : lenK F.θ 𝔭 h𝔭.isPrime (F.γK a b) =
      ((lenAt 𝔭 h𝔭.isPrime (F.γ a b)).toNat : ℤ) := lenK_coe F.θ 𝔭 h𝔭.isPrime hγ0
  have h511 := (lemma_5_1_1 hC F hF a b hab).2 p hp hpc
  by_cases hdvd : (p : ℤ) ∣ F.fab a b
  · obtain ⟨hnb, h₀, -, hlen, hother⟩ := h511.2 hdvd
    by_cases hE : 𝔭 = F.pOf p a b
    · subst hE
      rw [hl, ite_eq_left ⟨hdvd, rfl⟩]
      have : lenAt (F.pOf p a b) h𝔭.isPrime (F.γ a b) = (padicValInt p (F.fab a b) : ℕ∞) :=
        hlen
      rw [this]
      simp
    · rw [hl, ite_eq_right (fun h => hE h.2)]
      have := hother 𝔭 h𝔭 hpm hE
      rw [this]; simp
  · rw [hl, ite_eq_right (fun h => hdvd h.1)]
    have := h511.1 hdvd 𝔭 h𝔭 hpm
    rw [this]; simp

/-- **Ideal-level parity**: for a maximal `𝔭 ∋ p` (`p ∤ c_d`), the length of `Γ` is either even or
`≡ ∑_ν lvF(p, t, a_ν, b_ν) (mod 2)` for a class `t < p` with `f̃(t) ≡ 0 (mod p)`. -/
theorem lenK_parity (hC : ClassicalInputs)
    (hF : F.Hyp) {p : ℕ} (hp : p.Prime) (hpc : ¬ (p : ℤ) ∣ F.cd)
    (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal) (hpm : (p : monoOrder F.θ) ∈ 𝔭)
    (ents : List ((ℤ × ℤ) × ℤ)) (hcop : ∀ e ∈ ents, Int.gcd e.1.1 e.1.2 = 1)
    (hpos : ∀ e ∈ ents, 0 < F.fab e.1.1 e.1.2) (hsg : ∀ e ∈ ents, e.2 = 1 ∨ e.2 = -1) :
    Even (lenK F.θ 𝔭 h𝔭.isPrime (ents.map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod) ∨
    ∃ t : ℕ, t < p ∧ (p : ℤ) ∣ F.ftil.eval (t : ℤ) ∧
      Even (lenK F.θ 𝔭 h𝔭.isPrime (ents.map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod -
        ((ents.map fun e => F.lvF p t e.1.1 e.1.2).sum : ℕ)) := by
  classical
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hne : ∀ e ∈ ents, F.fab e.1.1 e.1.2 ≠ 0 := fun e he => (hpos e he).ne'
  have hlp := lenK_prod_zpow F.θ hF.1 𝔭 h𝔭 ents (fun e => F.γK e.1.1 e.1.2)
    (fun e he => F.γK_ne_zero hF _ _ (hne e he)) hsg
  beta_reduce at hlp
  rw [hlp]
  have hlen : ∀ e ∈ ents, lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2) =
      if (p : ℤ) ∣ F.fab e.1.1 e.1.2 ∧ 𝔭 = F.pOf p e.1.1 e.1.2 then
        (padicValInt p (F.fab e.1.1 e.1.2) : ℤ) else 0 :=
    fun e he => F.lenK_γ hC hF _ _ (hcop e he) (hne e he) hp hpc 𝔭 h𝔭 hpm
  -- sign does not matter modulo 2
  have hpar : ∀ (c : ℤ) (e : (ℤ × ℤ) × ℤ), (e.2 = 1 ∨ e.2 = -1) → Even (e.2 * c - c) := by
    intro c e he
    rcases he with h | h
    · rw [h]; simp
    · rw [h]; exact ⟨-c, by ring⟩
  by_cases hex : ∃ e ∈ ents, (p : ℤ) ∣ F.fab e.1.1 e.1.2 ∧ 𝔭 = F.pOf p e.1.1 e.1.2
  · right
    obtain ⟨e₀, he₀, hd₀, hE₀⟩ := hex
    refine ⟨F.sOf p e₀.1.1 e₀.1.2, ?_, ?_, ?_⟩
    · unfold FormField.sOf; exact ZMod.val_lt _
    · exact F.sOf_root hF _ _ (hcop e₀ he₀) hp hpc hd₀
    · -- compare the two sums termwise
      have hterm : ∀ e ∈ ents, Even (e.2 * lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2) -
          (F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2 : ℕ)) := by
        intro e he
        have hc : lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2) =
            (F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2 : ℕ) := by
          rw [hlen e he]
          by_cases hc : (p : ℤ) ∣ F.fab e.1.1 e.1.2 ∧ 𝔭 = F.pOf p e.1.1 e.1.2
          · have hmax : (F.pOf p e.1.1 e.1.2).IsMaximal := hc.2 ▸ h𝔭
            have hs : F.sOf p e.1.1 e.1.2 = F.sOf p e₀.1.1 e₀.1.2 :=
              F.pOf_inj hp _ _ _ _ hmax (hc.2.symm.trans hE₀)
            have hcond : (p : ℤ) ∣ F.fab e.1.1 e.1.2 ∧
                ((F.sOf p e₀.1.1 e₀.1.2 : ℕ) : ZMod p) =
                  (F.cd : ZMod p) * (e.1.1 : ZMod p) * (e.1.2 : ZMod p)⁻¹ :=
              ⟨hc.1, by rw [← hs]; exact F.sOf_cast p e.1.1 e.1.2⟩
            have hlv : F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2 =
                padicValInt p (F.fab e.1.1 e.1.2) := by
              unfold FormField.lvF; rw [ite_eq_left hcond]
            rw [ite_eq_left hc, hlv]
          · have hcond : ¬ ((p : ℤ) ∣ F.fab e.1.1 e.1.2 ∧
                ((F.sOf p e₀.1.1 e₀.1.2 : ℕ) : ZMod p) =
                  (F.cd : ZMod p) * (e.1.1 : ZMod p) * (e.1.2 : ZMod p)⁻¹) := by
              rintro ⟨hd, hcast⟩
              apply hc
              refine ⟨hd, ?_⟩
              have hs : F.sOf p e.1.1 e.1.2 = F.sOf p e₀.1.1 e₀.1.2 := by
                have h1 : ((F.sOf p e.1.1 e.1.2 : ℕ) : ZMod p) =
                    ((F.sOf p e₀.1.1 e₀.1.2 : ℕ) : ZMod p) := by
                  rw [F.sOf_cast p e.1.1 e.1.2, hcast]
                rw [ZMod.natCast_eq_natCast_iff'] at h1
                have l1 : F.sOf p e.1.1 e.1.2 < p := by unfold FormField.sOf; exact ZMod.val_lt _
                have l2 : F.sOf p e₀.1.1 e₀.1.2 < p := by
                  unfold FormField.sOf; exact ZMod.val_lt _
                rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h1
              rw [hE₀]
              unfold FormField.pOf
              rw [hs]
            have hlv : F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2 = 0 := by
              unfold FormField.lvF; rw [ite_eq_right hcond]
            rw [ite_eq_right hc, hlv]
            simp
        rw [hc]
        exact hpar _ e (hsg e he)
      -- sum of even differences
      have key : ∀ l : List ((ℤ × ℤ) × ℤ), (∀ e ∈ l, Even (e.2 * lenK F.θ 𝔭 h𝔭.isPrime
          (F.γK e.1.1 e.1.2) - (F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2 : ℕ))) →
          Even ((l.map fun e => e.2 * lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2)).sum -
            ((l.map fun e => F.lvF p (F.sOf p e₀.1.1 e₀.1.2) e.1.1 e.1.2).sum : ℕ)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e l ih =>
          intro h
          have h1 := h e List.mem_cons_self
          have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          have hh := h1.add h2
          convert hh using 1
          ring
      exact key ents hterm
  · left
    push Not at hex
    have h0 : ∀ e ∈ ents, e.2 * lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2) = 0 := by
      intro e he
      rw [hlen e he, ite_eq_right (by
        intro h; exact hex e he h.1 h.2)]
      simp
    have : (ents.map fun e => e.2 * lenK F.θ 𝔭 h𝔭.isPrime (F.γK e.1.1 e.1.2)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h0 e he
    rw [this]
    exact ⟨0, by simp⟩

end FormField

end IdealPar

end IntegerFactorization
