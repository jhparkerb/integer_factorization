module

public import IntegerFactorization.Sec3.Lemma364.SlopeSeparation

@[expose] public section

/-!
# Lemma 3.6(4), part 3: skeleton sub-lemmas (Pass 2).
-/

namespace IntegerFactorization

open Real

/-! ### Skeleton sub-lemmas for steps (iii), (ii), `f♭`, and `f''` (Pass 2) -/

/-- Union bound over a finite index set: `#{w ∈ A : ∃ f ∈ I, p f w} ≤ |I| · c`. -/
theorem card_filter_exists_mem_le {α β : Type*} [DecidableEq α] (A : Finset α) (I : Finset β)
    (p : β → α → Prop) [∀ f, DecidablePred (p f)] [DecidablePred fun w => ∃ f ∈ I, p f w]
    (c : ℝ) (h : ∀ f ∈ I, (((A.filter (p f)).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => ∃ f ∈ I, p f w).card : ℕ) : ℝ) ≤ I.card * c :=
  card_filter_le_of_cover A I _ p c (fun _ _ hw => hw) h

/-- `E_q²/q ≤ 110 |A₀|` from the lower bound on `|A₀|`. -/
theorem Eq_div_q_le {E q A : ℝ} (hq : 0 < q) (hAE : E ^ 2 / (110 * q) ≤ A) :
    E ^ 2 / q ≤ 110 * A := by
  rw [div_le_iff₀ (mul_pos (by norm_num) hq)] at hAE
  rw [div_le_iff₀ hq]
  nlinarith

/-- `s` is powerful: every prime dividing `s` divides it at least twice. -/
def PowerfulNat (s : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → p ^ 2 ∣ s

/-- Every powerful `s > 0` is `a³c²`. -/
theorem powerful_decomp {s : ℕ} (hs : 0 < s) (h : PowerfulNat s) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ s = a ^ 3 * c ^ 2 := by
  obtain ⟨b, a, hab, hsqf⟩ := exists_sq_mul_squarefree s
  have ha : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hpb : ∀ p, p.Prime → p ∣ a → p ∣ b := by
    intro p hp hpa
    by_contra hpb
    have hps : p ∣ s := by rw [← hab]; exact Dvd.dvd.mul_left hpa _
    have hp2 : p ^ 2 ∣ s := h p hp hps
    rw [← hab] at hp2
    have hcop : Nat.Coprime (p ^ 2) (b ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)
    have hpa2 : p ^ 2 ∣ a := hcop.dvd_of_dvd_mul_left hp2
    have hu : IsUnit p := hsqf p (by rw [← sq]; exact hpa2)
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 hu)
  have hadvb : a ∣ b := by
    rw [← Nat.factorization_le_iff_dvd ha hb]
    refine Finsupp.le_def.2 fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpa : p ∣ a
      · exact le_trans (hsqf.natFactorization_le_one p)
          (hp.factorization_pos_of_dvd hb (hpb p hp hpa))
      · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  obtain ⟨c, hc⟩ := hadvb
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hb hc
  exact ⟨a, c, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hc0, by rw [← hab, hc]; ring⟩

theorem key_ineq {x y : ℝ} (hx : 0 < x) (hxy : x < y) (h : y ^ 2 = x ^ 2 + 1) :
    1 / (y ^ 2 * y) ≤ 2 / x - 2 / y := by
  have hy : 0 < y := lt_trans hx hxy
  have e : 2 / x - 2 / y - 1 / (y ^ 2 * y) = (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) := by
    field_simp
  have h1 : (2 * y ^ 3 - 2 * x * y ^ 2 - x) * (x + y) = 2 * y ^ 2 - x ^ 2 - x * y := by
    linear_combination (2 * y ^ 2) * h
  have h2 : 0 ≤ 2 * y ^ 2 - x ^ 2 - x * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (by linarith : (0 : ℝ) ≤ 2 * y + x)]
  have hnum : 0 ≤ 2 * y ^ 3 - 2 * x * y ^ 2 - x := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < x + y)
    linarith
  have : 0 ≤ (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) :=
    div_nonneg hnum (by positivity)
  linarith

theorem sum_inv_pow32_le (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 (n + 1), 1 / ((a : ℝ) * Real.sqrt a) ≤
      3 - 2 / Real.sqrt ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : (((n + 1 + 1 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
    have e2 : (((n + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e1, e2]
    have hx : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hxy : Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hy2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = Real.sqrt ((n : ℝ) + 1) ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have key := key_ineq hx hxy hy2
    rw [Real.sq_sqrt (by positivity)] at key
    linarith

open Classical in
/-- `#{s ≤ X powerful} ≤ 3 √X` (PDF p. 27: every powerful integer is `u²v³`, so the count is
at most `ζ(3/2) X^{1/2}`). -/
theorem powerful_card_le (X : ℕ) :
    ((((Finset.Icc 1 X).filter PowerfulNat).card : ℕ) : ℝ) ≤ 3 * Real.sqrt X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, X = n + 1 := ⟨X - 1, by omega⟩
  have hsub : (Finset.Icc 1 (n + 1)).filter PowerfulNat ⊆
      (Finset.Icc 1 (n + 1)).biUnion (fun a =>
        (((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1)).image
          (fun c => a ^ 3 * c ^ 2)) := by
    intro s hs
    obtain ⟨hsI, hpow⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hsI
    obtain ⟨a, c, ha, hc, hsac⟩ := powerful_decomp (by omega) hpow
    have hA : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have hA3 : a ^ 3 ≤ s := by
      rw [hsac]
      calc a ^ 3 = a ^ 3 * 1 := (mul_one _).symm
        _ ≤ a ^ 3 * c ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hc)
    have hC : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    have hC2 : c ^ 2 ≤ s := by
      rw [hsac]
      calc c ^ 2 = 1 * c ^ 2 := (one_mul _).symm
        _ ≤ a ^ 3 * c ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ ha)
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_Icc.2 ⟨ha, by omega⟩,
      Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hc, by omega⟩,
        by rw [← hsac]; exact h2⟩, hsac.symm⟩⟩
  have hXr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hper : ∀ a ∈ Finset.Icc 1 (n + 1),
      ((((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1)).card : ℝ) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / ((a : ℝ) * Real.sqrt a)) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.1 ha).1
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 hapos
    have hq : 0 < (a : ℝ) * Real.sqrt a := mul_pos hapos hsa
    have hmem : ∀ c ∈ (Finset.Icc 1 (n + 1)).filter (fun c => a ^ 3 * c ^ 2 ≤ n + 1),
        c ∈ Finset.Icc 1 ⌊Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a)⌋₊ := by
      intro c hc
      obtain ⟨hcI, hcle⟩ := Finset.mem_filter.1 hc
      have hc1 := (Finset.mem_Icc.1 hcI).1
      refine Finset.mem_Icc.2 ⟨hc1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hq]
      have hsq : ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 = (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hapos.le]; ring
      have hle : (a : ℝ) ^ 3 * (c : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcle
      have h0 : 0 ≤ (c : ℝ) * ((a : ℝ) * Real.sqrt a) := by positivity
      have := Real.sqrt_le_sqrt (show ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) by
        rw [hsq]; exact hle)
      rwa [Real.sqrt_sq h0] at this
    have hc1 := Finset.card_le_card (fun c hc => hmem c hc)
    rw [Nat.card_Icc] at hc1
    have hfl := Nat.floor_le (div_nonneg (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)) hq.le)
    have : (((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1).card : ℝ) ≤
        ⌊Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a)⌋₊ := by
      exact_mod_cast (by simpa using hc1)
    calc _ ≤ _ := this
      _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a) := hfl
      _ = _ := by rw [mul_one_div]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((((Finset.Icc 1 (n + 1)).filter PowerfulNat).card : ℕ) : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 (n + 1), (((((Finset.Icc 1 (n + 1)).filter fun c =>
        a ^ 3 * c ^ 2 ≤ n + 1)).image (fun c => a ^ 3 * c ^ 2)).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ a ∈ Finset.Icc 1 (n + 1), (((((Finset.Icc 1 (n + 1)).filter fun c =>
        a ^ 3 * c ^ 2 ≤ n + 1)).image (fun c => a ^ 3 * c ^ 2)).card : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 (n + 1), Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / ((a : ℝ) * Real.sqrt a)) :=
    Finset.sum_le_sum fun a ha =>
      le_trans (by exact_mod_cast Finset.card_image_le) (hper a ha)
  rw [← Finset.mul_sum] at h3
  have hB := sum_inv_pow32_le n
  have hpos : 0 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have hs : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (show ∑ a ∈ Finset.Icc 1 (n + 1), 1 / ((a : ℝ) * Real.sqrt a) ≤
      3
    by linarith) hs
  linarith

theorem sum_inv_sq_tail (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∑ c ∈ Finset.Icc M N, 1 / ((c : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rcases lt_or_ge N M with hN | hN
  · rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity
  · have key : ∀ N, M ≤ N →
        ∑ c ∈ Finset.Icc M N, 1 / ((c : ℝ) ^ 2) ≤ 2 / (M : ℝ) - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have h1 : 1 / (M : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
          apply one_div_le_one_div_of_le hMpos
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM
          nlinarith
        have e : 2 / (M : ℝ) - 1 / (M : ℝ) = 1 / (M : ℝ) := by ring
        linarith
      | succ N hN ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        push_cast
        have e : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          first | (field_simp; done) | (field_simp; ring)
        have h1 : 1 / (((N : ℝ) + 1) ^ 2) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (mul_pos hNpos (by linarith))
          nlinarith
        linarith
    have h2 := key N hN
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

open Classical in
/-- The term `1/(a³c²)` if `a³c² > K`, else `0`. -/
noncomputable def invTerm (K : ℕ) (p : ℕ × ℕ) : ℝ :=
  if K < p.1 ^ 3 * p.2 ^ 2 then 1 / (((p.1 ^ 3 * p.2 ^ 2 : ℕ)) : ℝ) else 0

theorem invTerm_nonneg (K : ℕ) (p : ℕ × ℕ) : 0 ≤ invTerm K p := by
  unfold invTerm
  split_ifs <;> positivity

/-- The inner tail sum for fixed `a`: `∑_{c, a³c² > K} 1/(a³c²) ≤ 2/(√K · a√a)`. -/
theorem inner_tail_le (K X a : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) :
    ∑ c ∈ Finset.Icc 1 X, invTerm K (a, c) ≤ 2 / (Real.sqrt K * ((a : ℝ) * Real.sqrt a)) := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 hapos
  have hq : 0 < (a : ℝ) * Real.sqrt a := mul_pos hapos hsa
  have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hKr
  have hq2 : ((a : ℝ) * Real.sqrt a) ^ 2 = (a : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hapos.le]; ring
  have hτpos : 0 < Real.sqrt (K : ℝ) / ((a : ℝ) * Real.sqrt a) := div_pos hsK hq
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt (K : ℝ) / ((a : ℝ) * Real.sqrt a) := ⟨_, rfl⟩
  rw [← hτ] at hτpos
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊τ⌋₊ + 1 := ⟨_, rfl⟩
  have hMτ : τ < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one τ
  have hM1 : 1 ≤ M := by omega
  have hterm : ∀ c, invTerm K (a, c) =
      if K < a ^ 3 * c ^ 2 then 1 / (((a ^ 3 * c ^ 2 : ℕ)) : ℝ) else 0 := fun c => rfl
  simp only [hterm]
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 X).filter (fun c => K < a ^ 3 * c ^ 2) ⊆ Finset.Icc M X := by
    intro c hc
    obtain ⟨hcI, hcK⟩ := Finset.mem_filter.1 hc
    obtain ⟨hc1, hcX⟩ := Finset.mem_Icc.1 hcI
    refine Finset.mem_Icc.2 ⟨?_, hcX⟩
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
    have hlt : (K : ℝ) < (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by exact_mod_cast hcK
    have hsq : ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 = (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by
      rw [mul_pow, hq2]; ring
    have h1 : Real.sqrt K < (c : ℝ) * ((a : ℝ) * Real.sqrt a) := by
      have := Real.sqrt_lt_sqrt hKr.le hlt
      rwa [← hsq, Real.sqrt_sq (by positivity)] at this
    have h2 : τ < c := by rw [hτ, div_lt_iff₀ hq]; exact h1
    have h3 : ⌊τ⌋₊ < c := (Nat.floor_lt hτpos.le).2 h2
    omega
  calc _ ≤ ∑ c ∈ Finset.Icc M X, 1 / (((a ^ 3 * c ^ 2 : ℕ)) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / (a : ℝ) ^ 3) * ∑ c ∈ Finset.Icc M X, 1 / ((c : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast; ring
    _ ≤ (1 / (a : ℝ) ^ 3) * (2 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail M hM1 X) (by positivity)
    _ ≤ (1 / (a : ℝ) ^ 3) * (2 / τ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hτpos hMτ.le)
          (by positivity)
    _ = 2 / (Real.sqrt K * ((a : ℝ) * Real.sqrt a)) := by
        rw [hτ, ← hq2]
        have h1 := hq.ne'
        have h2 := hsK.ne'
        first | (field_simp; done) | (field_simp; ring)

open Classical in
/-- `∑_{s > K powerful} 1/s ≤ 6 K^{-1/2}` (via `s = a³c²`, tail sums in `c`, and
`∑ a^{-3/2} ≤ 3`). -/
theorem powerful_inv_sum_le (K X : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ (Finset.Ioc K X).filter PowerfulNat, (1 / (s : ℝ)) ≤ 6 / Real.sqrt K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hKr
  suffices h : ∀ n : ℕ, ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, (1 / (s : ℝ)) ≤
      6 / Real.sqrt K by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (h X)
    intro s hs
    obtain ⟨hI, hp⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hI
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, by omega⟩, hp⟩
  intro n
  have hdec : ∀ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat,
      ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ s = a ^ 3 * c ^ 2 := by
    intro s hs
    obtain ⟨hI, hp⟩ := Finset.mem_filter.1 hs
    exact powerful_decomp (by have := (Finset.mem_Ioc.1 hI).1; omega) hp
  choose! a c ha hc hsac using hdec
  have hinj : Set.InjOn (fun s => (a s, c s))
      (((Finset.Ioc K (n + 1)).filter PowerfulNat : Finset ℕ) : Set ℕ) := by
    intro s hs s' hs' h
    simp only [Prod.mk.injEq] at h
    rw [hsac s hs, hsac s' hs', h.1, h.2]
  have hmap : ∀ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat,
      (a s, c s) ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1) := by
    intro s hs
    obtain ⟨hI, -⟩ := Finset.mem_filter.1 hs
    have hle := (Finset.mem_Ioc.1 hI).2
    have ha' := ha s hs
    have hc' := hc s hs
    have hA : a s ≤ a s ^ 3 * c s ^ 2 := by
      calc a s ≤ a s ^ 3 := Nat.le_self_pow (by norm_num) _
        _ = a s ^ 3 * 1 := (mul_one _).symm
        _ ≤ a s ^ 3 * c s ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hc')
    have hC : c s ≤ a s ^ 3 * c s ^ 2 := by
      calc c s ≤ c s ^ 2 := Nat.le_self_pow (by norm_num) _
        _ = 1 * c s ^ 2 := (one_mul _).symm
        _ ≤ a s ^ 3 * c s ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ ha')
    rw [← hsac s hs] at hA hC
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨ha', by omega⟩, Finset.mem_Icc.2 ⟨hc', by omega⟩⟩
  have e1 : ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, (1 / (s : ℝ)) =
      ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, invTerm K (a s, c s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hK' : K < s := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hs).1).1
    unfold invTerm
    dsimp only
    rw [ite_eq_left (by rw [← hsac s hs]; exact hK'), ← hsac s hs]
  rw [e1, ← Finset.sum_image hinj]
  have e2 : ∑ p ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1), invTerm K p =
      ∑ a' ∈ Finset.Icc 1 (n + 1), ∑ c' ∈ Finset.Icc 1 (n + 1), invTerm K (a', c') :=
    Finset.sum_product _ _ _
  have h3 : ∑ a' ∈ Finset.Icc 1 (n + 1), ∑ c' ∈ Finset.Icc 1 (n + 1), invTerm K (a', c') ≤
      ∑ a' ∈ Finset.Icc 1 (n + 1),
        2 / Real.sqrt K * (1 / ((a' : ℝ) * Real.sqrt a')) := by
    refine Finset.sum_le_sum fun a' ha' => ?_
    refine le_trans (inner_tail_le K (n + 1) a' hK (Finset.mem_Icc.1 ha').1) (le_of_eq ?_)
    have h1 : ((a' : ℝ) * Real.sqrt a') ≠ 0 := by
      have : (0 : ℝ) < a' := by exact_mod_cast (Finset.mem_Icc.1 ha').1
      positivity
    have h2 := hsK.ne'
    first | (field_simp; done) | (field_simp; ring)
  rw [← Finset.mul_sum] at h3
  have hB := sum_inv_pow32_le n
  have hpos : 0 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have h4 : ∑ a' ∈ Finset.Icc 1 (n + 1), 1 / ((a' : ℝ) * Real.sqrt a') ≤ 3 := by linarith
  calc _ ≤ ∑ p ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1), invTerm K p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
            exact hmap s hs) (fun p _ _ => invTerm_nonneg K p)
    _ ≤ _ := by rw [e2]; exact h3.trans (by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / Real.sqrt (K : ℝ) by positivity)
        have e : 2 / Real.sqrt (K : ℝ) * 3 = 6 / Real.sqrt K := by ring
        linarith)

/-- Choosing a prefix of a product: if `∏ w > K ≥ 1` and every `w i ≤ W`, some sub-product lies
in `(K, K W]`. -/
theorem exists_prefix_prod_gt {ι : Type*} [DecidableEq ι] (T : Finset ι) (w : ι → ℕ) (K W : ℕ)
    (hK : 1 ≤ K) (hw : ∀ i ∈ T, w i ≤ W) (h : K < ∏ i ∈ T, w i) :
    ∃ U ⊆ T, K < ∏ i ∈ U, w i ∧ ∏ i ∈ U, w i ≤ K * W := by
  induction T using Finset.induction_on with
  | empty => simp at h; omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    by_cases hs : K < ∏ i ∈ s, w i
    · obtain ⟨U, hU, h1, h2⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)) hs
      exact ⟨U, hU.trans (Finset.subset_insert _ _), h1, h2⟩
    · push Not at hs
      refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.prod_insert ha]; exact h
      · rw [Finset.prod_insert ha]
        calc w a * ∏ i ∈ s, w i ≤ W * K :=
              Nat.mul_le_mul (hw a (Finset.mem_insert_self _ _)) hs
          _ = K * W := mul_comm _ _

theorem Params.L2h_sq_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (999 / 1000) * log (log (P.N : ℝ)) ^ 2 ≤ (P.L2h : ℝ) ^ 2 ∧
      (P.L2h : ℝ) ^ 2 ≤ (1001 / 1000) * log (log (P.N : ℝ)) ^ 2 := by
  have hx := hL.loglog
  have herr := abs_le.1 hP.L2h_err
  have hε : (2 : ℝ)⁻¹ ^ 25 ≤ 1 / 10 ^ 7 := by norm_num
  have hy1 : log (log (P.N : ℝ)) - 1 / 10 ^ 7 ≤ (P.L2h : ℝ) := by linarith [herr.1]
  have hy2 : (P.L2h : ℝ) ≤ log (log (P.N : ℝ)) + 1 / 10 ^ 7 := by linarith [herr.2]
  have h0 : 0 ≤ log (log (P.N : ℝ)) - 1 / 10 ^ 7 := by linarith
  have h0' : 0 ≤ (P.L2h : ℝ) := by linarith
  constructor
  · have := pow_le_pow_left₀ h0 hy1 2
    nlinarith
  · have := pow_le_pow_left₀ h0' hy2 2
    nlinarith

theorem Params.K0_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp (159 * log (log (P.N : ℝ)) ^ 2) / 4 ≤ P.K0 ∧
      (P.K0 : ℝ) ≤ exp (161 * log (log (P.N : ℝ)) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := Params.expWin_bounds hP.K0_win
  obtain ⟨hs1, hs2⟩ := Params.L2h_sq_bounds hP hL
  have hx := hL.loglog
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  set x2 := log (log (P.N : ℝ)) ^ 2 with hx2def
  have hb : 4 ≤ exp ((84 / 100) * x2) := by
    nlinarith [add_one_le_exp ((84 / 100) * x2)]
  have e1 : exp (159 * x2) * exp ((84 / 100) * x2) = exp ((15984 / 100) * x2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp ((16016 / 100) * x2) * exp ((84 / 100) * x2) = exp (161 * x2) := by
    rw [← exp_add]; congr 1; ring
  have m1 : exp ((15984 / 100) * x2) ≤ exp (160 * (P.L2h : ℝ) ^ 2) :=
    exp_le_exp.2 (by linarith)
  have m2 : exp (160 * (P.L2h : ℝ) ^ 2) ≤ exp ((16016 / 100) * x2) :=
    exp_le_exp.2 (by linarith)
  have p1 : 1 ≤ exp (159 * x2) := one_le_exp (by linarith)
  have p2 : 1 ≤ exp ((16016 / 100) * x2) := one_le_exp (by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos (159 * x2)).le]
  · nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos ((16016 / 100) * x2)).le]

theorem Params.H0_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.H0 : ℝ) ≤ 625 * L13 P.N 2.1 ^ 2 := by
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hΛh := abs_le.1 hP.Λ13h_near
  have hsq : L13 P.N 2.1 ^ 2 = exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    unfold L13; rw [← exp_nat_mul]; congr 1; push_cast; linarith
  have he5 : exp (21 / 5 : ℝ) ≤ 150 := by
    have h5 : exp (21 / 5 : ℝ) ≤ exp 5 := exp_le_exp.2 (by norm_num)
    have h6 : exp (5 : ℝ) = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    have h7 : exp (1 : ℝ) ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5
    have h8 : (2.7182818286 : ℝ) ^ 5 ≤ 150 := by norm_num
    linarith
  have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) ≤
      exp (21 / 5 : ℝ) * exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 : 1 ≤ exp (21 / 5 * Lambda13 (P.N : ℝ)) := one_le_exp (by linarith [hL.lam])
  have h3 := mul_le_mul_of_nonneg_right he5 (exp_pos (21 / 5 * Lambda13 (P.N : ℝ))).le
  rw [hsq]; nlinarith

/-- Pure real core of step (iii′). -/
theorem stepIII_real {r u A Q K H S T : ℝ} (hu : 0 < u) (hr : 0 ≤ r) (_hA : 0 ≤ A) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 110 * A) (hS : 275 * r * u ≤ S) (hSK : S ≤ Real.sqrt K) (hs : 0 < Real.sqrt K)
    (hT : Real.sqrt (K * H) ≤ T) (hAT : 6 * r * u * T ≤ A) :
    r * (3 * Real.sqrt (K * H) + 5 / 4 * Q / Real.sqrt K) ≤ u⁻¹ * A := by
  rw [← div_eq_inv_mul, le_div_iff₀ hu]
  have hru : 0 ≤ r * u := mul_nonneg hr hu.le
  have h1 : 3 * (r * u) * Real.sqrt (K * H) ≤ 3 * (r * u) * T :=
    mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hru)
  have hρ : r * u / Real.sqrt K ≤ 1 / 275 := by
    rw [div_le_iff₀ hs]; linarith
  have hρ0 : 0 ≤ r * u / Real.sqrt K := div_nonneg hru hs.le
  have h2 : r * u * (5 / 4 * Q / Real.sqrt K) = 5 / 4 * (r * u / Real.sqrt K) * Q := by ring
  have h3 : 5 / 4 * (r * u / Real.sqrt K) * Q ≤ 5 / 4 * (1 / 275) * (110 * A) := by
    have := mul_le_mul hρ hQ hQ0 (by norm_num : (0 : ℝ) ≤ 1 / 275)
    nlinarith
  nlinarith

/-- Numerics of step (iii′): `r (3 √(K₀H₀) + (5/4) Q/√K₀) ≤ e^{−78(ln ln N)²}|A₀|` when
`0 ≤ Q ≤ 110|A₀|` and `|A₀| ≥ L_N(1/3,3.99)`. -/
theorem Params.stepIII_numeric : EvParams fun P => ∀ r : ℕ, r ≤ (P.J + 1) / 2 →
    ∀ A Q : ℝ, L13 P.N 3.99 ≤ A → 0 ≤ Q → Q ≤ 110 * A →
      (r : ℝ) * (3 * Real.sqrt ((P.K0 : ℝ) * P.H0) + 5 / 4 * Q / Real.sqrt P.K0) ≤
        exp (-78 * P.llN ^ 2) * A := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_exp_loglog_sq_le_L13 159 (δ := 1.8) (by norm_num),
    eventually_L13_mono (show (1.8 + 2.1 : ℝ) ≤ 3.99 by norm_num)]
    with N hL h159 hmono P hPN hP
  subst hPN
  intro r hr A Q hA hQ0 hQ
  have hx := hL.loglog
  have hJ := Params.J_le hP hL
  have hrx : (r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * r ≤ P.J + 1 := by omega
    have h1' : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  obtain ⟨hK0lo, hK0hi⟩ := Params.K0_bounds hP hL
  have hH0 := Params.H0_le hP hL
  have h8 := eight_thousand_le_exp hx
  have hL15 : 0 < L13 P.N 3.99 := exp_pos _
  have hA0 : 0 ≤ A := by linarith
  unfold Params.llN
  set x := log (log (P.N : ℝ)) with hxdef
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hu : 0 < exp (78 * x ^ 2) := exp_pos _
  -- `275 r u ≤ S`
  have hexp15 : 550 * (r : ℝ) ≤ exp ((3 / 2) * x ^ 2) := by
    have h1 : exp ((1 / 2) * x ^ 2) ≤ exp ((3 / 2) * x ^ 2) := exp_le_exp.2 (by linarith)
    linarith
  have hS : 275 * (r : ℝ) * exp (78 * x ^ 2) ≤ exp ((159 / 2) * x ^ 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hexp15 hu.le
    have e : exp ((3 / 2) * x ^ 2) * exp (78 * x ^ 2) = exp ((159 / 2) * x ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e] at h1
    linarith
  -- `S ≤ √K₀`
  have hSpos : 0 < exp ((159 / 2) * x ^ 2) / 2 := by positivity
  have hS2 : (exp ((159 / 2) * x ^ 2) / 2) ^ 2 = exp (159 * x ^ 2) / 4 := by
    have e : exp ((159 / 2) * x ^ 2) ^ 2 = exp (159 * x ^ 2) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [div_pow, e]; norm_num
  have hSK : exp ((159 / 2) * x ^ 2) / 2 ≤ Real.sqrt (P.K0 : ℝ) := by
    have := Real.sqrt_le_sqrt (show (exp ((159 / 2) * x ^ 2) / 2) ^ 2 ≤ (P.K0 : ℝ) by
      rw [hS2]; exact hK0lo)
    rwa [Real.sqrt_sq hSpos.le] at this
  have hs : 0 < Real.sqrt (P.K0 : ℝ) := lt_of_lt_of_le hSpos hSK
  -- `√(K₀H₀) ≤ T`
  have hLpos : 0 < L13 P.N 2.1 := exp_pos _
  have hT : Real.sqrt ((P.K0 : ℝ) * P.H0) ≤ exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) hLpos.le), ?_⟩
    have e : exp ((161 / 2) * x ^ 2) ^ 2 = exp (161 * x ^ 2) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hK : (P.K0 : ℝ) ≤ exp ((161 / 2) * x ^ 2) ^ 2 := by rw [e]; exact hK0hi
    have hH : (P.H0 : ℝ) ≤ (25 * L13 P.N 2.1) ^ 2 := by
      calc (P.H0 : ℝ) ≤ 625 * L13 P.N 2.1 ^ 2 := hH0
        _ = (25 * L13 P.N 2.1) ^ 2 := by ring
    calc (P.K0 : ℝ) * P.H0 ≤ exp ((161 / 2) * x ^ 2) ^ 2 * (25 * L13 P.N 2.1) ^ 2 :=
          mul_le_mul hK hH (Nat.cast_nonneg _) (sq_nonneg _)
      _ = (exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1)) ^ 2 := by ring
  -- `6 r u T ≤ A`
  have hexp1 : 150 * (r : ℝ) ≤ exp ((1 / 2) * x ^ 2) := by linarith
  have hAT : 6 * (r : ℝ) * exp (78 * x ^ 2) * (exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1)) ≤
      A := by
    have hE : 0 ≤ exp (78 * x ^ 2) * exp ((161 / 2) * x ^ 2) := by positivity
    have e : exp ((1 / 2) * x ^ 2) * (exp (78 * x ^ 2) * exp ((161 / 2) * x ^ 2)) =
        exp (159 * x ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp1 hE) hLpos.le
    have h2 : exp (159 * x ^ 2) * L13 P.N 2.1 ≤ L13 P.N 1.8 * L13 P.N 2.1 :=
      mul_le_mul_of_nonneg_right h159 hLpos.le
    have h3 : L13 P.N 1.8 * L13 P.N 2.1 = L13 P.N (1.8 + 2.1) := L13_mul _ _ _
    rw [e] at h1
    linarith only [h1, h2, h3, hmono, hA]
  have hexpn : exp (-78 * x ^ 2) = (exp (78 * x ^ 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [hexpn]
  exact stepIII_real hu hr0 hA0 hQ0 hQ hS hSK hs hT hAT

theorem Params.H0_lt_B {P : Params} (hP : P.Spec) (hL : LargeN P.N) : P.H0 < P.B := by
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hB := (Params.expWin_bounds hP.B_win).1
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have e : exp (18 * (P.Λ13h : ℝ)) =
      exp (21 / 5 * (P.Λ13h : ℝ)) * exp (69 / 5 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; congr 1; ring
  have h1 : 1 ≤ exp (21 / 5 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
  have h2 : 100 ≤ exp (69 / 5 * (P.Λ13h : ℝ)) := by
    nlinarith [add_one_le_exp (69 / 5 * (P.Λ13h : ℝ))]
  have : (P.H0 : ℝ) < P.B := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one h1)]
  exact_mod_cast this

theorem prod_primePow_dvd (n : ℕ) (e : ℕ → ℕ) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime)
    (h : ∀ p ∈ U, p ^ e p ∣ n) : ∏ p ∈ U, p ^ e p ∣ n := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hU a (Finset.mem_insert_self _ _))
        (hU p (Finset.mem_insert_of_mem hp))).2 (fun h' => ha (by rw [h']; exact hp)))
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun p hp => hU p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp))

open Classical in
/-- **L3.6(4) step (iii′), extraction** (PDF p. 27): if the product for `t` exceeds
`K₀`, its shortest prime-power prefix (`exists_prefix_prod_gt`, ordered by primes) is a powerful
`s ∈ (K₀, K₀H₀]` dividing `Δ'_t(a)` (the exponents are `min(v_p, e_{H₀}(p)) ≥ 2` and each
`p^{e_{H₀}(p)} ≤ H₀`), all of whose prime factors are `≤ H₀ < B < q`. -/
theorem condIII_prefix : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r, ∀ w : ℤ × ℤ, ¬ P.CondIII D t w →
      ∃ s : ℕ, P.K0 < s ∧ s ≤ P.K0 * P.H0 ∧ PowerfulNat s ∧ Nat.Coprime s D.q ∧
        s ∣ D.Δ' t w := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro g₀ g₁ D hD t w hnot
  obtain ⟨hbase, hqp, hBq, -⟩ := hD
  have hHB := Params.H0_lt_B hP hL
  have hK1 : 1 ≤ P.K0 := by
    obtain ⟨hlo, -⟩ := Params.K0_bounds hP hL
    have hx := hL.loglog
    have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h1 := add_one_le_exp (159 * log (log (P.N : ℝ)) ^ 2)
    have : (1 : ℝ) ≤ P.K0 := by nlinarith
    exact_mod_cast this
  unfold Params.CondIII at hnot
  push Not at hnot
  have hTmem : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
      p.Prime ∧ p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    exact ⟨Nat.prime_of_mem_primeFactors h1, h2, h3⟩
  have he2 : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p), 2 ≤ P.eH0 p := by
    intro p hp
    obtain ⟨hpp, h2, h3⟩ := hTmem p hp
    have hH2 : 2 ≤ P.H0 := le_trans (by have := hpp.two_le; nlinarith) h2
    unfold Params.eH0
    exact Nat.le_findGreatest hH2 h2
  have hw : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
      p ^ min ((D.Δ' t w).factorization p) (P.eH0 p) ≤ P.H0 := by
    intro p hp
    obtain ⟨hpp, h2, h3⟩ := hTmem p hp
    have hH2 : 2 ≤ P.H0 := le_trans (by have := hpp.two_le; nlinarith) h2
    have hspec : (fun e => p ^ e ≤ P.H0) (Nat.findGreatest (fun e => p ^ e ≤ P.H0) P.H0) :=
      Nat.findGreatest_spec (P := fun e => p ^ e ≤ P.H0) hH2 h2
    have h4 : p ^ P.eH0 p ≤ P.H0 := by unfold Params.eH0; exact hspec
    exact le_trans (Nat.pow_le_pow_right hpp.pos (min_le_right _ _)) h4
  obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt _
    (fun p => p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) P.K0 P.H0 hK1 hw hnot
  refine ⟨∏ p ∈ U, p ^ min ((D.Δ' t w).factorization p) (P.eH0 p), hU1, hU2, ?_, ?_, ?_⟩
  · intro l hl hdvd
    obtain ⟨p, hpU, hlp⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 hdvd
    obtain ⟨hpp, h2, h3⟩ := hTmem p (hUT hpU)
    have hlp' : l ∣ p := hl.dvd_of_dvd_pow hlp
    have hl_eq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).1 hlp'
    subst hl_eq
    have hm : 2 ≤ min ((D.Δ' t w).factorization l) (P.eH0 l) := le_min h3 (he2 l (hUT hpU))
    exact (pow_dvd_pow l hm).trans
      (Finset.dvd_prod_of_mem (fun p => p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) hpU)
  · apply Nat.Coprime.prod_left
    intro p hpU
    obtain ⟨hpp, h2, h3⟩ := hTmem p (hUT hpU)
    have hle : p ≤ P.H0 := le_trans (Nat.le_self_pow two_ne_zero p) h2
    have hne : p ≠ D.q := by omega
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hpp hqp).2 hne)
  · apply prod_primePow_dvd
    · intro p hp; exact (hTmem p (hUT hp)).1
    · intro p hp
      exact (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd _ _)

open Classical in
/-- **L3.6(4) step (iii′), one index `t`** (PDF p. 27): by `condIII_prefix` a failing
point has a powerful `s ∈ (K₀, K₀H₀]` with `s ∣ Δ'_t(a)`, `gcd(s, q) = 1`; (3.2)
(`box_count_dvd` with `D = q s`) bounds the points per `s` by `1 + 5E_q²/(24 q s)`, and
`powerful_card_le`, `powerful_inv_sum_le` sum over `s`. -/
theorem condIII_fail_card_le : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r,
      (((P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondIII D t w).card : ℝ) ≤
        3 * Real.sqrt ((P.K0 : ℝ) * P.H0) +
          5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by
  have H := condIII_prefix.and Params.evLargeN
  refine H.mono fun P hP ⟨hpre, hL⟩ => ?_
  intro g₀ g₁ D hD t
  have hpre' := hpre g₀ g₁ D hD t
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hK1 : 1 ≤ P.K0 := by
    obtain ⟨hlo, -⟩ := Params.K0_bounds hP hL
    have hx := hL.loglog
    have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h1 := add_one_le_exp (159 * log (log (P.N : ℝ)) ^ 2)
    have : (1 : ℝ) ≤ P.K0 := by nlinarith
    exact_mod_cast this
  set A0 := P.latBoxPrim D.q D.rq with hA0
  set S : Finset ℕ := (Finset.Ioc P.K0 (P.K0 * P.H0)).filter
    (fun s => PowerfulNat s ∧ Nat.Coprime s D.q) with hS
  have hsub : A0.filter (fun w => ¬ P.CondIII D t w) ⊆
      S.biUnion (fun s => A0.filter fun w => s ∣ D.Δ' t w) := by
    intro w hw
    obtain ⟨hwA, hnot⟩ := Finset.mem_filter.1 hw
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hpre' w hnot
    refine Finset.mem_biUnion.2 ⟨s, ?_, Finset.mem_filter.2 ⟨hwA, h5⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, h3, h4⟩
  have hG : ∀ s ∈ S, (((A0.filter fun w => s ∣ D.Δ' t w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ) := by
    intro s hs
    obtain ⟨hsI, hspow, hscop⟩ := Finset.mem_filter.1 hs
    have hs0 : 0 < s := by have := (Finset.mem_Ioc.1 hsI).1; omega
    refine Params.box_count_dvd _ (Finset.filter_subset _ _) (D.q * s) (Nat.mul_pos hq hs0) ?_
    intro w hw w' hw'
    obtain ⟨hwA, hsw⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', hsw'⟩ := Finset.mem_filter.1 hw'
    have hqd := Params.q_dvd_cross hwA hwA'
    have hdv : ∀ v : ℤ × ℤ, s ∣ D.Δ' t v →
        (s : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
      intro v hv
      apply Int.natCast_dvd.2
      exact hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))
    have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
      (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
    have h1 := hdv w hsw
    have h2 := hdv w' hsw'
    have hsδ : (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
      have hu : (s : ℤ) ∣ (D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1) := by
        have : (D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1) =
            w'.2 * ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) -
              w.2 * ((D.astar t).2 * w'.1 - (D.astar t).1 * w'.2) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hv : (s : ℤ) ∣ (D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1) := by
        have : (D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1) =
            w'.1 * ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) -
              w.1 * ((D.astar t).2 * w'.1 - (D.astar t).1 * w'.2) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      obtain ⟨x, y, hxy⟩ := huv
      have : w'.2 * w.1 - w.2 * w'.1 =
          x * ((D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1)) +
            y * ((D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1)) := by
        calc w'.2 * w.1 - w.2 * w'.1
            = (x * (D.astar t).2 + y * (D.astar t).1) * (w'.2 * w.1 - w.2 * w'.1) := by
              rw [hxy, one_mul]
          _ = _ := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
    have hcop : IsCoprime (D.q : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hscop.symm
    have := hcop.mul_dvd hqd hsδ
    push_cast
    exact this
  have hF : (((A0.filter fun w => ¬ P.CondIII D t w).card : ℕ) : ℝ) ≤
      ∑ s ∈ S, (1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ)) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1' : (((A0.filter fun w => ¬ P.CondIII D t w).card : ℕ) : ℝ) ≤
        ∑ s ∈ S, (((A0.filter fun w => s ∣ D.Δ' t w).card : ℕ) : ℝ) := by exact_mod_cast h1
    exact h1'.trans (Finset.sum_le_sum hG)
  have hSc : (S.card : ℝ) ≤ 3 * Real.sqrt ((P.K0 : ℝ) * P.H0) := by
    have := powerful_card_le (P.K0 * P.H0)
    push_cast at this
    refine le_trans ?_ this
    have hSsub : S ⊆ (Finset.Icc 1 (P.K0 * P.H0)).filter PowerfulNat := by
      intro s hs
      obtain ⟨hsI, hspow, -⟩ := Finset.mem_filter.1 hs
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hsI
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, hspow⟩
    exact_mod_cast Finset.card_le_card hSsub
  have hSum : ∑ s ∈ S, (1 / (s : ℝ)) ≤ 6 / Real.sqrt P.K0 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun s _ _ => by positivity)) (powerful_inv_sum_le P.K0 (P.K0 * P.H0) hK1)
    intro s hs
    obtain ⟨hsI, hspow, -⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hsI, hspow⟩
  have hE : ∑ s ∈ S, (1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ)) =
      S.card + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * ∑ s ∈ S, (1 / (s : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    push_cast; ring
  have hfinal : 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * ∑ s ∈ S, (1 / (s : ℝ)) ≤
      5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by
    have h0 : 0 ≤ (P.Efun D.q : ℝ) ^ 2 / D.q := by positivity
    calc _ ≤ 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * (6 / Real.sqrt P.K0) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = 5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by ring
  rw [hE] at hF
  linarith

open Classical in
/-- **L3.6(4) step (condition (iii′))** (PDF p. 27): a failing product has a
powerful prefix `s ∈ (K₀, K₀H₀]` dividing `Δ'_t(a)`; counting powerful integers and (3.2) give
at most `r(120E_q²/(qK₀^{1/2}) + 3(K₀H₀)^{1/2}) ≤ e^{−78(ln ln N)²}|A₀|` points. -/
theorem card_not_CondIII_le : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondIII D t w).card : ℝ) ≤
      exp (-78 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := condIII_fail_card_le.and (Params.stepIII_numeric.and
    (Params.latBoxPrim_card_ge_E.and L13_le_card_latBoxPrim))
  refine H.mono fun P hP ⟨hc, hnum, hE, hA0⟩ => ?_
  intro g₀ g₁ D hD
  have hA0' := hA0 g₀ g₁ D hD
  have hc' := hc g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
  have hQ := Eq_div_q_le hq' hAE
  have hcnt := card_filter_exists_le (P.latBoxPrim D.q D.rq) D.r (fun t w =>
      ¬ P.CondIII D t w) _ hc'
  exact hcnt.trans (hnum D.r hrJ _ _ hA0' (by positivity) hQ)

namespace Params

variable {P : Params}

open Classical

theorem mem_Aalg {g₀ g₁ : ℕ} {D : AncestorData} {w : ℤ × ℤ} :
    w ∈ P.Aalg g₀ g₁ D ↔ w ∈ P.latBoxPrim D.q D.rq ∧ P.CondN g₀ g₁ w ∧
      ∀ t, P.CondI D t w ∧ P.CondII D t w ∧ P.CondIII D t w := by
  unfold Aalg CondN CondI CondII CondIII
  simp only [Finset.mem_filter, and_assoc]

theorem Aalg_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.Aalg g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq := Finset.filter_subset _ _

theorem A0clean_subset_Aalg (g₀ g₁ : ℕ) (D : AncestorData) :
    P.A0clean g₀ g₁ D ⊆ P.Aalg g₀ g₁ D := Finset.filter_subset _ _

theorem A0clean_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.A0clean g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq :=
  (A0clean_subset_Aalg g₀ g₁ D).trans (Aalg_subset g₀ g₁ D)

theorem AcleanSet_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.AcleanSet g₀ g₁ D ⊆ P.A0clean g₀ g₁ D := Finset.filter_subset _ _

theorem natAbs_wedge_comm (w₁ w₂ : ℤ × ℤ) :
    (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = (w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs := by
  rw [← Int.natAbs_neg]; ring_nf

end Params

/-- Two points of `Λ_{q,r_q} ∩ B_q` on the same line mod `m`, for a primitive direction,
have `m ∣ b'a − ba'`. -/
theorem cross_dvd_of_line {m : ℕ} {u v : ℤ} {w w' : ℤ × ℤ} (huv : IsCoprime u v)
    (hd : (m : ℤ) ∣ u * w.1 - v * w.2) (hd' : (m : ℤ) ∣ u * w'.1 - v * w'.2) :
    (m : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
  have hu : (m : ℤ) ∣ u * (w'.2 * w.1 - w.2 * w'.1) := by
    have : u * (w'.2 * w.1 - w.2 * w'.1) =
        w'.2 * (u * w.1 - v * w.2) - w.2 * (u * w'.1 - v * w'.2) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
  have hv : (m : ℤ) ∣ v * (w'.2 * w.1 - w.2 * w'.1) := by
    have : v * (w'.2 * w.1 - w.2 * w'.1) =
        w'.1 * (u * w.1 - v * w.2) - w.1 * (u * w'.1 - v * w'.2) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
  obtain ⟨x, y, hxy⟩ := huv
  have : w'.2 * w.1 - w.2 * w'.1 =
      x * (u * (w'.2 * w.1 - w.2 * w'.1)) + y * (v * (w'.2 * w.1 - w.2 * w'.1)) := by
    calc w'.2 * w.1 - w.2 * w'.1 = (x * u + y * v) * (w'.2 * w.1 - w.2 * w'.1) := by
          rw [hxy, one_mul]
      _ = _ := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)


end IntegerFactorization
