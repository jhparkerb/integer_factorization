module

public import IntegerFactorization.Sec3.Lemma354a.TupleSums

@[expose] public section

/-!
# Lemma 3.5(4)(a), part 4: L2 count, Mellin helpers, assembly.
-/

namespace IntegerFactorization

open Real
open APAsymp

/-! ### Proof of the `L²` count (`sum_norm_Qpoly_pow_le`) -/

namespace APAsymp

/-- Ordered `k`-tuples of primes with product `n`: at most `k!`. -/
theorem card_tuple_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k n : ℕ) :
    (((Fintype.piFinset fun _ : Fin k => S).filter fun f => ∏ i, f i = n).card) ≤
      k.factorial := by
  classical
  rcases Finset.eq_empty_or_nonempty
      ((Fintype.piFinset fun _ : Fin k => S).filter fun f => ∏ i, f i = n) with h | ⟨f0, hf0⟩
  · rw [h]; simp
  · have hprime : ∀ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
        ∀ p ∈ List.ofFn f, p.Prime := by
      intro f hf p hp
      rw [List.mem_ofFn'] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hS _ (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf).1 i)
    have hperm : ∀ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = n),
        (List.ofFn f).Perm n.primeFactorsList := fun f hf =>
      Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact (Finset.mem_filter.1 hf).2)
        (hprime f hf)
    have hlen : n.primeFactorsList.length = k := by
      have := (hperm f0 hf0).length_eq
      simpa using this.symm
    calc _ ≤ (n.primeFactorsList.permutations.toFinset).card :=
          Finset.card_le_card_of_injOn (fun f => List.ofFn f)
            (fun f hf => by
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations] at hf ⊢
              exact hperm f hf)
            (fun f _ g _ h => List.ofFn_injective h)
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]

/-- Integers in `[1, X]` in a residue class mod `m`: at most `X/m + 1`. -/
theorem card_residue_Icc_le (m X a : ℕ) (_hm : 0 < m) :
    (((Finset.Icc 1 X).filter fun n => n ≡ a [MOD m]).card) ≤ X / m + 1 := by
  classical
  calc _ ≤ (Finset.range (X / m + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / m) (fun n hn => ?_)
          (fun n hn n' hn' h => ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn hn'
          have h' : n / m = n' / m := h
          have e1 : n % m = a % m := hn.2
          have e2 : n' % m = a % m := hn'.2
          calc n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
            _ = m * (n' / m) + n' % m := by rw [h', e1, e2]
            _ = n' := Nat.div_add_mod n' m
    _ = X / m + 1 := Finset.card_range _

/-- The number of pairs of `k`-tuples from `S` with congruent products. -/
theorem card_pairs_le (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (Y : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Y) (k : ℕ) :
    ((((Fintype.piFinset fun _ : Fin k => S) ×ˢ (Fintype.piFinset fun _ : Fin k => S)).filter
        fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card) ≤
      S.card ^ k * (k.factorial * (Y ^ k / m + 1)) := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  have hsplit : ((T ×ˢ T).filter fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card =
      ∑ f ∈ T, (T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m]).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun f _ => (Finset.card_filter _ _).symm
  have hper : ∀ f ∈ T, (T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m]).card ≤
      k.factorial * (Y ^ k / m + 1) := by
    intro f _
    set s := T.filter fun g => (∏ i, f i) ≡ (∏ i, g i) [MOD m] with hs
    set C := (Finset.Icc 1 (Y ^ k)).filter fun n => n ≡ (∏ i, f i) [MOD m] with hC
    have hmaps : ∀ g ∈ s, (∏ i, g i) ∈ C := by
      intro g hg
      rw [hs, Finset.mem_filter] at hg
      rw [hC, Finset.mem_filter, Finset.mem_Icc]
      have hgi : ∀ i, g i ∈ S := Fintype.mem_piFinset.1 hg.1
      refine ⟨⟨Finset.prod_pos fun i _ => (hS _ (hgi i)).1.pos, ?_⟩, hg.2.symm⟩
      calc ∏ i, g i ≤ ∏ _i : Fin k, Y :=
            Finset.prod_le_prod fun i _ => (hS _ (hgi i)).2
        _ = Y ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfib : ∀ b ∈ C, (s.filter fun g => ∏ i, g i = b).card ≤ k.factorial := by
      intro b _
      refine le_trans (Finset.card_le_card ?_) (card_tuple_prod_le S (fun p hp => (hS p hp).1) k b)
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      rw [hs, Finset.mem_filter] at hg
      exact ⟨hg.1.1, hg.2⟩
    calc s.card ≤ k.factorial * C.card :=
          Finset.card_le_mul_card_image_of_maps_to hmaps k.factorial hfib
      _ ≤ k.factorial * (Y ^ k / m + 1) :=
          Nat.mul_le_mul_left _ (card_residue_Icc_le m (Y ^ k) _ hm)
  rw [hsplit]
  calc _ ≤ ∑ _f ∈ T, k.factorial * (Y ^ k / m + 1) := Finset.sum_le_sum hper
    _ = S.card ^ k * (k.factorial * (Y ^ k / m + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, hT, Fintype.card_piFinset_const]

theorem conj_chi {m : ℕ} (χ : DirichletCharacter ℂ m) {B : ZMod m} (hB : IsUnit B) :
    (starRingEnd ℂ) (χ B) = χ B⁻¹ := by
  have h1 : ‖χ B‖ = 1 := by
    have := χ.unit_norm_eq_one hB.unit
    rwa [IsUnit.unit_spec] at this
  have h2 : χ B⁻¹ * χ B = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit B hB, map_one]
  have h3 : χ B ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h5 : χ B * (starRingEnd ℂ) (χ B) = 1 := by
    rw [Complex.mul_conj', h1]; simp
  have h6 : χ B * χ B⁻¹ = 1 := by rw [mul_comm]; exact h2
  exact mul_left_cancel₀ h3 (h5.trans h6.symm)

theorem orth_conj (m : ℕ) [NeZero m] {A B : ZMod m} (hB : IsUnit B) :
    ∑ χ : DirichletCharacter ℂ m, χ A * (starRingEnd ℂ) (χ B) =
      if B = A then (m.totient : ℂ) else 0 := by
  have h : ∀ χ : DirichletCharacter ℂ m, χ A * (starRingEnd ℂ) (χ B) = χ B⁻¹ * χ A :=
    fun χ => by rw [conj_chi χ hB, mul_comm]
  rw [Finset.sum_congr rfl fun χ _ => h χ]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hB A

/-- Mean square of `Q^k` over characters (orthogonality): `∑_χ |Q(χ,it)|^{2k} ≤ φ(m) ·` the number
of pairs of `k`-tuples with congruent products. -/
theorem sum_norm_pow_le (m : ℕ) [NeZero m] (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p ∧ Nat.Coprime p m)
    (k : ℕ) (t : ℝ) (X : Finset (DirichletCharacter ℂ m)) :
    ∑ χ ∈ X, ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) ≤
      (Nat.totient m : ℝ) *
        ((((Fintype.piFinset fun _ : Fin k => S) ×ˢ (Fintype.piFinset fun _ : Fin k => S)).filter
          fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m]).card : ℝ) := by
  classical
  set T := Fintype.piFinset fun _ : Fin k => S with hT
  obtain ⟨w, hw⟩ : ∃ w : (Fin k → ℕ) → ℂ,
      ∀ f, w f = ∏ i, ((f i : ℕ) : ℂ) ^ (-(Complex.I * t)) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ f ∈ T, ‖w f‖ = 1 := by
    intro f hf
    rw [hw, norm_prod]
    exact Finset.prod_eq_one fun i _ =>
      norm_natCast_cpow_imag (f i) (hS _ (Fintype.mem_piFinset.1 hf i)).1 t
  have hQ : ∀ χ : DirichletCharacter ℂ m,
      (∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))) ^ k =
        ∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m) := by
    intro χ
    calc (∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))) ^ k
        = ∏ _i : Fin k, ∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ f ∈ T, ∏ i, χ ((f i : ℕ) : ZMod m) * ((f i : ℕ) : ℂ) ^ (-(Complex.I * t)) :=
          Finset.prod_univ_sum (fun _ => S)
            (fun _ p => χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t)))
      _ = _ := Finset.sum_congr rfl fun f _ => by
          rw [Finset.prod_mul_distrib, hw, Nat.cast_prod, map_prod]
          ring
  have hnorm : ∀ χ : DirichletCharacter ℂ m,
      ((‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) : ℝ) : ℂ) =
        (∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m)) *
          (starRingEnd ℂ) (∑ g ∈ T, w g * χ ((∏ i, g i : ℕ) : ZMod m)) := by
    intro χ
    rw [← hQ χ, Complex.mul_conj', norm_pow]
    push_cast
    ring
  have hunit : ∀ g ∈ T, IsUnit (((∏ i, g i : ℕ) : ℕ) : ZMod m) := by
    intro g hg
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.prod_left fun i _ => (hS _ (Fintype.mem_piFinset.1 hg i)).2
  have hnn : ∀ χ : DirichletCharacter ℂ m,
      0 ≤ ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) :=
    fun χ => by positivity
  set Z : ℂ := ∑ χ : DirichletCharacter ℂ m, (∑ f ∈ T, w f * χ ((∏ i, f i : ℕ) : ZMod m)) *
    (starRingEnd ℂ) (∑ g ∈ T, w g * χ ((∏ i, g i : ℕ) : ZMod m)) with hZdef
  have hZ1 : ∑ χ : DirichletCharacter ℂ m,
      ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) = ‖Z‖ := by
    have : ((∑ χ : DirichletCharacter ℂ m,
        ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) : ℝ) : ℂ) = Z := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun χ _ => hnorm χ
    rw [← this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun χ _ => hnn χ)]
  have hZ2 : Z = ∑ f ∈ T, ∑ g ∈ T, (w f * (starRingEnd ℂ) (w g)) *
      (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0) := by
    calc Z = ∑ χ : DirichletCharacter ℂ m, ∑ f ∈ T, ∑ g ∈ T,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul]
          ring
      _ = ∑ f ∈ T, ∑ χ : DirichletCharacter ℂ m, ∑ g ∈ T,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) :=
          Finset.sum_comm
      _ = ∑ f ∈ T, ∑ g ∈ T, ∑ χ : DirichletCharacter ℂ m,
          (w f * (starRingEnd ℂ) (w g)) *
            (χ ((∏ i, f i : ℕ) : ZMod m) * (starRingEnd ℂ) (χ ((∏ i, g i : ℕ) : ZMod m))) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g hg => ?_
          rw [← Finset.mul_sum, orth_conj m (hunit g hg)]
  have hterm : ∀ f ∈ T, ∀ g ∈ T, ‖(w f * (starRingEnd ℂ) (w g)) *
      (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ =
      if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℝ) else 0 := by
    intro f hf g hg
    split_ifs with hc
    · rw [norm_mul, norm_mul, RCLike.norm_conj, hw1 f hf, hw1 g hg]
      simp
    · simp
  have hiff : ∀ f g : Fin k → ℕ, (((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m)) ↔
      (∏ i, f i) ≡ (∏ i, g i) [MOD m] := fun f g => by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  calc ∑ χ ∈ X, ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k)
      ≤ ∑ χ : DirichletCharacter ℂ m,
          ‖∑ p ∈ S, χ (p : ZMod m) * (p : ℂ) ^ (-(Complex.I * t))‖ ^ (2 * k) :=
        Finset.sum_le_univ_sum_of_nonneg hnn
    _ = ‖Z‖ := hZ1
    _ ≤ ∑ f ∈ T, ‖∑ g ∈ T, (w f * (starRingEnd ℂ) (w g)) *
          (if ((∏ i, g i : ℕ) : ZMod m) =
              ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ := by
        rw [hZ2]; exact norm_sum_le _ _
    _ ≤ ∑ f ∈ T, ∑ g ∈ T, ‖(w f * (starRingEnd ℂ) (w g)) *
          (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℂ) else 0)‖ :=
        Finset.sum_le_sum fun f _ => norm_sum_le _ _
    _ = ∑ f ∈ T, ∑ g ∈ T,
          (if ((∏ i, g i : ℕ) : ZMod m) = ((∏ i, f i : ℕ) : ZMod m) then (m.totient : ℝ) else 0) :=
        Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => hterm f hf g hg
    _ = _ := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        by_cases hc : (∏ i, f i) ≡ (∏ i, g i) [MOD m]
        · rw [ite_eq_left ((hiff f g).2 hc)]
          simp [hc]
        · rw [ite_eq_right (mt (hiff f g).1 hc)]
          simp [hc]

end APAsymp

/-- **L3.5(4a) step (remaining characters, `L²` count)** (PDF p. 23): orthogonality
`φ(m′)^{-1}∑_χ |Q(χ,it)|^{2u₀} ≤ ∑_{n₁} c₁(n₁) ∑_{n₂ ≡ n₁ (m′)} c₁(n₂)`, and for fixed `n₁` and
`(p_{k+1},…,p_{u₀})` the prefix `p₁⋯p_k ≤ y₁^k` lies in one residue class mod `m′`
(`k = ⌈ln m′/ln(y₁/2)⌉ ≤ u₀`, `m′ < y₁^{u₀/2}`), at most `2y₁^k/m′` integers with `≤ k!`
representations each: `∑_{χ ∈ X} |Q(χ,it)|^{2u₀} ≤ φ(m′) · 2(3u₀ ln y₁)^{u₀}|P(y₁)|^{2u₀}/m′`
for any set `X` of characters mod `m′`. -/
theorem sum_norm_Qpoly_pow_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      ∀ (X : Finset (DirichletCharacter ℂ (m' z₀ mAP))) (t : ℝ),
        ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀) ≤
          Nat.totient (m' z₀ mAP) *
            (2 * (3 * u₀ * log y₁) ^ u₀ * ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) / m' z₀ mAP) := by
  obtain ⟨x₀, hx4, hx₀⟩ := dyadicPrimes_card_ge hC.pnt
  refine (mAP_X0_pos_and_cutoff_params.and (admissible_y_ge x₀)).mono
    fun P _ h y₁ u₀ z₀ R mAP hA X t => ?_
  obtain ⟨hpar, hyge⟩ := h
  obtain ⟨hm, -, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hy : x₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  have : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hy4 : (4 : ℝ) ≤ y₁ := le_trans hx4 hy
  have hy1 : 1 ≤ y₁ := by
    have : (1 : ℝ) ≤ y₁ := by linarith
    exact_mod_cast this
  have hL : 0 < log (y₁ : ℝ) := log_pos (by linarith)
  have hSP : ∀ p ∈ redPrimes y₁ (m' z₀ mAP), p.Prime ∧ p ≤ y₁ := fun p hp => by
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
    have := Weight.mem_primes.1 h1
    exact ⟨this.1, this.2.2⟩
  have hScop : ∀ p ∈ redPrimes y₁ (m' z₀ mAP), 0 < p ∧ Nat.Coprime p (m' z₀ mAP) :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have hpp := (Weight.mem_primes.1 h1).1
      exact ⟨hpp.pos, (Nat.Prime.coprime_iff_not_dvd hpp).2 h2⟩
  have step1 := sum_norm_pow_le (m' z₀ mAP) (redPrimes y₁ (m' z₀ mAP)) hScop u₀ t X
  have step2 := card_pairs_le (m' z₀ mAP) hm' (redPrimes y₁ (m' z₀ mAP)) y₁ hSP u₀
  have hmY : m' z₀ mAP ≤ y₁ ^ u₀ :=
    (Nat.div_le_self _ _).trans (hA.2.1.trans (QAP_le_pow u₀ hy1))
  have hmm0 : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'
  have hcard : ((((Fintype.piFinset fun _ : Fin u₀ => redPrimes y₁ (m' z₀ mAP)) ×ˢ
        (Fintype.piFinset fun _ : Fin u₀ => redPrimes y₁ (m' z₀ mAP))).filter
        fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m' z₀ mAP]).card : ℝ) ≤
      ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ u₀ *
        ((u₀.factorial : ℝ) * (((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) + 1)) := by
    exact_mod_cast step2
  have hdiv : ((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) + 1 ≤ 2 * ((y₁ : ℝ) ^ u₀ / m' z₀ mAP) := by
    have a1 : ((y₁ ^ u₀ / m' z₀ mAP : ℕ) : ℝ) ≤ ((y₁ ^ u₀ : ℕ) : ℝ) / (m' z₀ mAP : ℝ) :=
      Nat.cast_div_le
    have a2 : 1 ≤ ((y₁ ^ u₀ : ℕ) : ℝ) / (m' z₀ mAP : ℝ) :=
      (one_le_div hmm0).2 (by exact_mod_cast hmY)
    push_cast at a1 a2
    linarith
  have hyle : (y₁ : ℝ) ≤ 3 * log y₁ * ((dyadicPrimes y₁).card : ℝ) := by
    have h1 := hx₀ y₁ hy
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * log y₁)).1 h1
    linarith
  have hY : (y₁ : ℝ) ^ u₀ ≤ (3 * log y₁ * ((dyadicPrimes y₁).card : ℝ)) ^ u₀ :=
    pow_le_pow_left₀ (by positivity) hyle u₀
  have hfac : (u₀.factorial : ℝ) ≤ (u₀ : ℝ) ^ u₀ := by
    exact_mod_cast Nat.factorial_le_pow u₀
  have hs : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hφ : (0 : ℝ) ≤ Nat.totient (m' z₀ mAP) := by positivity
  calc ∑ χ ∈ X, ‖Qpoly y₁ z₀ mAP χ t‖ ^ (2 * u₀)
      ≤ (Nat.totient (m' z₀ mAP) : ℝ) * ((((Fintype.piFinset fun _ : Fin u₀ =>
          redPrimes y₁ (m' z₀ mAP)) ×ˢ (Fintype.piFinset fun _ : Fin u₀ =>
          redPrimes y₁ (m' z₀ mAP))).filter
          fun x => (∏ i, x.1 i) ≡ (∏ i, x.2 i) [MOD m' z₀ mAP]).card : ℝ) := step1
    _ ≤ (Nat.totient (m' z₀ mAP) : ℝ) * (((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ u₀ *
          ((u₀.factorial : ℝ) * (2 * ((y₁ : ℝ) ^ u₀ / m' z₀ mAP)))) := by
        refine mul_le_mul_of_nonneg_left (hcard.trans ?_) hφ
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ (Nat.totient (m' z₀ mAP) : ℝ) * (((dyadicPrimes y₁).card : ℝ) ^ u₀ *
          ((u₀ : ℝ) ^ u₀ * (2 * ((3 * log y₁ * ((dyadicPrimes y₁).card : ℝ)) ^ u₀ /
            m' z₀ mAP)))) := by
        gcongr
    _ = _ := by ring

/-! ### Helpers for `rest_mellin_terms_le` -/

namespace APAsymp

theorem exp_ten_ge : (12800 : ℝ) ≤ exp 10 := by
  have h : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (12800 : ℝ) ≤ 2.7 ^ 10 := by norm_num
    _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) two_point_seven_le_exp_one 10

theorem exp_18_ge : (26700000 : ℝ) ≤ exp 18 := by
  have h : exp 18 = exp 1 ^ 18 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (26700000 : ℝ) ≤ 2.7 ^ 18 := by norm_num
    _ ≤ exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) two_point_seven_le_exp_one 18

/-- `(1 + s) e^{−s/10} ≤ e^{−s/20}` for `s ≥ 1000`. -/
theorem tail_exp_bound {s : ℝ} (hs : 1000 ≤ s) : (1 + s) * exp (-s / 10) ≤ exp (-s / 20) := by
  have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ s / 20 by linarith)
  have h1 : 1 + s ≤ exp (s / 20) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) (by linarith : (0 : ℝ) ≤ s - 760)]
  calc (1 + s) * exp (-s / 10) ≤ exp (s / 20) * exp (-s / 10) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-s / 20) := by rw [← exp_add]; congr 1; ring

/-- `|P(y₁)|^n ≤ y₁^n · C` whenever `Z_P(y₁)^n ≤ C` (as `|P(y₁)| ≤ y₁ Z_P(y₁)`). -/
theorem card_pow_le {y₁ u₀ : ℕ} (hy0 : 0 < (y₁ : ℝ)) {C : ℝ}
    (hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ C) :
    ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤ (y₁ : ℝ) ^ (4 * u₀ - 1) * C := by
  have hPc : ((dyadicPrimes y₁).card : ℝ) ≤ y₁ * ZP y₁ := by
    have hq : ∀ q ∈ dyadicPrimes y₁, (1 : ℝ) ≤ y₁ * (1 / (q : ℝ)) := by
      intro q hq
      obtain ⟨hqp, -, hqy⟩ := Weight.mem_primes.1 hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have : (q : ℝ) ≤ y₁ := by exact_mod_cast hqy
      rw [mul_one_div, le_div_iff₀ hq0]; linarith
    calc ((dyadicPrimes y₁).card : ℝ) = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ dyadicPrimes y₁, (y₁ : ℝ) * (1 / (q : ℝ)) := Finset.sum_le_sum hq
      _ = y₁ * ZP y₁ := by rw [← Finset.mul_sum]; rfl
  calc _ ≤ ((y₁ : ℝ) * ZP y₁) ^ (4 * u₀ - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _
    _ = (y₁ : ℝ) ^ (4 * u₀ - 1) * ZP y₁ ^ (4 * u₀ - 1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hZn (pow_nonneg hy0.le _)

/-- `|X₂| ≤ φ(m′)`. -/
theorem card_X2_le (N : ℝ) (y₁ z₀ mAP : ℕ) (hm : 0 < mAP) :
    ((X2 N y₁ z₀ mAP).card : ℝ) ≤ Nat.totient (m' z₀ mAP) := by
  classical
  have : NeZero (m' z₀ mAP) := ⟨(m'_pos hm).ne'⟩
  have h1 : (X2 N y₁ z₀ mAP).card ≤ Fintype.card (DirichletCharacter ℂ (m' z₀ mAP)) :=
    Finset.card_le_univ _
  have h2 : Fintype.card (DirichletCharacter ℂ (m' z₀ mAP)) = Nat.totient (m' z₀ mAP) := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (m' z₀ mAP)
  exact_mod_cast h1.trans h2.le

/-- First numerical core of `rest_mellin_terms_le` (the `‖ψ̂‖₁ K` term), in log-space form. -/
theorem rest_num1 {Λ a u ly κ Cq sq : ℝ} (_hΛ : 10 ^ 4 ≤ Λ) (ha : a ≤ Λ / 10 ^ 5) (ha1 : 1 ≤ a)
    (hu : u ≤ Λ / 400) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hCq : Cq ≤ exp (Λ / 4)) (hCq0 : 0 ≤ Cq) (hsq : sq ≤ u) (hsq0 : 0 ≤ sq) :
    (1 / (2 * π)) * (120 + 120 * a) * 40 * exp (-(3 / 5 * Λ)) * Cq * sq * exp (4 * u * ly) ≤
      (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) := by
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 1 / (2 * π) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA0 : 0 ≤ 120 + 120 * a := by linarith
  have hc : (1 / (2 * π)) * (120 + 120 * a) * 40 ≤ 800 * exp a := by
    have h2 : (1 + a) ≤ exp a := by linarith [add_one_le_exp a]
    calc (1 / (2 * π)) * (120 + 120 * a) * 40 ≤ (1 / 6) * (120 + 120 * a) * 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA0) (by norm_num)
      _ = 800 * (1 + a) := by ring
      _ ≤ 800 * exp a := by linarith
  have hsq' : sq ≤ exp (Λ / 400) :=
    hsq.trans (hu.trans (by linarith [add_one_le_exp (Λ / 400)]))
  have s1 := mul_le_mul_of_nonneg_right hc (exp_pos (-(3 / 5 * Λ))).le
  have s2 := mul_le_mul s1 hCq hCq0 (by positivity)
  have s3 := mul_le_mul s2 hsq' hsq0 (by positivity)
  have s4 := mul_le_mul_of_nonneg_right s3 (exp_pos (4 * u * ly)).le
  have hX : 800 * exp a * exp (-(3 / 5 * Λ)) * exp (Λ / 4) * exp (Λ / 400) * exp (4 * u * ly) =
      800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) := by
    simp only [exp_add]; ring
  have hu0 : 0 ≤ u := le_trans hsq0 hsq
  have huκ : u * κ ≤ Λ / 800 := by
    calc u * κ ≤ (Λ / 400) * (1 / 2) := mul_le_mul hu hκ hκ0 (by linarith)
      _ = Λ / 800 := by ring
  have hZ : (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) =
      (1 / 16) * exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := by
    simp only [exp_add]; ring
  have hkey : 12800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) ≤
      exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := by
    calc 12800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly)
        ≤ exp 10 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) :=
          mul_le_mul_of_nonneg_right exp_ten_ge (exp_pos _).le
      _ = exp (10 + (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly)) := (exp_add _ _).symm
      _ ≤ exp (-27 * a + (4 * u * (ly - κ) - 2 - Λ / 5)) := exp_le_exp.2 (by nlinarith [huκ])
  calc (1 / (2 * π)) * (120 + 120 * a) * 40 * exp (-(3 / 5 * Λ)) * Cq * sq * exp (4 * u * ly)
      ≤ 800 * exp a * exp (-(3 / 5 * Λ)) * exp (Λ / 4) * exp (Λ / 400) * exp (4 * u * ly) := s4
    _ = 800 * exp (a + -(3 / 5 * Λ) + Λ / 4 + Λ / 400 + 4 * u * ly) := hX
    _ ≤ (1 / 16) * exp (-27 * a) * exp (4 * u * (ly - κ) - 2 - Λ / 5) := by
        rw [hZ]; linarith [hkey]

/-- Second numerical core of `rest_mellin_terms_le` (the tail `|t| > T_Mel` term). -/
theorem rest_num2 {Λ a u ly lnN s sq : ℝ} (hΛ : 10 ^ 4 ≤ Λ) (ha : a ≤ Λ / 10 ^ 5)
    (hu : u ≤ Λ / 400) (hsq : sq ≤ u) (hsq0 : 0 ≤ sq)
    (hq : 4 * u * ly ≤ lnN / 2) (hlnN : lnN ≤ exp (Λ / 10 ^ 6))
    (hs : exp (7 / 20 * Λ) ≤ s) :
    (1 / (2 * π)) * 10 * sq * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * ((1 + s) * exp (-s / 10))) ≤ (1 / 8) * exp (-27 * a) := by
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 1 / (2 * π) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hE2 : 1 + 7 / 20 * Λ ≤ exp (7 / 20 * Λ) := by linarith [add_one_le_exp (7 / 20 * Λ)]
  have hs1000 : 1000 ≤ s := by linarith
  have htl := tail_exp_bound hs1000
  have hE12 : 3000 * exp (Λ / 10 ^ 6) ≤ exp (7 / 20 * Λ) := by
    have e : exp (7 / 20 * Λ) = exp ((7 / 20 - 1 / 10 ^ 6) * Λ) * exp (Λ / 10 ^ 6) := by
      rw [← exp_add]; congr 1; ring
    have h2 : 1 + (7 / 20 - 1 / 10 ^ 6) * Λ ≤ exp ((7 / 20 - 1 / 10 ^ 6) * Λ) := by
      linarith [add_one_le_exp ((7 / 20 - 1 / 10 ^ 6) * Λ)]
    have h3 : (3000 : ℝ) ≤ exp ((7 / 20 - 1 / 10 ^ 6) * Λ) := by linarith
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
  have hq2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 20 * Λ by linarith)
  have hΛ2 : 10 ^ 4 * Λ ≤ Λ ^ 2 := by nlinarith
  have hkey : 18 + Λ / 400 + 4 * u * ly + 57 * a - s / 20 ≤ 0 := by
    nlinarith [hq, hlnN, hE12, hs, hq2, hΛ2, ha, hΛ]
  have hsq' : sq ≤ exp (Λ / 400) :=
    hsq.trans (hu.trans (by linarith [add_one_le_exp (Λ / 400)]))
  have hB : 0 ≤ 10 ^ 6 * (2 * exp (30 * a)) := by positivity
  have step1 : (1 / (2 * π)) * 10 * sq * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * ((1 + s) * exp (-s / 10))) ≤
      (1 / 6) * 10 * exp (Λ / 400) * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * exp (-s / 20)) := by
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left htl hB)
      (mul_nonneg hB (mul_nonneg (by linarith) (exp_pos _).le)) (by positivity)
    refine mul_le_mul ?_ le_rfl (exp_pos _).le (by positivity)
    refine mul_le_mul ?_ hsq' hsq0 (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have step2 : (1 / 6) * 10 * exp (Λ / 400) * exp (4 * u * ly) *
        (10 ^ 6 * (2 * exp (30 * a)) * exp (-s / 20)) =
      (10 ^ 7 / 3) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) := by
    simp only [exp_add]; ring
  have step3 : (8 * (10 ^ 7 / 3 : ℝ)) *
      exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) ≤ 1 := by
    calc (8 * (10 ^ 7 / 3 : ℝ)) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a)
        ≤ exp 18 * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) :=
          mul_le_mul_of_nonneg_right (by norm_num; linarith [exp_18_ge]) (exp_pos _).le
      _ = exp (18 + (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a)) := (exp_add _ _).symm
      _ ≤ 1 := by rw [exp_le_one_iff]; linarith [hkey]
  have hW : exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) =
      exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20 + 27 * a) * exp (-27 * a) := by
    rw [← exp_add]; congr 1; ring
  have h5 := mul_le_mul_of_nonneg_right step3 (exp_pos (-27 * a)).le
  calc _ ≤ _ := step1
    _ = (10 ^ 7 / 3) * exp (Λ / 400 + 4 * u * ly + 30 * a + -s / 20) := step2
    _ ≤ (1 / 8) * exp (-27 * a) := by rw [hW]; nlinarith [h5]

end APAsymp

/-- **L3.5(4a) step (remaining characters, numerics)** (PDF pp. 22–23):
with `‖ψ̂±‖₁ ≤ 120 + 4 ln(1/η₁) ≤ 130(ln ln N)²` and the tail bound of Lemma 3.1(2)
(`T_Mel ≥ 2000/σ`, `σ = η₁δ₁/2 ≥ L_N(1/3,−0.21)`, `exp(−√(σT_Mel)/10) ≪ N^{−100}`), the bound
`y₁|P(y₁)|^{4u₀−1}/(X₀(4u₀)! ν(z₀)) ≤ L_N(1/3, 0.005)` from part (3), `δ₁ ≥ L_N(1/3,−1/5)`,
`θ_ls = L_N(1/3,−3/5)`, `(3u₀ ln y₁)^{u₀} ≤ L_N(1/3, 0.25)`, `φ(m′) ≤ m′`,
`(2R+1) ≥ H/(g m′)`: the two terms of `norm_charSum_X2_le_mellin` with `K = restK` are at most
`¼e^{−27(ln ln N)²} ν(z₀) D` (the first is `≤ L_N(1/3,−0.14) ν D`, the tail `≤ N^{−50} ν D`). -/
theorem rest_mellin_terms_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP +
            (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
              ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
  refine ((mAP_X0_pos_and_cutoff_params.and
    (nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hu1 := hA.one_le_u₀
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨hBy, hyQ, hu, -, h4u, h8⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hu0pos : (0 : ℝ) < u₀ := by linarith
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) ≤ log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hone := one_le_llN_sq hL
  have hlnN : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 10 ^ 6) :=
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log hL0).symm
      _ ≤ _ := exp_le_exp.2 hllΛ
  have h4u' : 4 * (u₀ : ℝ) ≤ 24 / 25 * Ups (P.N : ℝ) := by
    have e : (0.96 : ℝ) = 24 / 25 := by norm_num
    rw [e] at h4u; exact h4u
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith
  have hκ := Params.κ0_bounds
  have hκ0 : 0 ≤ κ0 := by
    have e : (0.3465 : ℝ) = 693 / 2000 := by norm_num
    have := hκ.1; rw [e] at this; linarith
  have hκhalf : κ0 ≤ 1 / 2 := by
    have e : (0.3466 : ℝ) = 1733 / 5000 := by norm_num
    have := hκ.2; rw [e] at this; linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 hu0pos
  have hsqrt : sqrt (u₀ : ℝ) ≤ u₀ :=
      Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
  -- `4 u₀ ln y₁ ≤ ln N / 2`
  obtain ⟨hr1, -, -, -, hlQ0, -, hup⟩ := Params.logQ0_bounds hP (by linarith [hL.U]) hL.pow
  have hyQ' : (y₁ : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  have hlyQ : log (y₁ : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log hy0 hyQ'
  have hq : 4 * (u₀ : ℝ) * log (y₁ : ℝ) ≤ log (P.N : ℝ) / 2 := by
    have h1 : 4 * (u₀ : ℝ) * log (y₁ : ℝ) ≤ 24 / 25 * Ups (P.N : ℝ) * log (P.Q0 : ℝ) :=
      mul_le_mul h4u' hlyQ hly0 (by linarith)
    have h2 : (3 * Ups (P.N : ℝ) - 3) * log (P.Q0 : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
      mul_le_mul_of_nonneg_right hr1 hlQ0
    have h3 := mul_nonneg (show (0 : ℝ) ≤ 27 / 50 * Ups (P.N : ℝ) - 3 / 2 by linarith) hlQ0
    linarith only [h1, h2, h3, hup]
  -- `θ_ls` and `(3 u₀ ln y₁)^{u₀}`
  have hθ : θls P.N = exp (-(3 / 5 * Lambda13 (P.N : ℝ))) := by
    unfold θls L13; congr 1; ring
  have hCq : (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ ≤ exp (Lambda13 (P.N : ℝ) / 4) := by
    have h8' : (8 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ ≤ exp (Lambda13 (P.N : ℝ) / 4) := by
      refine h8.trans (le_of_eq ?_)
      unfold L13; congr 1; ring
    refine le_trans (pow_le_pow_left₀ ?_ ?_ u₀) h8'
    · exact mul_nonneg (mul_nonneg (by norm_num) hu0pos.le) hly0
    · linarith only [mul_nonneg hu0pos.le hly0]
  have hCq0 : 0 ≤ (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0pos.le) hly0) _
  -- the tuple count
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hB0 : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀ :=
    mul_nonneg (mul_nonneg hφpos.le hFpos.le) hν0
  have hcardPn := card_pow_le (u₀ := u₀) hy0 hZn
  have hy4 : (y₁ : ℝ) ^ (4 * u₀) = y₁ * (y₁ : ℝ) ^ (4 * u₀ - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hyexp : (y₁ : ℝ) ^ (4 * u₀) = exp (4 * (u₀ : ℝ) * log (y₁ : ℝ)) := by
    have h := exp_nat_mul (log (y₁ : ℝ)) (4 * u₀)
    rw [exp_log hy0] at h
    rw [← h]; congr 1; push_cast; ring
  -- `H` and `D`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hHgm : H mAP R ≤ (g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1) := by
    rw [hHg]; linarith only [mul_nonneg hgR.le hm'R.le]
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hHW : (1 / 2) * exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 - Lambda13 (P.N : ℝ) / 5) ≤
      H mAP R := by
    have e1 : exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 - Lambda13 (P.N : ℝ) / 5) =
        exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2) *
          exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right hz1 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    have h2 := mul_le_mul_of_nonneg_right hX2 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    have h3 : X0 z₀ R mAP * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R := hlo
    rw [e1]
    linarith only [h1, h2, h3]
  -- the Gevrey cutoff `ψ`
  have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
    obtain ⟨hc1, hc2, -⟩ := hψ
    rcases hψψ with h | h
    · rw [h]; exact hc1
    · rw [h]; exact hc2
  obtain ⟨-, -, -, -, -, hnorm, htail⟩ := hcom
  have hlogη : log (1 / η1 P) = 30 * P.llN ^ 2 := by
    unfold η1
    rw [one_div, ← exp_neg, log_exp]; ring
  have hmn : mnorm ψ ≤ 120 + 4 * (30 * P.llN ^ 2) := by
    have h : mnorm ψ ≤ 120 + 4 * log (1 / η1 P) := hnorm
    rw [hlogη] at h; exact h
  have hδlow : exp (-(Lambda13 (P.N : ℝ)) / 5) ≤ δ1 z₀ R mAP := by
    unfold δ1
    rw [le_div_iff₀ hX]
    have e : L13 P.N (-1 / 5) = exp (-(Lambda13 (P.N : ℝ)) / 5) := by
      unfold L13; congr 1; ring
    rw [← e]; linarith
  have hσpos : 0 < η1 P * δ1 z₀ R mAP / 2 := by
    have : 0 < η1 P := exp_pos _
    exact div_pos (mul_pos this hδ0) (by norm_num)
  have hσ2 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) ≤ 2 * (η1 P * δ1 z₀ R mAP / 2) := by
    have h1 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) =
        exp (-30 * P.llN ^ 2) * exp (-(Lambda13 (P.N : ℝ)) / 5) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]
    have : exp (-30 * P.llN ^ 2) * exp (-(Lambda13 (P.N : ℝ)) / 5) ≤ η1 P * δ1 z₀ R mAP :=
      mul_le_mul_of_nonneg_left hδlow (exp_pos _).le
    linarith
  have hT : TMel P.N = exp (Lambda13 (P.N : ℝ)) := by
    unfold TMel L13; congr 1; ring
  have hστ : exp (7 / 10 * Lambda13 (P.N : ℝ)) ≤ η1 P * δ1 z₀ R mAP / 2 * TMel P.N := by
    have hx : 2 * exp (7 / 10 * Lambda13 (P.N : ℝ)) ≤
        exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) := by
      have e1 : exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) =
          exp (7 / 10 * Lambda13 (P.N : ℝ)) * exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have e2 : 2 ≤ exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2) := by
        have := add_one_le_exp (Lambda13 (P.N : ℝ) / 10 - 30 * P.llN ^ 2)
        linarith
      rw [e1]
      linarith only [mul_le_mul_of_nonneg_left e2 (exp_pos (7 / 10 * Lambda13 (P.N : ℝ))).le]
    have hm1 : exp (-(30 * P.llN ^ 2) - Lambda13 (P.N : ℝ) / 5) * exp (Lambda13 (P.N : ℝ)) =
        exp (Lambda13 (P.N : ℝ) - 30 * P.llN ^ 2 - Lambda13 (P.N : ℝ) / 5) := by
      rw [← exp_add]; congr 1; ring
    have hm2 := mul_le_mul_of_nonneg_right hσ2 (exp_pos (Lambda13 (P.N : ℝ))).le
    rw [hT]
    linarith only [hx, hm1, hm2, exp_pos (7 / 10 * Lambda13 (P.N : ℝ))]
  have hT2000 : 2000 / (η1 P * δ1 z₀ R mAP / 2) ≤ TMel P.N := by
    rw [div_le_iff₀ hσpos]
    have := add_one_le_exp (7 / 10 * Lambda13 (P.N : ℝ))
    linarith [hστ]
  have htl := htail (TMel P.N) hT2000
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sqrt (η1 P * δ1 z₀ R mAP / 2 * TMel P.N) := ⟨_, rfl⟩
  rw [← hs] at htl
  have hs_ge : exp (7 / 20 * Lambda13 (P.N : ℝ)) ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le ?_
    have : (exp (7 / 20 * Lambda13 (P.N : ℝ))) ^ 2 = exp (7 / 10 * Lambda13 (P.N : ℝ)) := by
      rw [sq, ← exp_add]; congr 1; ring
    rw [this]; exact hστ
  have h1η : η1 P * exp (30 * P.llN ^ 2) = 1 := by
    unfold η1; rw [← exp_add, show -30 * P.llN ^ 2 + 30 * P.llN ^ 2 = 0 by ring, exp_zero]
  have hdσ : (10 : ℝ) ^ 6 * δ1 z₀ R mAP / (η1 P * δ1 z₀ R mAP / 2) =
      10 ^ 6 * (2 * exp (30 * P.llN ^ 2)) := by
    rw [div_eq_iff hσpos.ne']
    calc (10 : ℝ) ^ 6 * δ1 z₀ R mAP
        = 10 ^ 6 * δ1 z₀ R mAP * (η1 P * exp (30 * P.llN ^ 2)) := by rw [h1η, mul_one]
      _ = _ := by ring
  have hmt : mtail (TMel P.N) ψ ≤
      10 ^ 6 * (2 * exp (30 * P.llN ^ 2)) * ((1 + s) * exp (-s / 10)) := by
    have h : mtail (TMel P.N) ψ ≤ 10 ^ 6 * δ1 z₀ R mAP / (η1 P * δ1 z₀ R mAP / 2) * (1 + s) *
        exp (-s / 10) := htl
    rw [hdσ] at h
    linarith
  have htail0 : 0 ≤ mtail (TMel P.N) ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have h2π : (0 : ℝ) < 1 / (2 * π) := by positivity
  have hecap : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  -- `T₁`
  have hT1 : (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP ≤
      (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have hpowP : ((dyadicPrimes y₁).card : ℝ) ^ (u₀ - 1) * ((dyadicPrimes y₁).card : ℝ) ^ u₀ *
        ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) = ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hrestK : restK P y₁ u₀ z₀ mAP = ((y₁ : ℝ) / g z₀ mAP) *
        (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
        ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold restK
      rw [← hpowP, hθ]
      ring
    have hrest0 : 0 ≤ restK P y₁ u₀ z₀ mAP := by
      rw [hrestK]; positivity
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * 40 *
        exp (-(3 / 5 * Lambda13 (P.N : ℝ))) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) := ⟨_, rfl⟩
    have hQle : Q ≤ (1 / 8) * exp (-27 * P.llN ^ 2) *
        ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1)) := by
      have h := rest_num1 (Λ := Lambda13 (P.N : ℝ)) (a := P.llN ^ 2) (u := (u₀ : ℝ))
        (ly := log (y₁ : ℝ)) (κ := κ0) (Cq := (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀)
        (sq := sqrt (u₀ : ℝ)) hl hll2 hone hu0Λ hκ0 hκhalf hCq hCq0 hsqrt hs0.le
      rw [← hyexp] at h
      rw [hQ]
      have h4 := mul_le_mul_of_nonneg_left hHW hecap
      have h5 := mul_le_mul_of_nonneg_left hHgm hecap
      linarith only [h, h4, h5]
    calc (1 / (2 * π)) * mnorm ψ * restK P y₁ u₀ z₀ mAP
        ≤ (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * restK P y₁ u₀ z₀ mAP := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h2π.le) hrest0
          linarith
      _ = (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * (((y₁ : ℝ) / g z₀ mAP) *
          (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
          ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) := by rw [hrestK]
      _ ≤ (1 / (2 * π)) * (120 + 120 * P.llN ^ 2) * (((y₁ : ℝ) / g z₀ mAP) *
          (4 * exp (-(3 / 5 * Lambda13 (P.N : ℝ)))) *
          ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP) * (3 * (u₀ : ℝ) * log (y₁ : ℝ)) ^ u₀ *
          ((y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
            nu z₀ y₁ u₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hcardPn (by positivity)
      _ = Q * (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
            ((g z₀ mAP : ℝ)⁻¹ * (m' z₀ mAP : ℝ)⁻¹)) := by
          rw [hQ, hy4]; ring
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2) *
            ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ) * (2 * (R : ℝ) + 1))) *
          (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
            ((g z₀ mAP : ℝ)⁻¹ * (m' z₀ mAP : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right hQle
            (mul_nonneg hB0 (mul_nonneg (inv_nonneg.2 hgR.le) (inv_nonneg.2 hm'R.le)))
      _ = (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
          rw [hDd]
          have hg0 : (g z₀ mAP : ℝ) ≠ 0 := hgR.ne'
          have hm0 : (m' z₀ mAP : ℝ) ≠ 0 := hm'R.ne'
          field_simp
  -- `T₂`
  have hT2 : (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ ≤
        (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have hX2c := card_X2_le P.N y₁ z₀ mAP hm
    have hQ2 := rest_num2 (Λ := Lambda13 (P.N : ℝ)) (a := P.llN ^ 2) (u := (u₀ : ℝ))
      (ly := log (y₁ : ℝ)) (lnN := log (P.N : ℝ)) (s := s) (sq := sqrt (u₀ : ℝ))
      hl hll2 hu0Λ hsqrt hs0.le hq hlnN hs_ge
    rw [← hyexp] at hQ2
    -- `Q₂ := (1/2π)·10·√u₀·y₁^{4u₀}·mtail ≤ ⅛ e^{−27a}`
    have hQ2' : (1 / (2 * π)) * 10 * sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) *
        mtail (TMel P.N) ψ ≤ (1 / 8) * exp (-27 * P.llN ^ 2) := by
      refine le_trans ?_ hQ2
      exact mul_le_mul_of_nonneg_left hmt (by positivity)
    have hGinv : (g z₀ mAP : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    have hGinv0 : 0 ≤ (g z₀ mAP : ℝ)⁻¹ := inv_nonneg.2 hgR.le
    have hR1 : (1 : ℝ) ≤ 2 * R + 1 := by linarith
    calc (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ
        ≤ (1 / (2 * π)) * (Nat.totient (m' z₀ mAP) : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
          ((y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
            nu z₀ y₁ u₀)) * mtail (TMel P.N) ψ := by
          refine mul_le_mul_of_nonneg_right ?_ htail0
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX2c h2π.le) (by positivity)) hcardPn
            (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = ((1 / (2 * π)) * 10 * sqrt (u₀ : ℝ) * (y₁ : ℝ) ^ (4 * u₀) * mtail (TMel P.N) ψ) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
              (g z₀ mAP : ℝ)⁻¹) := by
          rw [hy4]; ring
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2)) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) * 1) :=
          mul_le_mul hQ2' (mul_le_mul_of_nonneg_left hGinv hB0) (mul_nonneg hB0 hGinv0)
            (by positivity)
      _ ≤ ((1 / 8) * exp (-27 * P.llN ^ 2)) *
            (((Nat.totient (m' z₀ mAP) : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀) *
              (2 * R + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 hB0) (by positivity)
      _ = (1 / 8) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
          rw [hDd]; ring
  linarith [hT1, hT2]

/-- **L3.5(4a) step (remaining characters)** (PDF pp. 22–23): Mellin inversion
(Lemma 3.1(2)), the tail `|t| > T_Mel`, the pointwise bound `|C₁,m′(χ, it)| ≤ θ_ls|P(y₁)|^{u₀}`
(off `X_heavy` and `F_bad`), the `L²` count of `k`-fold prime products in a residue class, and
part (3) give `|∑_{χ ∈ X₂} χ̄(z₀′)S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ L_N(1/3,−0.14) ν(z₀) ≤
¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem norm_charSum_X2_div_D_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ / D u₀ z₀ R mAP ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and norm_charSum_X2_le_mellin).and
    ((norm_Qpoly_pow_le_θls hC).and ((sum_norm_Qpoly_pow_le hC).and
      (rest_mellin_terms_le hC)))).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ => ?_
  obtain ⟨⟨hpar, hmel⟩, hpt, hL2, hnum⟩ := h
  obtain ⟨hm, -, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hu := hA.one_le_u₀
  have hB : 0 ≤ 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
    unfold θls L13; positivity
  have hK := hmel y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ (restK P y₁ u₀ z₀ mAP) (fun t ht => by
    unfold restK
    exact sum_tbound hu hg (X2 P.N y₁ z₀ mAP) t _ hB
      (fun χ hχ => hpt y₁ u₀ z₀ R mAP hA χ hχ t ht) _
      (hL2 y₁ u₀ z₀ R mAP hA _ t))
  rw [div_le_iff₀ (D_pos u₀ z₀ R mAP hm)]
  exact hK.trans (hnum y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ)

/-- **L3.5(4a) step (numerics)** (PDF p. 22): `(ln N)^83 e^{−34(ln ln N)²} ≤
¼e^{−27(ln ln N)²}`. -/
theorem log_pow_83_mul_exp_neg34_le : EvParams fun P =>
    (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) ≤ (1 / 4) * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_loglog_ge 20, eventually_log_ge 1] with N h h1 P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ))
  have hl : log (P.N : ℝ) = exp x := (exp_log (by linarith)).symm
  rw [hl, ← exp_nat_mul, ← exp_add]
  have h4 : exp (-27 * x ^ 2) * exp (-4) ≤ (1 / 4) * exp (-27 * x ^ 2) := by
    rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have := add_one_le_exp (4 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num; linarith
  refine le_trans ?_ h4
  rw [← exp_add, exp_le_exp]; push_cast; nlinarith

/-! ### Assembly -/

namespace APAsymp

theorem w'_nonneg (y₁ u₀ z₀ mAP n : ℕ) : 0 ≤ w' y₁ u₀ z₀ mAP n := Nat.cast_nonneg _

/-- The sandwich `Σ₋ ≤ Σ ≤ Σ₊` (PDF p. 22): `Σ_ψ` is monotone in `ψ` on `(0, ∞)`. -/
theorem Sig_mono (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP) {ψ₁ ψ₂ : ℝ → ℝ}
    (h : ∀ u, 0 < u → ψ₁ u ≤ ψ₂ u) : Sig y₁ u₀ z₀ R mAP ψ₁ ≤ Sig y₁ u₀ z₀ R mAP ψ₂ := by
  unfold Sig
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h _ ?_) (w'_nonneg _ _ _ _ _)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have : (0 : ℝ) < g z₀ mAP * n := by
    have : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  exact div_pos this hX

theorem norm_charSum_le (y₁ u₀ z₀ R mAP : ℕ) (X : Finset (DirichletCharacter ℂ (m' z₀ mAP)))
    (ψ : ℝ → ℝ) (b : ℝ) (hb : ∀ χ ∈ X, ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ b) :
    ‖charSum y₁ u₀ z₀ R mAP X ψ‖ ≤ X.card * b := by
  unfold charSum
  calc _ ≤ ∑ χ ∈ X, ‖χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _χ ∈ X, b := Finset.sum_le_sum fun χ hχ => by
        rw [norm_mul]
        calc _ ≤ 1 * ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
          _ ≤ b := by rw [one_mul]; exact hb χ hχ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem charSum_split (N : ℝ) (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) :
    charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      charSum y₁ u₀ z₀ R mAP (X1 N y₁ z₀ mAP) ψ + charSum y₁ u₀ z₀ R mAP (X2 N y₁ z₀ mAP) ψ := by
  classical
  have hX2 : X2 N y₁ z₀ mAP = (Xall z₀ mAP).filter fun χ =>
      ¬ (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ Xheavy N y₁ := by
    ext χ; simp only [X2, X1, Finset.mem_filter]; tauto
  unfold charSum
  rw [hX2, X1, Finset.sum_filter_add_sum_filter_not]


end APAsymp

/-- **L3.5(4a) step (orthogonality)** (PDF p. 22): "By Dirichlet character
orthogonality modulo `m′`, `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ∈ X₁} χ̄(z₀′)S±(χ) +
∑_{χ ∈ X₂} χ̄(z₀′)S±(χ))`" (here for any weight `ψ`, all nonprincipal `χ` at once). -/
theorem Sig_eq_Mψ_add_charSum (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (ψ : ℝ → ℝ) :
    ((Sig y₁ u₀ z₀ R mAP ψ : ℝ) : ℂ) = (1 / (Nat.totient (m' z₀ mAP) : ℂ)) *
      ((Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ) := by
  classical
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hm' : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) hg
  have : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hcop : Nat.Coprime (z' z₀ mAP) (m' z₀ mAP) := Nat.coprime_div_gcd_div_gcd hg
  set u := ZMod.unitOfCoprime _ hcop with hu
  have hau : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = u := rfl
  have ha : IsUnit ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) := by rw [hau]; exact u.isUnit
  have hφ : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hm').ne'
  -- the principal term is `S^ψ(χ₀)`
  have hM : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) = Sχ y₁ u₀ z₀ R mAP 1 ψ := by
    unfold Mψ Sχ; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w' y₁ u₀ z₀ mAP n = 0
    · simp [hw]
    · have hun : IsUnit (n : ZMod (m' z₀ mAP)) :=
        (ZMod.unitOfCoprime _ (w'_coprime hw)).isUnit
      rw [MulChar.one_apply hun, mul_one]
  have hall : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
        χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hM, charSum, Xall]
    congr 1
    · rw [hau, ZMod.inv_coe_unit, MulChar.one_apply (u⁻¹).isUnit, one_mul]
    · exact Finset.sum_congr (by ext χ; simp) fun _ _ => rfl
  rw [hall, one_div, eq_inv_mul_iff_mul_eq₀ hφ]
  unfold Sχ Sig
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
      χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ((w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
        (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ)) =
      (w' y₁ u₀ z₀ mAP n : ℂ) * (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ) *
        (if ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) =
            n then (Nat.totient (m' z₀ mAP) : ℂ) else 0) := by
    intro n
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = n ↔ n ≡ z' z₀ mAP [MOD m' z₀ mAP] := by
    rw [ZMod.natCast_eq_natCast_iff]; exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  by_cases hn : n ≡ z' z₀ mAP [MOD m' z₀ mAP]
  · rw [ite_eq_left (hiff.2 hn), ite_eq_left hn]; push_cast; ring
  · rw [ite_eq_right (mt hiff.1 hn), ite_eq_right hn]; simp

/-- **L3.5(4)(a)** Siegel-free short-interval AP asymptotic. -/
theorem lemma_3_5_4a (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APHyp P y₁ u₀ z₀ mAP →
      mAP ≤ QAP y₁ u₀ → (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) →
      let H : ℝ := 2 * mAP * R
      let X₀ : ℝ := (z₀ : ℝ) - mAP * R
      X₀ * L13 P.N (-1 / 5) ≤ H → H ≤ X₀ * exp (-29 * P.llN ^ 2) →
      |avgW y₁ u₀ z₀ mAP R - nu z₀ y₁ u₀| ≤ exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  have HH := ((mAP_X0_pos_and_cutoff_params.and F_mul_avgW_eq_Sig).and
    ((abs_Mψ_div_D_sub_nu_le hC).and (norm_Sχ_div_D_le hC))).and
    (((card_X1_le hC).and (norm_charSum_X2_div_D_le hC)).and
      log_pow_83_mul_exp_neg34_le)
  refine HH.mono fun P _ hP => ?_
  obtain ⟨⟨⟨hpar, hred⟩, ⟨hprin, heach⟩⟩, ⟨hcount, hrest⟩, hnum⟩ := hP
  intro y₁ u₀ z₀ R mAP h4 hQ hF H X₀ hlo hhi
  have hA : APAsympHyp P y₁ u₀ z₀ R mAP := ⟨h4, hQ, hF, hlo, hhi⟩
  obtain ⟨hm, hX, hδ, hη⟩ := hpar y₁ u₀ z₀ R mAP hA
  obtain ⟨ψm, ψp, hψ⟩ := cutoffPair_exists _ _ hδ hη
  set ν := nu z₀ y₁ u₀ with hν
  set e := exp (-27 * P.llN ^ 2) with he
  have hν0 : 0 ≤ ν := nu_nonneg _ _ _
  have he0 : 0 ≤ e := (exp_pos _).le
  have hF0 : 0 < F u₀ R := by unfold F; positivity
  have hφ : 0 < (Nat.totient (m' z₀ mAP) : ℝ) := by
    have : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) (Nat.gcd_pos_of_pos_right _ hm)
    exact_mod_cast Nat.totient_pos.2 this
  have hD : D u₀ z₀ R mAP = F u₀ R * Nat.totient (m' z₀ mAP) := rfl
  have hD0 : 0 < D u₀ z₀ R mAP := by rw [hD]; positivity
  -- the heavy characters, summed
  have hX1 : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      ‖charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ‖ ≤ (1 / 4) * e * ν * D u₀ z₀ R mAP := by
    intro ψ hψψ
    have hb : ∀ χ ∈ X1 P.N y₁ z₀ mAP,
        ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ exp (-34 * P.llN ^ 2) * ν * D u₀ z₀ R mAP := fun χ hχ => by
      have := heach y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ
      rwa [div_le_iff₀ hD0] at this
    have h1 := norm_charSum_le y₁ u₀ z₀ R mAP _ ψ _ hb
    have hc := hcount y₁ u₀ z₀ R mAP hA
    have hνD : 0 ≤ ν * D u₀ z₀ R mAP := mul_nonneg hν0 hD0.le
    calc _ ≤ _ := h1
      _ = ((X1 P.N y₁ z₀ mAP).card : ℝ) * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) := by ring
      _ ≤ (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hνD
      _ ≤ (1 / 4) * e * (ν * D u₀ z₀ R mAP) := mul_le_mul_of_nonneg_right hnum hνD
      _ = _ := by ring
  -- key estimate for `ψ±`: `|Σ±/F − ν| ≤ ¾ e ν`
  have key : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      |Sig y₁ u₀ z₀ R mAP ψ / F u₀ R - ν| ≤ (3 / 4) * e * ν := by
    intro ψ hψψ
    have hp := hprin y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    have hr := hrest y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    rw [div_le_iff₀ hD0] at hr
    have h1 := hX1 ψ hψψ
    set S := Sig y₁ u₀ z₀ R mAP ψ
    set M := Mψ y₁ u₀ z₀ R mAP ψ
    set E1 := charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ
    set E2 := charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ
    have ho := Sig_eq_Mψ_add_charSum y₁ u₀ z₀ R mAP hm ψ
    rw [charSum_split P.N] at ho
    -- `S φ − M = Re(E1 + E2)`
    have hre : S * Nat.totient (m' z₀ mAP) - M = (E1 + E2).re := by
      have hφc : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
      have : ((S * Nat.totient (m' z₀ mAP) - M : ℝ) : ℂ) = E1 + E2 := by
        push_cast; rw [ho]; field_simp; ring
      rw [← this, Complex.ofReal_re]
    have hE : |S * Nat.totient (m' z₀ mAP) - M| ≤ (1 / 2) * e * ν * D u₀ z₀ R mAP := by
      rw [hre]
      calc _ ≤ ‖E1 + E2‖ := Complex.abs_re_le_norm _
        _ ≤ ‖E1‖ + ‖E2‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    -- divide by `D`
    have hSD : S / F u₀ R - M / D u₀ z₀ R mAP =
        (S * Nat.totient (m' z₀ mAP) - M) / D u₀ z₀ R mAP := by
      rw [hD]; field_simp
    have hE' : |S / F u₀ R - M / D u₀ z₀ R mAP| ≤ (1 / 2) * e * ν := by
      rw [hSD, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; exact hE
    calc _ = |(S / F u₀ R - M / D u₀ z₀ R mAP) + (M / D u₀ z₀ R mAP - ν)| := by ring_nf
      _ ≤ |S / F u₀ R - M / D u₀ z₀ R mAP| + |M / D u₀ z₀ R mAP - ν| := abs_add_le _ _
      _ ≤ (1 / 2) * e * ν + (1 / 4) * e * ν := add_le_add hE' hp
      _ = _ := by ring
  -- sandwich
  have hsand := hψ.2.2.1
  have hlow := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₁ := ψm)
    (ψ₂ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).1
  have hupp := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₂ := ψp)
    (ψ₁ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).2
  rw [← hred y₁ u₀ z₀ R mAP hA] at hlow hupp
  have kl := abs_le.1 (key ψm (Or.inl rfl))
  have ku := abs_le.1 (key ψp (Or.inr rfl))
  have hAl : Sig y₁ u₀ z₀ R mAP ψm / F u₀ R ≤ avgW y₁ u₀ z₀ mAP R := by
    rw [div_le_iff₀ hF0]; linarith
  have hAu : avgW y₁ u₀ z₀ mAP R ≤ Sig y₁ u₀ z₀ R mAP ψp / F u₀ R := by
    rw [le_div_iff₀ hF0]; linarith
  have : 0 ≤ e * ν := mul_nonneg he0 hν0
  rw [abs_le]; constructor <;> linarith

end IntegerFactorization
