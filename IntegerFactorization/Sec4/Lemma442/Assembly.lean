module

public import IntegerFactorization.Sec4.Lemma442.Moments

@[expose] public section

/-!
# Lemma 4.4(2), part 7: assembly.
-/

namespace IntegerFactorization

open Real

/-- Local notation "boxRn₀" for the root `boxRn` (`PolyCtx.boxRn` of Lemma 4.4(1) would shadow it
inside `PolyCtx.*` declarations); it is not currently used in this file. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-! ### Assembly -/

/-- Summing a function of the bin over a set whose bins lie in `[0, M)`. -/
theorem sum_bins {R : Finset (ℤ × ℤ)} {bin : ℤ × ℤ → ℕ} {M : ℕ} (h : ∀ w ∈ R, bin w < M)
    (f : ℕ → ℝ) :
    ∑ w ∈ R, f (bin w) = ∑ α ∈ Finset.range M, ((R.filter fun w => bin w = α).card : ℝ) * f α := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.range M)
    (fun w hw => Finset.mem_range.2 (h w hw))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const,
    nsmul_eq_mul]

/-- The number of ordered pairs in adjacent bins, from the rational goodness of `q₀`. -/
theorem sum_adjPartners_le {P : Params} {g₀ g₁ q₀ : ℕ} (hg : P.RationallyGood g₀ g₁ q₀)
    (hb : ∀ w ∈ P.Rq0 g₀ g₁ q₀, P.slopeBin w < P.Mbins) :
    ∑ w₂ ∈ P.Rq0 g₀ g₁ q₀, ((P.adjPartners g₀ g₁ q₀ w₂).card : ℝ) ≤
      L13 P.N (-0.18) * ((P.Rq0 g₀ g₁ q₀).card : ℝ) ^ 2 := by
  set R := P.Rq0 g₀ g₁ q₀
  set Nb : ℕ → ℝ := fun α => ((R.filter fun w => P.slopeBin w = α).card : ℝ)
  have h1 : ∀ w₂ ∈ R, ((P.adjPartners g₀ g₁ q₀ w₂).card : ℝ) ≤
      ∑ w₁ ∈ R, (if AdjBins (P.slopeBin w₁) (P.slopeBin w₂) then (1 : ℝ) else 0) := by
    intro w₂ _
    rw [Finset.sum_boole]
    have : P.adjPartners g₀ g₁ q₀ w₂ ⊆
        R.filter fun w₁ => AdjBins (P.slopeBin w₁) (P.slopeBin w₂) := by
      intro w hw
      unfold Params.adjPartners at hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hw1).2, hw2⟩
    exact_mod_cast Finset.card_le_card this
  refine (Finset.sum_le_sum h1).trans (le_of_eq_of_le ?_ hg.2.2.2)
  have h2 : ∀ w₂ ∈ R, ∑ w₁ ∈ R, (if AdjBins (P.slopeBin w₁) (P.slopeBin w₂) then (1 : ℝ) else 0)
      = ∑ α ∈ Finset.range P.Mbins, Nb α *
          (if AdjBins α (P.slopeBin w₂) then (1 : ℝ) else 0) := fun w₂ _ =>
    sum_bins hb (fun α => if AdjBins α (P.slopeBin w₂) then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum, sum_bins hb (fun β => if AdjBins α β then (1 : ℝ) else 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold AdjBins
  split_ifs <;> simp [Nb, Params.binCount, R, mul_comm]

theorem mul_sq_mul_two_div_sq_eq {L r K4 K5 μ : ℝ} (hr : r ≠ 0) :
    (L * r ^ 2) * (K4 * (K5 * μ / r) * (2 * (K5 * μ / r))) = 2 * (K4 * K5 ^ 2 * L) * μ ^ 2 := by
  field_simp

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
open Classical in
/-- **L4.4(2)** level-0 rational roots, under `P_Lap` (`lap = true`) and `P₀` (`lap = false`). -/
theorem lemma_4_4_2 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      L13 P.N 2.80 ≤ C.μroot q₀ ∧
      ∀ lap : Bool,
        let U := if lap then C.LNBt else C.Bt
        (∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, C.E0 U (C.X0a w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.ν0 w) ∧
        C.E0 U (fun c => if ∑ w ∈ P.Rq0 C.g₀ C.g₁ q₀, C.X0a w c < C.μroot q₀ / 2 then 1 else 0)
          ≤ exp (-25 * P.llN ^ 2) ∧
        C.E0 U (fun c => ∑ w ∈ P.Rq0 C.g₀ C.g₁ q₀, if C.Esk0 w c then C.X0a w c else 0) ≤
          L13 P.N (-0.4) * C.μroot q₀ := by
  have H := ((X0a_le_one_of_mem_Rq0.and (L13_le_μroot_and_ν0_comparable hC)).and
    (slopeBin_lt_Mbins.and (E0_U0_X0a_bounds hC))).and
    (((E0_U0_X0a_mul_le_of_not_adjBins hC).and (E0_U0_X0a_mul_le_of_adjPartners hC)).and
      ((E0_U0_Esk0_X0a_le hC).and root_concentration_numeric))
  refine H.mono fun P _ ⟨⟨⟨hXa, hmu⟩, hbins, hfirst⟩, ⟨hfar, hadj⟩, hesk, hnum⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀
  subst hCP
  have hset : C.RootSetting q₀ := ⟨hHyp, hg, hq₀⟩
  obtain ⟨hμ, hcmp⟩ := hmu C rfl q₀ hset
  refine ⟨hμ, fun lap => ?_⟩
  suffices key : (∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.E0 (C.U0 lap) (C.X0a w) ≤
        (1 + exp (-26 * C.P.llN ^ 2)) * C.ν0 w) ∧
      C.E0 (C.U0 lap) (fun c =>
          if ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.X0a w c < C.μroot q₀ / 2 then 1 else 0) ≤
        exp (-25 * C.P.llN ^ 2) ∧
      C.E0 (C.U0 lap) (fun c =>
          ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 C.P.N (-0.4) * C.μroot q₀ from key
  set U := C.U0 lap
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  set x := exp (-27 * C.P.llN ^ 2) with hx
  set y := exp (-26 * C.P.llN ^ 2) with hy
  obtain ⟨n1, n2, n3⟩ := hnum
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hy0 : 0 ≤ y := (exp_pos _).le
  have hX0 : ∀ w c, 0 ≤ C.X0a w c := fun w c => by
    unfold PolyCtx.X0a wt; split_ifs <;> positivity
  have hX1 := hXa C rfl q₀ hset
  have hν0 : ∀ w, 0 ≤ C.ν0 w := fun w => nu_nonneg _ _ _
  set e : ℤ × ℤ → ℝ := fun w => C.E0 U (C.X0a w) with he_def
  have he0 : ∀ w, 0 ≤ e w := fun w => C.E0_nonneg fun _ _ => hX0 w _
  have hfst := hfirst C rfl q₀ hset lap
  have hμpos : 0 < C.μroot q₀ := lt_of_lt_of_le (exp_pos _) hμ
  refine ⟨fun w hw => (hfst w hw).2, ?_, ?_⟩
  swap
  · -- `E_sk`
    rw [C.E0_sum]
    have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
    calc _ ≤ ∑ w ∈ R, L13 C.P.N (-0.90) * C.ν0 w :=
          Finset.sum_le_sum fun w hw => hesk C rfl q₀ hset lap w hw
      _ = L13 C.P.N (-0.90) * C.μroot q₀ := by rw [← Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right n3 hμpos.le
  -- Chebyshev
  set μ := C.μroot q₀ with hμdef
  have hμR : μ = ∑ w ∈ R, C.ν0 w := rfl
  set m := C.E0 U (C.Zroot q₀) with hm_def
  have hm_eq : m = ∑ w ∈ R, e w := by
    rw [hm_def]; unfold PolyCtx.Zroot; exact C.E0_sum R U (fun w => C.X0a w)
  have hm_up : m ≤ 2 * μ := by
    rw [hm_eq, hμR]
    calc ∑ w ∈ R, e w ≤ ∑ w ∈ R, (1 + y) * C.ν0 w := Finset.sum_le_sum fun w hw => (hfst w hw).2
      _ = (1 + y) * ∑ w ∈ R, C.ν0 w := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ w ∈ R, C.ν0 w := by
          have h0 := Finset.sum_nonneg fun w (_ : w ∈ R) => hν0 w
          linarith only [mul_nonneg (sub_nonneg.2 n1) h0, h0]
  have hm_lo : 5 / 6 * μ ≤ m := by
    rw [hm_eq]
    calc 5 / 6 * μ ≤ (1 - y) * μ := by
          linarith only [mul_nonneg (sub_nonneg.2 n1) hμpos.le]
      _ = ∑ w ∈ R, (1 - y) * C.ν0 w := by rw [hμR, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun w hw => (hfst w hw).1
  have hm0 : 0 ≤ m := by linarith only [hm_lo, hμpos]
  have hZ : C.Z0 U ≠ 0 := by
    intro h
    have : m = 0 := C.E0_of_Z0_eq_zero h _
    linarith only [this, hm_lo, hμpos]
  set t := m - μ / 2 with ht_def
  have ht : μ / 3 ≤ t := by linarith only [hm_lo, ht_def]
  have htpos : 0 < t := by linarith only [ht, hμpos]
  have hev : (fun c => if ∑ w ∈ R, C.X0a w c < μ / 2 then (1 : ℝ) else 0) =
      fun c => if C.Zroot q₀ c < m - t then 1 else 0 := by
    funext c; unfold PolyCtx.Zroot; congr 2; ring
  rw [hev]
  refine (C.E0_cheb hZ (C.Zroot q₀) htpos).trans ?_
  rw [← hm_def]
  -- second moment
  have hZ2 : C.E0 U (fun c => C.Zroot q₀ c ^ 2) =
      ∑ w₁ ∈ R, ∑ w₂ ∈ R, C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) := by
    have : (fun c => C.Zroot q₀ c ^ 2) = fun c => ∑ w₁ ∈ R, ∑ w₂ ∈ R, C.X0a w₁ c * C.X0a w₂ c := by
      funext c; unfold PolyCtx.Zroot; rw [sq, Finset.sum_mul_sum]
    rw [this, C.E0_sum]
    exact Finset.sum_congr rfl fun w₁ _ => C.E0_sum R U (fun w₂ c => C.X0a w₁ c * C.X0a w₂ c)
  set K4 := (log (C.P.N : ℝ)) ^ 4
  set K5 := (log (C.P.N : ℝ)) ^ 5
  have hlog0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := log_natCast_nonneg _
  have hK4 : 0 ≤ K4 := by positivity
  have hK5 : 0 ≤ K5 := by positivity
  set B : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    (1 + 8 * x) * e w₁ * e w₂ + PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) +
      PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂) with hB
  have hpair : ∀ w₁ ∈ R, ∀ w₂ ∈ R,
      C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤ B w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have t0 : 0 ≤ (1 + 8 * x) * e w₁ * e w₂ :=
      mul_nonneg (mul_nonneg (by linarith only [hx0]) (he0 w₁)) (he0 w₂)
    have t1 := PolyCtx.iv_nonneg (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (he0 w₁)
    have t2 := PolyCtx.iv_nonneg (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂)
      (mul_nonneg (mul_nonneg hK4 (hν0 w₁)) (he0 w₂))
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]
      have : C.E0 U (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤ e w₁ :=
        C.E0_mono fun c _ => mul_le_of_le_one_right (hX0 w₁ c) (hX1 w₂ hw₂ c)
      linarith only [this, t0, t2]
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases hab : AdjBins (C.P.slopeBin w₁) (C.P.slopeBin w₂)
    · have hmem : w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hab⟩
      rw [PolyCtx.iv_of hmem]
      have := hadj C rfl q₀ hset lap w₂ hw₂ w₁ hmem
      linarith only [this, t0, t1]
    · have := hfar C rfl q₀ hset lap w₁ hw₁ w₂ hw₂ hne hab
      linarith only [this, t1, t2]
  -- counting
  have hRpos : (0 : ℝ) < R.card := by
    have : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : μ = 0 := by rw [hμR, h, Finset.sum_empty]
      linarith only [this, hμpos]
    exact_mod_cast this.card_pos
  set Cm := K5 * μ / R.card
  have hCm : 0 ≤ Cm := div_nonneg (mul_nonneg hK5 hμpos.le) hRpos.le
  have hνmax : ∀ w ∈ R, C.ν0 w ≤ Cm := by
    intro w hw
    rw [le_div_iff₀ hRpos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ R) => hcmp w hw w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    rw [hμR]; linarith only [h]
  have hemax : ∀ w ∈ R, e w ≤ 2 * Cm := by
    intro w hw
    have h1 := (hfst w hw).2; have h2 := hνmax w hw; have h3 := hν0 w
    linarith only [h1, h2, h3, hCm, mul_nonneg (sub_nonneg.2 n1) h3]
  have hcount := sum_adjPartners_le (Finset.mem_filter.1 hq₀).2 (hbins C rfl q₀ hset)
  have s0 : ∑ w₁ ∈ R, ∑ w₂ ∈ R, (1 + 8 * x) * e w₁ * e w₂ = (1 + 8 * x) * m ^ 2 := by
    rw [hm_eq, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ => by ring
  have s1 : ∑ w₁ ∈ R, ∑ w₂ ∈ R, PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]
    have : ((R ∩ {w₁}).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right : R ∩ {w₁} ⊆ {w₁})
      rw [Finset.card_singleton] at this; exact_mod_cast this
    nlinarith only [mul_nonneg (sub_nonneg.2 this) (he0 w₁)]
  have s2 : ∑ w₁ ∈ R, ∑ w₂ ∈ R,
      PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂) ≤
      2 * (K4 * K5 ^ 2 * L13 C.P.N (-0.18)) * μ ^ 2 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ w₂ ∈ R, ((C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ) * (K4 * Cm * (2 * Cm)) := by
          refine Finset.sum_le_sum fun w₂ hw₂ => ?_
          calc ∑ w₁ ∈ R, PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂) (K4 * C.ν0 w₁ * e w₂)
              ≤ ∑ w₁ ∈ R, PolyCtx.iv (w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂)
                  (K4 * Cm * (2 * Cm)) := by
                refine Finset.sum_le_sum fun w₁ hw₁ => ?_
                by_cases h : w₁ ∈ C.P.adjPartners C.g₀ C.g₁ q₀ w₂
                · rw [PolyCtx.iv_of h, PolyCtx.iv_of h]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hνmax w₁ hw₁) hK4)
                    (hemax w₂ hw₂) (he0 w₂) (mul_nonneg hK4 hCm)
                · unfold PolyCtx.iv; rw [ite_eq_right h, ite_eq_right h]
            _ = ((R ∩ C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ) * (K4 * Cm * (2 * Cm)) :=
                PolyCtx.sum_iv_mem _ _ _
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      _ = (∑ w₂ ∈ R, ((C.P.adjPartners C.g₀ C.g₁ q₀ w₂).card : ℝ)) * (K4 * Cm * (2 * Cm)) := by
          rw [Finset.sum_mul]
      _ ≤ (L13 C.P.N (-0.18) * (R.card : ℝ) ^ 2) * (K4 * Cm * (2 * Cm)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := mul_sq_mul_two_div_sq_eq hRpos.ne'
  -- variance bound
  set K := K4 * K5 ^ 2 * L13 C.P.N (-0.18) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hK4 (sq_nonneg _)) (exp_pos _).le
  have hsumB : ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ ≤ (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 := by
    simp only [hB, Finset.sum_add_distrib]
    linarith only [s0, s1, s2]
  have hE2 : C.E0 U (fun c => C.Zroot q₀ c ^ 2) ≤ ∑ w₁ ∈ R, ∑ w₂ ∈ R, B w₁ w₂ := by
    rw [hZ2]
    exact Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpair w₁ hw₁ w₂ hw₂
  set V := 32 * x * μ ^ 2 + 2 * μ + 2 * K * μ ^ 2 with hV
  have hvar : C.E0 U (fun c => C.Zroot q₀ c ^ 2) - m ^ 2 ≤ V := by
    have h1 : 8 * x * m ^ 2 ≤ 32 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 8 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith only [h]
    have e1 : (1 + 8 * x) * m ^ 2 + m + 2 * K * μ ^ 2 - m ^ 2 =
        8 * x * m ^ 2 + m + 2 * K * μ ^ 2 := by ring
    linarith only [hE2, hsumB, e1, h1, hV, hm_up]
  have hV0 : 0 ≤ V := by
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0) (sq_nonneg μ)
    have h2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hx0) (sq_nonneg μ)
    linarith only [h1, h2, hμpos, hV]
  have hμ3 : 0 < μ / 3 := div_pos hμpos (by norm_num)
  have ht2 : (μ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hμ3.le ht 2
  have hinv : 1 / μ ≤ L13 C.P.N (-2.80) := by
    rw [div_le_iff₀ hμpos]
    have h1 : L13 C.P.N (-2.80) * L13 C.P.N 2.80 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    rw [← h1]; exact mul_le_mul_of_nonneg_left hμ (exp_pos _).le
  have hK14 : K = (log (C.P.N : ℝ)) ^ 14 * L13 C.P.N (-0.18) := by rw [hK]; ring
  calc _ ≤ V / t ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg t)
    _ ≤ V / (μ / 3) ^ 2 := div_le_div_of_nonneg_left hV0 (pow_pos hμ3 2) ht2
    _ = 288 * x + 18 * (1 / μ) + 18 * K := by
        rw [hV]; field_simp; ring
    _ ≤ 288 * x + 18 * L13 C.P.N (-2.80) + 36 * K := by linarith only [hinv, hK0]
    _ ≤ _ := by rw [hK14]; exact n2

end IntegerFactorization
