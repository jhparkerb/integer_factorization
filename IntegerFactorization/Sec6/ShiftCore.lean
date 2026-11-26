import IntegerFactorization.Sec4.Laplace
import IntegerFactorization.Params

/-!
# Shift argument of Lemma 4.6(2) (`paper.txt:3255–3260`, `3293–3311`, `3333–3336`)

Common core of `step_lead`, `step_deriv` and `root_bad_cross`: if a vector `v ∈ L̃_N`-direction
(`∑ vᵢ m_Nⁱ ≡ 0`) is such that the shifts `c ↦ c + u v`, `|u| ≤ U₀`, hit a predicate at most `K`
times for every `c`, then `P₀(pred | L̃_N ∩ B̃) ≤ e^{1/16}(K/(2U₀+1) + L_N(1/3,−5))`
(Lemma 4.2(2),(4)).
-/

namespace IntegerFactorization

open Real Polynomial

namespace PolyCtx

variable (C : PolyCtx)

/-- `δ ↦ ∑ δᵢ m_Nⁱ ∈ ℤ/N`, the homomorphism whose kernel is the lattice `L̃_N − L̃_N`. -/
noncomputable def latHom : C.Vec →+ ZMod C.N where
  toFun δ := ∑ i, (δ i : ZMod C.N) * (C.mN : ZMod C.N) ^ (i : ℕ)
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

theorem InLN_iff (c : C.Vec) : C.InLN c ↔ C.latHom c = (C.rN : ZMod C.N) := by
  unfold InLN latHom
  simp

/-- A base point of `L̃_N` (not in `B̃`). -/
def cstar : C.Vec := Pi.single 0 (C.rN : ℤ)

theorem latHom_cstar : C.latHom C.cstar = (C.rN : ZMod C.N) := by
  unfold latHom cstar
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single (0 : Fin (C.d + 1))]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

open Classical in
theorem LNBt_eq : C.LNBt = C.Bt.filter fun c => c - C.cstar ∈ C.latHom.ker := by
  unfold LNBt
  apply Finset.filter_congr
  intro c _
  rw [C.InLN_iff, AddMonoidHom.mem_ker, map_sub, C.latHom_cstar, sub_eq_zero]

open Classical in
open Classical in
theorem LNBt_eq' (inst : DecidablePred fun c : C.Vec => c - C.cstar ∈ C.latHom.ker) :
    @Finset.filter _ (fun c : C.Vec => c - C.cstar ∈ C.latHom.ker) inst C.Bt = C.LNBt := by
  ext c
  simp only [LNBt, Finset.mem_filter, InLN_iff, AddMonoidHom.mem_ker, map_sub, latHom_cstar,
    sub_eq_zero]

open Classical in
theorem LNBt_subset : C.LNBt ⊆ C.Bt := Finset.filter_subset _ _

theorem Z0_mono {U V : Finset C.Vec} (h : U ⊆ V) : C.Z0 U ≤ C.Z0 V :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun c _ _ => C.GLap_nonneg c

theorem Z0_nonneg (U : Finset C.Vec) : 0 ≤ C.Z0 U := Finset.sum_nonneg fun c _ => C.GLap_nonneg c

theorem E0_le_of_le {U : Finset C.Vec} (g : C.Vec → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ c ∈ U, g c ≤ K) : C.E0 U g ≤ K := by
  unfold E0
  rcases eq_or_lt_of_le (C.Z0_nonneg U) with hz | hz
  · rw [← hz, div_zero]; exact hK
  · rw [div_le_iff₀ hz]
    unfold Z0
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => by
      have := C.GLap_nonneg c
      nlinarith [h c hc]

theorem P0_eq_E0 (pred : C.Vec → Prop) [DecidablePred pred] :
    C.P0 C.LNBt (C.Bt.filter pred) = C.E0 C.LNBt (fun c => if pred c then 1 else 0) := by
  unfold P0 E0 Z0
  congr 1
  have : C.LNBt ∩ C.Bt.filter pred = C.LNBt.filter pred := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, C.LNBt_subset h1, h3⟩
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by by_cases h : pred c <;> simp [h]

theorem linf_zsmul_le (u : ℤ) (v : C.Vec) : C.linf (u • v) ≤ u.natAbs * C.linf v := by
  rw [linf_le_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (C.natAbs_le_linf v i)

end PolyCtx

/-- **Shift core** (Lemma 4.2(2),(4)): see the module docstring. -/
theorem shift_core : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (v : C.Vec) (U0 Δ : ℕ) (pred : C.Vec → Prop) [DecidablePred pred] (K : ℝ),
      C.latHom v = 0 → C.linf v * U0 ≤ Δ → 1 ≤ Δ → 8 * Δ ≤ P.W →
      ((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W ≤ 1 / 16 →
      (∀ c : C.Vec, (((Finset.Icc (-(U0 : ℤ)) U0).filter fun u => pred (c + u • v)).card : ℝ)
        ≤ K) →
      C.P0 C.LNBt (C.Bt.filter pred) ≤ exp (1 / 16) * (K / (2 * U0 + 1) + L13 P.N (-5)) := by
  classical
  refine (lemma_4_2_4.and lemma_4_2_2_tails).mono fun P _ ⟨h4, htails⟩ => ?_
  intro C hCP hHyp v U0 Δ pred _ K hv hlin hΔ1 hΔW hlip hcount
  subst hCP
  have hm : (0 : ℝ) < 2 * U0 + 1 := by positivity
  set m : ℝ := 2 * U0 + 1 with hmdef
  set ε : ℝ := L13 C.P.N (-5) with hε
  have hε0 : 0 ≤ ε := (exp_pos _).le
  -- the measure
  set μ : C.Vec →₀ ℝ :=
    ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, Finsupp.single (u • v) (1 / m) with hμ
  have hsumf : ∀ f : C.Vec → ℝ → ℝ, (∀ a, f a 0 = 0) → (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
      μ.sum f = ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, f (u • v) (1 / m) := by
    intro f h0 hadd
    rw [hμ, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun u _ => Finsupp.sum_single_index (h0 _)
  have hcard : (Finset.Icc (-(U0 : ℤ)) U0).card = 2 * U0 + 1 := by
    rw [Int.card_Icc]; omega
  have hmass : μ.sum (fun _ m => m) = 1 := by
    rw [hsumf _ (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_const, hcard, nsmul_eq_mul]
    have h1 : ((2 * U0 + 1 : ℕ) : ℝ) = m := by rw [hmdef]; push_cast; ring
    rw [h1]; field_simp
  have hnn : ∀ δ, 0 ≤ μ δ := by
    intro δ
    rw [hμ, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun u _ => by
      rw [Finsupp.single_apply]; split_ifs <;> positivity
  have hsupp : ∀ δ ∈ μ.support, δ ∈ C.latHom.ker ∧ C.linf δ ≤ Δ := by
    intro δ hδ
    have := Finsupp.support_finsetSum hδ
    rw [Finset.mem_biUnion] at this
    obtain ⟨u, hu, hδu⟩ := this
    have := Finsupp.support_single_subset hδu
    rw [Finset.mem_singleton] at this
    subst this
    refine ⟨?_, ?_⟩
    · rw [AddMonoidHom.mem_ker, map_zsmul, hv, smul_zero]
    · have hu' := Finset.mem_Icc.1 hu
      have h1 : u.natAbs ≤ U0 := by omega
      calc C.linf (u • v) ≤ u.natAbs * C.linf v := C.linf_zsmul_le u v
        _ ≤ U0 * C.linf v := Nat.mul_le_mul_right _ h1
        _ = C.linf v * U0 := mul_comm _ _
        _ ≤ Δ := hlin
  have hlip2 : ((C.P.d : ℝ) + 1) * C.P.Λ0 * Δ / C.P.W ≤ 1 / 2 := by linarith
  set Φ : C.Vec → ℝ := fun c => if pred c then 1 else 0 with hΦdef
  have hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [hΦdef]; split_ifs <;> simp
  have key := h4 C rfl hHyp C.cstar C.latHom.ker ε Δ μ
  dsimp only at key
  have tailMain : C.Z0 (C.LNBt.filter fun c => 8 * C.linf c > 5 * C.P.W) ≤ ε * C.Z0 C.LNBt := by
    have hsub : C.LNBt.filter (fun c => 8 * C.linf c > 5 * C.P.W) ⊆ C.LNBt :=
      Finset.filter_subset _ _
    rcases eq_or_lt_of_le (C.Z0_nonneg C.LNBt) with hz | hz
    · have := C.Z0_mono hsub
      rw [← hz] at this ⊢
      linarith
    · have h3 := (htails C rfl hHyp).2.2
      unfold PolyCtx.P0 at h3
      rw [div_le_iff₀ hz] at h3
      have : C.LNBt ∩ C.Bt.filter (fun c => 8 * C.linf c > 5 * C.P.W) =
          C.LNBt.filter (fun c => 8 * C.linf c > 5 * C.P.W) := by
        ext c
        simp only [Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, C.LNBt_subset h1, h3⟩
      rw [this] at h3
      exact h3
  obtain ⟨hlow, -⟩ := key hε0 (by rw [C.LNBt_eq']; convert tailMain using 2) hsupp hnn hmass hΔ1
    hΔW hlip2 Φ hΦ
  rw [C.LNBt_eq'] at hlow
  have hK0 : 0 ≤ K := le_trans (Nat.cast_nonneg _) (hcount 0)
  have hsumE : ∀ Ψ : ℤ → C.Vec → ℝ, ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, C.E0 C.LNBt (Ψ u) =
      C.E0 C.LNBt (fun c => ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, Ψ u c) := by
    intro Ψ
    unfold PolyCtx.E0
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  have hrhs : μ.sum (fun δ m => m * C.E0 C.LNBt (fun c => Φ (c + δ))) ≤ K / m := by
    rw [hsumf _ (fun _ => by simp) (fun _ _ _ => by ring)]
    beta_reduce
    rw [← Finset.mul_sum]
    have h2 := hsumE (fun u c => Φ (c + u • v))
    beta_reduce at h2
    rw [h2]
    have hle : C.E0 C.LNBt (fun c => ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, Φ (c + u • v)) ≤ K := by
      apply C.E0_le_of_le _ hK0
      intro c _
      simp only [hΦdef]
      rw [Finset.sum_boole]
      exact hcount c
    calc 1 / m * C.E0 C.LNBt (fun c => ∑ u ∈ Finset.Icc (-(U0 : ℤ)) U0, Φ (c + u • v))
        ≤ 1 / m * K := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = K / m := by ring
  rw [C.P0_eq_E0 pred]
  replace hlow := hlow.trans hrhs
  generalize hEdef : C.E0 C.LNBt Φ = E at hlow ⊢
  generalize he : ((C.P.d : ℝ) + 1) * C.P.Λ0 * Δ / C.P.W = e at hlow hlip
  have h1 : exp (-e) * E ≤ K / m + ε := by linarith
  have h2 : E ≤ exp e * (K / m + ε) := by
    calc E = exp e * (exp (-e) * E) := by rw [← mul_assoc, ← exp_add]; simp
      _ ≤ exp e * (K / m + ε) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  exact h2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hlip) (by positivity))

/-! ### Counting solutions of a linear congruence in a window -/

/-- At most `⌈(2U₀+1)/p⌉ ≤ (2U₀+1)/p + 1` of the `u ∈ [−U₀,U₀]` satisfy `p ∣ a + k u`
when `p ∤ k`. -/
theorem card_dvd_le (p : ℕ) (hp : p.Prime) (k a : ℤ) (hk : ¬ (p : ℤ) ∣ k) (U0 : ℕ) :
    (((Finset.Icc (-(U0 : ℤ)) U0).filter fun u => (p : ℤ) ∣ a + k * u).card : ℝ) ≤
      (2 * U0 + 1) / p + 1 := by
  classical
  set S := (Finset.Icc (-(U0 : ℤ)) U0).filter fun u => (p : ℤ) ∣ a + k * u with hS
  have hp0 : 0 < p := hp.pos
  have hinj : Set.InjOn (fun u : ℤ => (u + U0).toNat / p) S := by
    intro u hu u' hu' h
    simp only [hS, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hu hu'
    have hdiff : (p : ℤ) ∣ k * (u - u') := by
      have := dvd_sub hu.2 hu'.2
      convert this using 1; ring
    have hdu : (p : ℤ) ∣ u - u' := by
      rcases (Int.Prime.dvd_mul' hp hdiff) with h | h
      · exact absurd h hk
      · exact h
    set x := (u + U0).toNat
    set x' := (u' + U0).toNat
    have hx : (x : ℤ) = u + U0 := Int.toNat_of_nonneg (by omega)
    have hx' : (x' : ℤ) = u' + U0 := Int.toNat_of_nonneg (by omega)
    have hmod : x % p = x' % p := by
      have : x' ≡ x [MOD p] := (Nat.modEq_iff_dvd).2 (by
        have : (x : ℤ) - x' = u - u' := by rw [hx, hx']; ring
        rw [this]; exact hdu)
      exact this.symm
    have e1 := Nat.div_add_mod x p
    have e2 := Nat.div_add_mod x' p
    have : x = x' := by
      rw [← e1, ← e2]; simp only at h; rw [h, hmod]
    omega
  have hmaps : ∀ u ∈ S, (fun u : ℤ => (u + U0).toNat / p) u ∈ Finset.range (2 * U0 / p + 1) := by
    intro u hu
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hu
    simp only [Finset.mem_range]
    have : (u + U0).toNat ≤ 2 * U0 := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range] at hc
  have h1 : ((2 * U0 / p : ℕ) : ℝ) ≤ (2 * U0 : ℝ) / p := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * U0) (n := p); push_cast at this; exact this
  have h2 : (S.card : ℝ) ≤ ((2 * U0 / p + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at h2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have h3 : (2 * U0 : ℝ) / p ≤ (2 * U0 + 1) / p := by
    apply div_le_div_of_nonneg_right (by linarith) hp'.le
  linarith

/-! ### Parameter numerics for the shift: `U₀ = ⌊W/(32(d+1)Λ₀G)⌋ ≥ B` -/

/-- `U₀ = ⌊W/(32(d+1)Λ₀G)⌋` (`paper.txt:3293`). -/
def Params.shiftU0 (P : Params) : ℕ := P.W / (32 * (P.d + 1) * P.Λ0 * P.G)

theorem exp_nine_ge : (512 : ℝ) ≤ exp 9 := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have : exp 9 = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc (512 : ℝ) = 2 ^ 9 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 9

/-- `2/B ≤ L_N(1/3,−5)`, `B ≤ U₀`, and positivity of the pieces of `U₀`'s denominator. -/
theorem shift_numeric : EvParams fun P =>
    2 / (P.B : ℝ) ≤ L13 P.N (-5) ∧ P.B ≤ P.shiftU0 ∧ 1 ≤ P.G ∧ 1 ≤ P.Λ0 ∧ 1 ≤ P.B := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hG1, hG2, hG0⟩ := Params.G_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hΛ := abs_le.1 hP.Λ13h_near
  have hd := Params.d_near hP hL
  have hW := Params.W_ge hP hL
  set m := Lambda23 (P.N : ℝ) with hmdef
  set l3 := Lambda13 (P.N : ℝ) with hl3
  have hl3m : l3 ≤ m := by rw [e2]; nlinarith
  have hl3m6 : (10 : ℝ) ^ 6 * l3 ≤ m := by rw [e2]; nlinarith
  have hG : 1 ≤ P.G := by
    have : (0 : ℝ) < P.G := hG0
    exact_mod_cast this
  have hΛ0pos : 1 ≤ P.Λ0 := by
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    have : 0 < ⌈32 * P.Λ13h⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < 32 * (P.Λ13h : ℝ) := by linarith
      exact_mod_cast this)
    omega
  refine ⟨?_, ?_, hG, hΛ0pos, le_trans Nat.one_le_two_pow (Params.B_ge hP hL)⟩
  · -- 2/B ≤ L13(-5)
    unfold L13
    rw [div_le_iff₀ hB0]
    have : (P.B : ℝ) * exp (-5 * l3) = exp (-5 * l3 + log (P.B : ℝ)) := by
      rw [exp_add, exp_log hB0, mul_comm]
    have key : 2 ≤ (P.B : ℝ) * exp (-5 * l3) := by
      rw [this]
      have := add_one_le_exp (-5 * l3 + log (P.B : ℝ))
      linarith
    rw [mul_comm]; exact key
  · unfold Params.shiftU0
    have hD : 0 < 32 * (P.d + 1) * P.Λ0 * P.G := by positivity
    rw [Nat.le_div_iff_mul_le hD]
    have hdm : (P.d : ℝ) + 1 ≤ m := by
      have : Ups (P.N : ℝ) ≤ m / 10 ^ 4 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith [hd.2]
    have hΛm : (P.Λ0 : ℝ) ≤ m := by
      have h1 : ((⌈32 * P.Λ13h⌉₊ : ℕ) : ℝ) < 32 * (P.Λ13h : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 32 * P.Λ13h by
          have : (0 : ℝ) ≤ 32 * (P.Λ13h : ℝ) := by linarith
          exact_mod_cast this)
        exact_mod_cast this
      have h2 : (P.Λ0 : ℝ) = ((⌈32 * P.Λ13h⌉₊ : ℕ) : ℝ) := rfl
      rw [h2]
      nlinarith
    have hBe : (P.B : ℝ) ≤ exp (18 * l3 + 20) := by
      rw [← exp_log hB0]; exact exp_le_exp.2 hB2
    have hGe : (P.G : ℝ) ≤ exp (3 * m + 5) := by
      rw [← exp_log hG0]; exact exp_le_exp.2 hG2
    have hm4 : m ≤ 4 * exp (m / 4) := by linarith [add_one_le_exp (m / 4)]
    have hmm : m * m ≤ 16 * exp (m / 2) := by
      have : exp (m / 2) = exp (m / 4) * exp (m / 4) := by rw [← exp_add]; ring_nf
      rw [this]
      have h0 : 0 ≤ m := by linarith
      nlinarith [exp_pos (m / 4)]
    have hprod : (32 * ((P.d : ℝ) + 1) * P.Λ0 * P.G) * (P.B : ℝ) ≤ exp (18 * l3 + 34 + 7 / 2 * m) := by
      have hd0 : (0 : ℝ) ≤ (P.d : ℝ) + 1 := by positivity
      have hL0 : (0 : ℝ) ≤ P.Λ0 := by positivity
      have h1 : (32 * ((P.d : ℝ) + 1) * P.Λ0) ≤ 32 * (m * m) := by
        have := mul_le_mul hdm hΛm hL0 (by linarith)
        linarith
      have h2 : 32 * (m * m) ≤ exp 9 * exp (m / 2) := by
        have := exp_nine_ge
        nlinarith [exp_pos (m / 2)]
      have h3 : (32 * ((P.d : ℝ) + 1) * P.Λ0) ≤ exp 9 * exp (m / 2) := h1.trans h2
      have h4 : (32 * ((P.d : ℝ) + 1) * P.Λ0 * P.G) * (P.B : ℝ) ≤
          (exp 9 * exp (m / 2)) * exp (3 * m + 5) * exp (18 * l3 + 20) := by
        have hG0' : (0 : ℝ) ≤ P.G := by positivity
        have hB0' : (0 : ℝ) ≤ P.B := by positivity
        have hA0 : (0 : ℝ) ≤ 32 * ((P.d : ℝ) + 1) * P.Λ0 := by positivity
        exact mul_le_mul (mul_le_mul h3 hGe hG0' (by positivity)) hBe hB0' (by positivity)
      refine h4.trans (le_of_eq ?_)
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    have hexp : exp (18 * l3 + 34 + 7 / 2 * m) ≤ (P.W : ℝ) := by
      refine le_trans (exp_le_exp.2 ?_) hW
      linarith
    have : (((32 * (P.d + 1) * P.Λ0 * P.G) * P.B : ℕ) : ℝ) ≤ P.W := by
      push_cast; linarith
    rw [mul_comm]
    exact_mod_cast this

theorem exp_sixteenth_le : exp (1 / 16 : ℝ) ≤ 3 / 2 := by
  by_contra h
  push Not at h
  have h1 : (3 / 2 : ℝ) ^ 16 < exp (1 / 16) ^ 16 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have h2 : exp (1 / 16 : ℝ) ^ 16 = exp 1 := by rw [← exp_nat_mul]; norm_num
  rw [h2] at h1
  have := exp_one_lt_d9
  norm_num at h1 this
  linarith

/-- **Shift probability bound**: for `v` in the kernel of `latHom` with `‖v‖_∞ ≤ 2G`, if for every
`c` at most `(2U₀+1)/p + 1` of the shifts `c + u v`, `|u| ≤ U₀ := P.shiftU0`, satisfy `pred`, with
a prime-like modulus `p > B`, then `P₀(pred | L̃_N ∩ B̃) ≤ 3 L_N(1/3,−5)`
(`e^{1/16}(2/B + L_N(1/3,−5)) ≤ 3L_N(1/3,−5)`). -/
theorem shift_prob : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (v : C.Vec) (pred : C.Vec → Prop) [DecidablePred pred] (p : ℕ),
      C.latHom v = 0 → C.linf v ≤ 2 * P.G → P.B < p →
      (∀ c : C.Vec, (((Finset.Icc (-(P.shiftU0 : ℤ)) P.shiftU0).filter
          fun u => pred (c + u • v)).card : ℝ) ≤ (2 * P.shiftU0 + 1) / p + 1) →
      C.P0 C.LNBt (C.Bt.filter pred) ≤ 3 * L13 P.N (-5) := by
  refine (shift_core.and shift_numeric).mono fun P _ ⟨hcore, hB2, hBU, hG, hΛ, hB1⟩ => ?_
  intro C hCP hHyp v pred _ p hv hvG hBp hcount
  set U0 := P.shiftU0 with hU0
  have hU0D : U0 * (32 * (P.d + 1) * P.Λ0 * P.G) ≤ P.W := Nat.div_mul_le_self _ _
  have hU1 : 1 ≤ U0 := le_trans hB1 hBU
  have hx : 16 * (P.G * U0) ≤ 32 * ((P.d + 1) * P.Λ0) * (P.G * U0) :=
    Nat.mul_le_mul_right _ (by
      have : 1 ≤ (P.d + 1) * P.Λ0 := Nat.mul_pos (by omega) hΛ
      omega)
  have hxW : 32 * ((P.d + 1) * P.Λ0) * (P.G * U0) ≤ P.W := by
    refine le_trans (le_of_eq ?_) hU0D; ring
  have hΔ1 : 1 ≤ 2 * P.G * U0 := by
    have : 1 ≤ P.G * U0 := Nat.mul_pos (by omega) (by omega)
    rw [show 2 * P.G * U0 = 2 * (P.G * U0) by ring]
    omega
  have h := hcore C hCP hHyp v U0 (2 * P.G * U0) pred ((2 * U0 + 1) / p + 1) hv
    (le_trans (Nat.mul_le_mul_right _ hvG) le_rfl) hΔ1 (by nlinarith) (by
      have hW0 : (0 : ℝ) < P.W := by
        have : 0 < P.W := by nlinarith
        exact_mod_cast this
      rw [div_le_iff₀ hW0]
      have : (32 * ((P.d + 1) * P.Λ0) * (P.G * U0) : ℕ) ≤ P.W := hxW
      have h2 : ((32 * ((P.d + 1) * P.Λ0) * (P.G * U0) : ℕ) : ℝ) ≤ P.W := by exact_mod_cast this
      push_cast at h2 ⊢
      nlinarith) hcount
  refine h.trans ?_
  have hε : 0 ≤ L13 P.N (-5) := (exp_pos _).le
  have hBr : (1 : ℝ) ≤ P.B := by exact_mod_cast hB1
  have hBp' : (P.B : ℝ) < p := by exact_mod_cast hBp
  have hBU' : (P.B : ℝ) ≤ U0 := by exact_mod_cast hBU
  have hp0 : (0 : ℝ) < p := by linarith
  have hm : (0 : ℝ) < 2 * U0 + 1 := by positivity
  have hK : ((2 * (U0 : ℝ) + 1) / p + 1) / (2 * U0 + 1) ≤ 2 / P.B := by
    have e : ((2 * (U0 : ℝ) + 1) / p + 1) / (2 * U0 + 1) = 1 / p + 1 / (2 * U0 + 1) := by
      field_simp
    rw [e]
    have h1 : 1 / (p : ℝ) ≤ 1 / P.B := one_div_le_one_div_of_le (by linarith) hBp'.le
    have h2 : 1 / (2 * (U0 : ℝ) + 1) ≤ 1 / P.B :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    calc _ ≤ 1 / (P.B : ℝ) + 1 / P.B := add_le_add h1 h2
      _ = 2 / P.B := by ring
  have h32 := exp_sixteenth_le
  calc exp (1 / 16) * (((2 * (U0 : ℝ) + 1) / p + 1) / (2 * U0 + 1) + L13 P.N (-5))
      ≤ exp (1 / 16) * (2 * L13 P.N (-5)) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ ≤ 3 / 2 * (2 * L13 P.N (-5)) := mul_le_mul_of_nonneg_right h32 (by linarith)
    _ = 3 * L13 P.N (-5) := by ring

/-- `2 Y₂ < Q₀`: every `q₀ ∈ (Q₀/2, Q₀]` exceeds the child cap `Y₂`. -/
theorem two_Y2_lt_Q0 : EvParams fun P => 2 * P.Y 2 < P.Q0 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  have hJ := Params.four_le_J hP hL
  obtain ⟨hy0, -, hy2⟩ := Params.Y_log hP hL (j := 2) (by omega)
  have hQ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨hq1, -, -, -⟩ := Params.crude hP hL
  obtain ⟨hq160, -⟩ := Params.Q0_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hUl : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) := by nlinarith
  have hQ0 : (0 : ℝ) < P.Q0 := by linarith
  have h2 : (0 : ℝ) < 2 * P.Y 2 := by positivity
  have hlog : log (2 * (P.Y 2 : ℝ)) < log (P.Q0 : ℝ) := by
    rw [log_mul (by norm_num) hy0.ne']
    have := log_two_lt_d9
    nlinarith
  have := (log_lt_log_iff h2 hQ0).1 hlog
  exact_mod_cast this

end IntegerFactorization
