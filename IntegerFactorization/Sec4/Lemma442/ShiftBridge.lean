module

public import IntegerFactorization.Sec4.Lemma442.Skeleton

@[expose] public section

/-!
# Lemma 4.4(2), part 2: shift machinery, box shifts, parameter facts.
-/

namespace IntegerFactorization

open Real

/-! #### Shift machinery for the level-0 moments (Lemma 4.2(4); pattern of `shift_core`) -/

theorem PolyCtx.f_add_smul (C : PolyCtx) (c v : C.Vec) (u : ℤ) (a b : ℤ) :
    C.f (c + u • v) a b = C.f c a b + 3 * u * ∑ i, v i * a ^ (i : ℕ) * b ^ (C.d - i) := by
  unfold PolyCtx.f PolyCtx.coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

open Classical in
theorem PolyCtx.tail_core (C : PolyCtx) {U : Finset C.Vec} (hU : U ⊆ C.Bt) {ε : ℝ}
    (h : C.P0 U (C.Bt \ C.Bcore) ≤ ε) :
    C.Z0 (U.filter fun c => 8 * C.linf c > 5 * C.P.W) ≤ ε * C.Z0 U := by
  have hsub : U.filter (fun c => 8 * C.linf c > 5 * C.P.W) ⊆ U ∩ (C.Bt \ C.Bcore) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨hc.1, hU hc.1, ?_⟩
    unfold PolyCtx.Bcore
    rw [Finset.mem_filter]
    rintro ⟨-, h4⟩
    have := C.linf_le_l1 c
    have h5 := hc.2
    omega
  have h1 := C.Z0_mono hsub
  have h2 := C.Z0_mono (Finset.inter_subset_left : U ∩ (C.Bt \ C.Bcore) ⊆ U)
  rcases eq_or_lt_of_le (C.Z0_nonneg U) with hz | hz
  · rw [← hz] at h2 ⊢
    linarith
  · unfold PolyCtx.P0 at h
    rw [div_le_iff₀ hz] at h
    linarith

/-! #### Box shifts for the level-0 moments (Lemma 4.2(4); PDF pp. 36–38)

The paper does not shift along one line `c̃ + u v` (a window `T ≤ W/8` along one direction cannot
satisfy
the hypotheses of Lemma 3.5(4)(a), whose window must be `≈ z₀/L_N(1/3,−1/5)` with `z₀ ≈ M a^d`); it
shifts
by the random vector `δ(w)`, `w ∼ Unif([−W₀,W₀]^{n+1})`, so that `f(a)` moves by `m·S_n(w)`, and
Proposition 2.4 (`prop_2_4`, through `box_window`) turns the box average into window averages `R ≥
R_min`.
The shift lemma is applied under `P₀` (`lap = false`, no lattice condition on the shift), and
`P_Lap` is
reached by the transfer Lemma 4.2(3)(c) (PDF p. 38), exactly as in L4.4(1). -/

/-- The box average `E_v Φ(c + sh v)`, `v ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`. -/
noncomputable def PolyCtx.avgBox (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (Φ : C.Vec → ℝ) (c : C.Vec) : ℝ :=
  (∑ v ∈ boxZ n W₀, Φ (c + sh v)) / ((2 * (W₀ : ℝ) + 1) ^ (n + 1))

theorem PolyCtx.avgBox_nonneg (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    {Φ : C.Vec → ℝ} (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    0 ≤ C.avgBox n W₀ sh Φ c :=
  boxEf_nonneg n W₀ (F := fun v => Φ (c + sh v)) fun _v => (hΦ _).1

theorem PolyCtx.avgBox_le_one (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    {Φ : C.Vec → ℝ} (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    C.avgBox n W₀ sh Φ c ≤ 1 :=
  boxEf_le_one n W₀ (F := fun v => Φ (c + sh v)) fun _v => (hΦ _).2

/-- Admissible box shift: coordinates bounded by `Δ`, and `Δ` small enough for Lemma 4.2(4)
(`ε_lip ≤ e^{−31(ln ln N)²}`; paper: `e^{−32(ln ln N)²}`). -/
def PolyCtx.BoxOK (C : PolyCtx) (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec) : Prop :=
  (∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ Δ) ∧ 1 ≤ Δ ∧ 8 * Δ ≤ C.P.W ∧
    ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W ≤ exp (-31 * C.P.llN ^ 2)

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-- Geometry of a box shift: the hypotheses of Proposition 2.4 for `(a, b)` (the arguments of
`boxS`,
`S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`), the split point `R_min`, the admissibility `BoxOK`, and the errors
`η + ρ ≤ e^{−30(ln ln N)²}`, `η ≤ L_N(1/3, −5/2)` (PDF p. 36: `9n(n+1)a₁/W₀ ≤ L_N(2/3,−7)`,
`R_min = ⌊e^{−32(ln ln N)²} W₀ a₁ⁿ⌋`). -/
def PolyCtx.BoxGeom (C : PolyCtx) (n : ℕ) (a b : ℤ) (W₀ Rmin Δ : ℕ)
    (sh : (Fin (n + 1) → ℤ) → C.Vec) : Prop :=
  1 ≤ n ∧ a ≠ 0 ∧ b ≠ 0 ∧ Int.gcd a b = 1 ∧ 4 * (n : ℤ) * max |a| |b| ≤ W₀ ∧
    1 ≤ Rmin ∧ Rmin ≤ boxRn₀ n a b W₀ ∧ C.BoxOK n W₀ Δ sh ∧
    boxEta n a b W₀ + boxRho n a b W₀ Rmin ≤ exp (-30 * C.P.llN ^ 2) ∧
    boxEta n a b W₀ ≤ L13 C.P.N (-5 / 2)

/-- **Shift lemma, box version** (Lemma 4.2(4) for `μ` = the image of the uniform law on the box;
`P₀ = P₀(· | B̃)`, so no lattice condition on the shifts). -/
theorem E0_Bt_avgBox_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec),
      (∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ Δ) → 1 ≤ Δ → 8 * Δ ≤ P.W →
      ((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        exp (-(((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W)) * C.E0 C.Bt Φ - L13 P.N (-5 / 2) ≤
          C.E0 C.Bt (C.avgBox n W₀ sh Φ) ∧
        C.E0 C.Bt (C.avgBox n W₀ sh Φ) ≤
          exp (((P.d : ℝ) + 1) * P.Λ0 * (Δ : ℝ) / P.W) * C.E0 C.Bt Φ + L13 P.N (-5 / 2) := by
  classical
  refine (lemma_4_2_4.and P0_PLap_tails_le).mono fun P _ ⟨h4, htails⟩ => ?_
  intro C hCP hHyp n W₀ Δ sh hlin hΔ1 hΔW hlip Φ hΦ
  subst hCP
  have hK0 : (0 : ℝ) < (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by positivity
  have hKne : (2 * (W₀ : ℝ) + 1) ^ (n + 1) ≠ 0 := hK0.ne'
  set ε : ℝ := L13 C.P.N (-5 / 2) with hε
  have hε0 : 0 ≤ ε := (exp_pos _).le
  -- the measure
  set μ : C.Vec →₀ ℝ :=
    ∑ v ∈ boxZ n W₀, Finsupp.single (sh v) (1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1)) with hμ
  have hsumf : ∀ f : C.Vec → ℝ → ℝ, (∀ a, f a 0 = 0) →
      (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
      μ.sum f = ∑ v ∈ boxZ n W₀, f (sh v) (1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    intro f h0 hadd
    rw [hμ, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun v _ => Finsupp.sum_single_index (h0 _)
  have hcardR : ((boxZ n W₀).card : ℝ) = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
    simp [card_boxZ]
  have hmass : μ.sum (fun _ m => m) = 1 := by
    rw [hsumf _ (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_const, nsmul_eq_mul, hcardR]
    exact mul_one_div_cancel hKne
  have hnn : ∀ δ, 0 ≤ μ δ := by
    intro δ
    rw [hμ, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun v _ => by
      rw [Finsupp.single_apply]; split_ifs <;> positivity
  have hsupp : ∀ δ ∈ μ.support, δ ∈ (⊤ : AddSubgroup C.Vec) ∧ C.linf δ ≤ Δ := by
    intro δ hδ
    have := Finsupp.support_finsetSum hδ
    rw [Finset.mem_biUnion] at this
    obtain ⟨v, hv, hδv⟩ := this
    have := Finsupp.support_single_subset hδv
    rw [Finset.mem_singleton] at this
    subst this
    exact ⟨AddSubgroup.mem_top _, hlin v hv⟩
  have hUBt : ∀ inst : DecidablePred (fun c : C.Vec => c - 0 ∈ (⊤ : AddSubgroup C.Vec)),
      @Finset.filter _ (fun c : C.Vec => c - 0 ∈ (⊤ : AddSubgroup C.Vec)) inst C.Bt = C.Bt := by
    intro inst; ext c; simp
  have key := h4 C rfl hHyp 0 ⊤ ε Δ μ
  dsimp only at key
  obtain ⟨hlow, hup⟩ := key hε0
    (by rw [hUBt]; convert C.tail_core subset_rfl (htails C rfl hHyp).1 using 2)
    hsupp hnn hmass hΔ1 hΔW hlip Φ hΦ
  rw [hUBt] at hlow hup
  have hsumE : ∀ Ψ : (Fin (n + 1) → ℤ) → C.Vec → ℝ,
      ∑ v ∈ boxZ n W₀, C.E0 C.Bt (Ψ v) = C.E0 C.Bt (fun c => ∑ v ∈ boxZ n W₀, Ψ v c) :=
    fun Ψ => (C.E0_sum (boxZ n W₀) C.Bt Ψ).symm
  have hEA : μ.sum (fun δ m => m * C.E0 C.Bt (fun c => Φ (c + δ))) =
      C.E0 C.Bt (C.avgBox n W₀ sh Φ) := by
    rw [hsumf _ (fun _ => by simp) (fun _ _ _ => by ring)]
    rw [← Finset.mul_sum]
    have h2 := hsumE (fun v c => Φ (c + sh v))
    beta_reduce at h2
    rw [h2]
    have hfun : C.avgBox n W₀ sh Φ =
        fun c => 1 / (2 * (W₀ : ℝ) + 1) ^ (n + 1) * ∑ v ∈ boxZ n W₀, Φ (c + sh v) := by
      funext c
      unfold PolyCtx.avgBox
      ring
    rw [hfun, C.E0_const_mul]
  rw [hEA] at hlow hup
  exact ⟨hlow, hup⟩

/-- The tail `P₀(· ∉ B̃_core)` under `P₀(· | B̃)`. -/
theorem P0_Bt_sdiff_Bcore_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.P0 C.Bt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) := by
  refine P0_PLap_tails_le.mono fun P _ h => ?_
  intro C hCP hHyp
  exact (h C hCP hHyp).1

/-- Shift upper bound under `P₀`: `E[Φ] ≤ (1 + 2e^{−31(ln ln N)²})(E[B] + 2L_N(1/3,−5/2))` whenever
the
box average of `Φ` is `≤ B` on the core. -/
theorem E0_Bt_le_of_avgBox_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec), C.BoxOK n W₀ Δ sh →
    ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) → ∀ B : C.Vec → ℝ, (∀ c, 0 ≤ B c) →
    (∀ c ∈ C.Bcore, C.avgBox n W₀ sh Φ c ≤ B c) →
      C.E0 C.Bt Φ ≤ (1 + 2 * exp (-31 * P.llN ^ 2)) *
        (C.E0 C.Bt B + 2 * L13 P.N (-5 / 2)) := by
  refine (E0_Bt_avgBox_bounds.and (P0_Bt_sdiff_Bcore_le.and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨hgen, htail, hs1, hs2, -⟩ C hCP hHyp n W₀ Δ sh hok Φ hΦ B hB0 hAB
  subst hCP
  obtain ⟨hlin, hΔ1, h8, hlip⟩ := hok
  have hx31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg C.P.llN])
  have hhalf : exp (-31 * C.P.llN ^ 2) ≤ 1 / 2 := by linarith
  have h1 := (hgen C rfl hHyp n W₀ Δ sh hlin hΔ1 h8 (hlip.trans hhalf) Φ hΦ).1
  have h2 := C.E0_good_le C.Bcore subset_rfl (fun c _ hc => hAB c hc) (C.avgBox_le_one n W₀ sh hΦ)
      hB0
  have h3 := htail C rfl hHyp
  have he0 : 0 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W := by positivity
  have hexp := exp_le_one_add he0 hlip hhalf
  set e := ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W with he
  have hEB : 0 ≤ C.E0 C.Bt B := C.E0_nonneg fun c _ => hB0 c
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hX : exp (-e) * C.E0 C.Bt Φ ≤ C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2) := by
    linarith
  have hE : C.E0 C.Bt Φ = exp e * (exp (-e) * C.E0 C.Bt Φ) := by
    rw [← mul_assoc, ← exp_add]; simp
  calc C.E0 C.Bt Φ = exp e * (exp (-e) * C.E0 C.Bt Φ) := hE
    _ ≤ exp e * (C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2)) :=
        mul_le_mul_of_nonneg_left hX (exp_pos _).le
    _ ≤ (1 + 2 * exp (-31 * C.P.llN ^ 2)) * (C.E0 C.Bt B + 2 * L13 C.P.N (-5 / 2)) :=
        mul_le_mul_of_nonneg_right hexp (by linarith)

/-- Shift lower bound under `P₀`: `E[Φ] ≥ (1 − e^{−31(ln ln N)²})(k(1−ε) − ε)` whenever the box
average
of `Φ` is `≥ k ≥ 0` on the core. -/
theorem le_E0_Bt_of_le_avgBox : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (n W₀ Δ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec), C.BoxOK n W₀ Δ sh →
    ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) → ∀ k : ℝ, 0 ≤ k →
    (∀ c ∈ C.Bcore, k ≤ C.avgBox n W₀ sh Φ c) →
      (1 - exp (-31 * P.llN ^ 2)) * (k * (1 - L13 P.N (-5 / 2)) - L13 P.N (-5 / 2)) ≤
        C.E0 C.Bt Φ := by
  refine (E0_Bt_avgBox_bounds.and (P0_Bt_sdiff_Bcore_le.and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨hgen, htail, hs1, hs2, -⟩ C hCP hHyp n W₀ Δ sh hok Φ hΦ k hk hAk
  subst hCP
  obtain ⟨hlin, hΔ1, h8, hlip⟩ := hok
  have hx31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg C.P.llN])
  have hhalf : exp (-31 * C.P.llN ^ 2) ≤ 1 / 2 := by linarith
  have h1 := (hgen C rfl hHyp n W₀ Δ sh hlin hΔ1 h8 (hlip.trans hhalf) Φ hΦ).2
  have h2 := C.E0_good_ge C.Bcore subset_rfl C.Z0_Bt_pos.ne' (C.avgBox_nonneg n W₀ sh hΦ)
    (fun c _ hc => hAk c hc)
  have h3 := htail C rfl hHyp
  have he0 : 0 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W := by positivity
  set e := ((C.P.d : ℝ) + 1) * C.P.Λ0 * (Δ : ℝ) / C.P.W with he
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hEΦ : 0 ≤ C.E0 C.Bt Φ := C.E0_nonneg fun c _ => (hΦ c).1
  have hY : k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) ≤
      exp e * C.E0 C.Bt Φ := by
    nlinarith [mul_nonneg hk (sub_nonneg.2 h3)]
  have hlow : 1 - e ≤ exp (-e) := by linarith [add_one_le_exp (-e)]
  have hE : C.E0 C.Bt Φ = exp (-e) * (exp e * C.E0 C.Bt Φ) := by
    rw [← mul_assoc, ← exp_add]; simp
  by_cases hneg : k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) < 0
  · have : 0 ≤ 1 - exp (-31 * C.P.llN ^ 2) := by linarith
    nlinarith [mul_nonneg this (neg_nonneg.2 hneg.le)]
  · push Not at hneg
    calc (1 - exp (-31 * C.P.llN ^ 2)) * (k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2))
        ≤ exp (-e) * (k * (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hneg
      _ ≤ exp (-e) * (exp e * C.E0 C.Bt Φ) :=
          mul_le_mul_of_nonneg_left hY (exp_pos _).le
      _ = C.E0 C.Bt Φ := hE.symm

/-! #### Evaluation of the box averages -/

theorem PolyCtx.f_add (C : PolyCtx) (c v : C.Vec) (a b : ℤ) :
    C.f (c + v) a b = C.f c a b + 3 * ∑ i, v i * a ^ (i : ℕ) * b ^ (C.d - i) := by
  have h := C.f_add_smul c v 1 a b
  simpa using h

/-- `(wt y u n : ℝ) ∈ [0,1]` for the tuned parameters at a root. -/
theorem PolyCtx.wt0_mem (C : PolyCtx) {q₀ : ℕ} {w : ℤ × ℤ} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁)
    (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (n : ℤ) :
    (wt (C.tuned0 w).2 (C.tuned0 w).1 n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hadm, -, -, -, -⟩ := C.root_point hP hL hq hw
  obtain ⟨-, h2, h10, -⟩ := Params.Admissible.facts hP hL hadm
  have hy : 2 ^ 100 ≤ (C.tuned0 w).2 := by exact_mod_cast h2
  have hu : 10 ≤ (C.tuned0 w).1 := by exact_mod_cast h10
  exact ⟨by exact_mod_cast wt_nonneg _ _ n, by exact_mod_cast wt_le_one hy hu n⟩

theorem PolyCtx.avgBox_X0a (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w.1 w.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w.1 (-w.2) v) :
    C.avgBox n W₀ sh (C.X0a w) c =
      boxEf n W₀ (fun v => (wt (C.tuned0 w).2 (C.tuned0 w).1
        ((z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v) : ℝ)) := by
  unfold PolyCtx.avgBox boxEf
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf : C.f (c + sh v) w.1 w.2 = (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  unfold PolyCtx.X0a
  rw [hf]

theorem PolyCtx.avgBox_pair (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w₁ w₂ : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w₁.1 w₁.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w₁.1 ^ (i : ℕ) * w₁.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w₁.1 (-w₁.2) v)
    (hS2 : ∀ v ∈ boxZ n W₀, ∑ i, sh v i * w₂.1 ^ (i : ℕ) * w₂.2 ^ (C.d - i) = 0) :
    C.avgBox n W₀ sh (fun c => C.X0a w₁ c * C.X0a w₂ c) c =
      C.X0a w₂ c * boxEf n W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + (m : ℤ) * boxS n w₁.1 (-w₁.2) v) : ℝ)) := by
  unfold PolyCtx.avgBox boxEf
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf1 : C.f (c + sh v) w₁.1 w₁.2 = (z0 : ℤ) + (m : ℤ) * boxS n w₁.1 (-w₁.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  have hf2 : C.f (c + sh v) w₂.1 w₂.2 = C.f c w₂.1 w₂.2 := by
    rw [C.f_add, hS2 v hv]; simp
  beta_reduce
  unfold PolyCtx.X0a
  rw [hf1, hf2]
  ring

open Classical in
theorem PolyCtx.avgBox_esk (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w : ℤ × ℤ) (m z0 : ℕ) (c : C.Vec) (hz0 : (z0 : ℤ) = C.f c w.1 w.2)
    (hS : ∀ v ∈ boxZ n W₀, 3 * ∑ i, sh v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - i) =
      (m : ℤ) * boxS n w.1 (-w.2) v) :
    C.avgBox n W₀ sh (fun c => if C.Esk0 w c then C.X0a w c else 0) c =
      boxEf n W₀ (fun v =>
        (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v then
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v) : ℝ)
         else 0)) := by
  unfold PolyCtx.avgBox boxEf
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hf : C.f (c + sh v) w.1 w.2 = (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v := by
    rw [C.f_add, ← hz0, hS v hv]
  beta_reduce
  by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
      (p : ℤ) ∣ (z0 : ℤ) + (m : ℤ) * boxS n w.1 (-w.2) v
  · have h' : C.Esk0 w (c + sh v) := by unfold PolyCtx.Esk0; rw [hf]; exact h
    rw [ite_eq_left h, ite_eq_left h']
    unfold PolyCtx.X0a
    rw [hf]
  · have h' : ¬ C.Esk0 w (c + sh v) := by unfold PolyCtx.Esk0; rw [hf]; exact h
    rw [ite_eq_right h, ite_eq_right h']

/-! #### Shift directions: `sh = id` (first moment, `E_sk`) and `(βX − αY)·Q` (pairs) -/

/-- Extension by zero of `q : Fin (n+1) → ℤ` to `ℕ`. -/
def extq {n : ℕ} (q : Fin (n + 1) → ℤ) (j : ℕ) : ℤ := if h : j < n + 1 then q ⟨j, h⟩ else 0

/-- The coefficient vector of `(βX − αY)·∑ⱼ qⱼ Xʲ Y^{n−j}` (`d = n + 1`): `β q_{i−1} − α qᵢ`. -/
def PolyCtx.dirVec (C : PolyCtx) (n : ℕ) (α β : ℤ) (q : Fin (n + 1) → ℤ) : C.Vec :=
  fun i => (if 1 ≤ (i : ℕ) then β * extq q ((i : ℕ) - 1) else 0) -
    (if (i : ℕ) < n + 1 then α * extq q (i : ℕ) else 0)

theorem PolyCtx.dirVec_eval (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (α β : ℤ)
    (q : Fin (n + 1) → ℤ) (x y : ℤ) :
    ∑ i : Fin (C.d + 1), C.dirVec n α β q i * x ^ (i : ℕ) * y ^ (C.d - (i : ℕ)) =
      (β * x - α * y) * ∑ j : Fin (n + 1), q j * (x ^ (j : ℕ) * y ^ (n - (j : ℕ))) := by
  have h1 : ∑ i : Fin (C.d + 1), C.dirVec n α β q i * x ^ (i : ℕ) * y ^ (C.d - (i : ℕ)) =
      ∑ i ∈ Finset.range (C.d + 1),
        ((if 1 ≤ i then β * extq q (i - 1) else 0) - (if i < n + 1 then α * extq q i else 0)) *
          x ^ i * y ^ (C.d - i) :=
    Fin.sum_univ_eq_sum_range (fun i => ((if 1 ≤ i then β * extq q (i - 1) else 0) -
      (if i < n + 1 then α * extq q i else 0)) * x ^ i * y ^ (C.d - i)) (C.d + 1)
  have h2 : ∑ j : Fin (n + 1), q j * (x ^ (j : ℕ) * y ^ (n - (j : ℕ))) =
      ∑ j ∈ Finset.range (n + 1), extq q j * x ^ j * y ^ (n - j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => extq q j * x ^ j * y ^ (n - j)) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : extq q (j : ℕ) = q j := by simp [extq, j.2]
    rw [this]; ring
  rw [h1, h2, hd]
  exact dirF_sum n α β (extq q) x y

/-- The sign `σ ∈ {±1}` with `σ (b₂a₁ − a₂b₁) ≥ 0`. -/
def pairSign (w₁ w₂ : ℤ × ℤ) : ℤ := if 0 ≤ w₂.2 * w₁.1 - w₂.1 * w₁.2 then 1 else -1

/-- `m_AP = 3|b₂a₁ − a₂b₁|` (PDF p. 37). -/
def pairM (w₁ w₂ : ℤ × ℤ) : ℕ := 3 * (w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs

theorem pairSign_mul (w₁ w₂ : ℤ × ℤ) :
    pairSign w₁ w₂ * (w₂.2 * w₁.1 - w₂.1 * w₁.2) = ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by
  unfold pairSign
  generalize w₂.2 * w₁.1 - w₂.1 * w₁.2 = d
  split_ifs with h <;> omega

theorem pairM_cast (w₁ w₂ : ℤ × ℤ) :
    ((pairM w₁ w₂ : ℕ) : ℤ) = 3 * (pairSign w₁ w₂ * (w₂.2 * w₁.1 - w₂.1 * w₁.2)) := by
  rw [pairSign_mul]
  unfold pairM
  norm_cast

/-- The pair shift `v ↦ σ(b₂X − a₂Y)·Q_v` (fixes `f(a₂)`, moves `f(a₁)` by `m_AP·S_{d−1}(v)`). -/
def PolyCtx.pairSh (C : PolyCtx) (w₁ w₂ : ℤ × ℤ) (n : ℕ) : (Fin (n + 1) → ℤ) → C.Vec :=
  fun q => C.dirVec n (pairSign w₁ w₂ * w₂.1) (pairSign w₁ w₂ * w₂.2) q

theorem PolyCtx.pairSh_S1 (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (w₁ w₂ : ℤ × ℤ)
    (q : Fin (n + 1) → ℤ) :
    3 * ∑ i, C.pairSh w₁ w₂ n q i * w₁.1 ^ (i : ℕ) * w₁.2 ^ (C.d - (i : ℕ)) =
      ((pairM w₁ w₂ : ℕ) : ℤ) * boxS n w₁.1 (-w₁.2) q := by
  unfold PolyCtx.pairSh
  rw [C.dirVec_eval n hd, pairM_cast, boxS_neg]
  ring

theorem PolyCtx.pairSh_S2 (C : PolyCtx) (n : ℕ) (hd : C.d = n + 1) (w₁ w₂ : ℤ × ℤ)
    (q : Fin (n + 1) → ℤ) :
    ∑ i, C.pairSh w₁ w₂ n q i * w₂.1 ^ (i : ℕ) * w₂.2 ^ (C.d - (i : ℕ)) = 0 := by
  unfold PolyCtx.pairSh
  rw [C.dirVec_eval n hd]
  ring

/-- Identity shift, first-moment hypothesis: `3∑ vᵢ aⁱ b^{d−i} = 3·S_d(v)`. -/
theorem PolyCtx.id_S1 (C : PolyCtx) (w : ℤ × ℤ) (v : Fin (C.d + 1) → ℤ) :
    3 * ∑ i, (fun v : Fin (C.d + 1) → ℤ => v) v i * w.1 ^ (i : ℕ) * w.2 ^ (C.d - (i : ℕ)) =
      ((3 : ℕ) : ℤ) * boxS C.d w.1 (-w.2) v := by
  rw [boxS_neg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring


/-! #### Elementary real-analysis helpers for the box parameters -/

/-- `e^{−c ℓ²} ≤ 10⁻⁴` for `c ≥ 1`, `ℓ ≥ 105`. -/
theorem exp_neg_mul_sq_le_inv_10000 {c ℓ : ℝ} (hc : 1 ≤ c) (hℓ : 105 ≤ ℓ) :
    exp (-c * ℓ ^ 2) ≤ 1 / 10000 := by
  have h1 : exp (-c * ℓ ^ 2) ≤ exp (-ℓ ^ 2) :=
    exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ℓ)])
  have h3 : (10000 : ℝ) ≤ exp (ℓ ^ 2) := by
    have := add_one_le_exp (ℓ ^ 2); nlinarith
  calc exp (-c * ℓ ^ 2) ≤ exp (-ℓ ^ 2) := h1
    _ = (exp (ℓ ^ 2))⁻¹ := exp_neg _
    _ ≤ 1 / 10000 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3

/-- `x² ≤ e^{x/m}` for `x ≥ 8m²`. -/
theorem sq_le_exp_div {m x : ℝ} (hm : 0 < m) (hx : 8 * m ^ 2 ≤ x) :
    x ^ 2 ≤ exp (x / m) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / (2 * m) := ⟨_, rfl⟩
  have h4 : x = 2 * m * y := by rw [hy]; field_simp
  have hy0 : 0 ≤ y := by
    rw [hy]; exact div_nonneg (by nlinarith only [hx, sq_nonneg m]) (by linarith only [hm])
  have h1 : y ^ 2 / 2 ≤ exp y := by nlinarith only [quadratic_le_exp_of_nonneg hy0, hy0]
  have h2 : (y ^ 2 / 2) * (y ^ 2 / 2) ≤ exp y * exp y :=
    mul_le_mul h1 h1 (by positivity) (exp_pos y).le
  have h3 : exp (x / m) = exp y * exp y := by
    rw [← exp_add]; congr 1; rw [hy]; field_simp; ring
  have h6 : 4 * m ≤ y := by nlinarith only [hx, h4, hm]
  have h5 : 16 * m ^ 2 ≤ y ^ 2 := by nlinarith only [h6, hm]
  rw [h3, h4]
  nlinarith only [h2, mul_nonneg (sq_nonneg y) (sub_nonneg.2 h5)]

theorem sq_le_exp_div_20 {x : ℝ} (hx : (10 : ℝ) ^ 4 ≤ x) : x ^ 2 ≤ exp (x / 20) :=
  sq_le_exp_div (by norm_num) (by norm_num at hx ⊢; linarith)

/-- `∑_{i ≤ n} aⁱ β^{n−i} ≤ (3/2) aⁿ` when `3β ≤ a`. -/
theorem sum_pow_mul_pow_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (h3 : 3 * β ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a ^ i * β ^ (n - i) ≤ 3 / 2 * a ^ n := by
  induction n with
  | zero => norm_num [Finset.sum_range_one]
  | succ k ih =>
    have e : ∑ i ∈ Finset.range (k + 1 + 1), a ^ i * β ^ (k + 1 - i) =
        a ^ (k + 1) + β * ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k - i) := by
      have h1 : ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k + 1 - i) =
          β * ∑ i ∈ Finset.range (k + 1), a ^ i * β ^ (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h2 : k + 1 - i = (k - i) + 1 := by omega
        rw [h2, pow_succ]; ring
      rw [Finset.sum_range_succ (fun i => a ^ i * β ^ (k + 1 - i)) (k + 1), h1, Nat.sub_self,
        pow_zero, mul_one]
      ring
    rw [e]
    have hpow : 0 ≤ a ^ k := pow_nonneg ha k
    have hp : a ^ (k + 1) = a * a ^ k := by ring
    have h4 := mul_le_mul_of_nonneg_left ih hβ
    have h5 := mul_le_mul_of_nonneg_right h3 hpow
    nlinarith

/-- `|log x − log D| ≤ 2ε` if `|x − D| ≤ εD`, `ε ≤ 1/2`. -/
theorem abs_log_sub_log_le_of_abs_sub_le {x D ε : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (h : |x - D| ≤ ε * D) : |log x - log D| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hεD : 0 ≤ ε * D := mul_nonneg hε0 hD.le
  have hx : 0 < x := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) hD.le]
  have hup : log x ≤ log D + ε := by
    have hx' : x ≤ D * (1 + ε) := by linarith
    calc log x ≤ log (D * (1 + ε)) := log_le_log hx hx'
      _ = log D + log (1 + ε) := log_mul hD.ne' (by linarith : (0 : ℝ) < 1 + ε).ne'
      _ ≤ log D + ε := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
        linarith
  have hlo : log D - 2 * ε ≤ log x := by
    have h1e : (0 : ℝ) < 1 - ε := by linarith
    have hq : (1 - ε) * D ≤ x := by linarith
    have hinv : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
      rw [inv_eq_one_div, div_le_iff₀ h1e]
      nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
    have hl1 := one_sub_inv_le_log_of_pos h1e
    calc log D - 2 * ε ≤ log D + log (1 - ε) := by linarith
      _ = log ((1 - ε) * D) := by rw [log_mul h1e.ne' hD.ne']; ring
      _ ≤ log x := log_le_log (mul_pos h1e hD) hq
  rw [abs_le]; constructor <;> linarith

/-- The window arithmetic for `m_AP = 3`: with `D = M aᵈ`, `|z₀ − D| ≤ εD`, `R ≤ εD/18`,
`D·Lm ≤ 3R`: `X₀·Lm ≤ H` and `H ≤ X₀·ε` for `H = 2·3·R`, `X₀ = z₀ − 3R`. -/
theorem ap_window_width_bounds_three {D ε Lm z0 R : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hLm : 0 ≤ Lm) (hz : |z0 - D| ≤ ε * D) (hR0 : 0 ≤ R) (hR : R ≤ ε * D / 18)
    (hRL : D * Lm ≤ 3 * R) :
    (z0 - 3 * R) * Lm ≤ 2 * 3 * R ∧ 2 * 3 * R ≤ (z0 - 3 * R) * ε := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  constructor
  · have h1 : z0 * Lm ≤ (D + ε * D) * Lm := mul_le_mul_of_nonneg_right (by linarith) hLm
    have h2 : (D + ε * D) * Lm = (1 + ε) * (D * Lm) := by ring
    have h3 : (1 + ε) * (D * Lm) ≤ (1 + ε) * (3 * R) :=
      mul_le_mul_of_nonneg_left hRL (by linarith)
    have h4 : ε * R ≤ 1 / 100 * R := mul_le_mul_of_nonneg_right hε hR0
    nlinarith [mul_nonneg hR0 hLm]
  · have h4 : D / 2 ≤ z0 - 3 * R := by
      nlinarith [mul_nonneg hε0 hD.le]
    have h5 : D / 2 * ε ≤ (z0 - 3 * R) * ε := mul_le_mul_of_nonneg_right h4 hε0
    have h6 : 18 * R ≤ ε * D := by linarith
    nlinarith

/-- `3 ≤ Q_AP(y, u)` for `log y ≥ 10`, `u ≥ 1`. -/
theorem three_le_QAP {y u : ℕ} (hy0 : (0 : ℝ) < y) (hy : (10 : ℝ) ≤ log (y : ℝ))
    (hu : 1 ≤ u) : 3 ≤ QAP y u := by
  unfold QAP x1
  apply Nat.le_floor
  have hA : ((y ^ u : ℕ) : ℝ) = (y : ℝ) ^ u := by push_cast; ring
  rw [hA, rpow_def_of_pos (pow_pos hy0 u), rpow_def_of_pos hy0, ← exp_add, log_pow]
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h2 : (2 : ℝ) ≤ (u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu') (by linarith : (0 : ℝ) ≤ log (y : ℝ))]
  have h3 := add_one_le_exp ((u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16))
  push_cast
  linarith

/-- No `f ∈ F_bad(y,u)` divides `m` when `m ≤ y^{3/5}`. -/
theorem Fbad_not_dvd_of_le_rpow {N : ℝ} {y u m : ℕ} (hm0 : 0 < m)
    (hy : (m : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 5)) :
    ∀ f ∈ Fbad N y u, ¬ f ∣ m := by
  classical
  intro f hf hdvd
  have h1 := (Finset.mem_filter.1 hf).1
  rw [Finset.mem_Ioc] at h1
  have h2 : m ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := Nat.le_floor hy
  have h3 := Nat.le_of_dvd hm0 hdvd
  omega

/-- `3 ≤ y^s` for every `s ≥ 3/10`, when `log y ≥ 10`. -/
theorem three_le_rpow_of_ten_le_log {y : ℕ} (hy0 : (0 : ℝ) < y) (hy : (10 : ℝ) ≤ log (y : ℝ))
    (s : ℝ)
    (hs : 3 / 10 ≤ s) : (3 : ℝ) ≤ (y : ℝ) ^ s := by
  rw [rpow_def_of_pos hy0]
  have := add_one_le_exp (log (y : ℝ) * s)
  nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hs)]


/-! #### Parameter facts: `K_ξ`, `M ≤ 36 e^{30(ℓ+1)²} W`, and the geometry of a root `a ∈ R_{q₀}` -/

namespace Params

/-- `K_ξ ≥ 4 e^{29 (ln ln N)²}`. -/
theorem Kξ_ge_four_exp {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    4 * exp (29 * (log (log (P.N : ℝ))) ^ 2) ≤ (P.Kξ : ℝ) := by
  have hw := (expWin_bounds hP.Kξ_win).1
  obtain ⟨hL2a, hL2b⟩ := abs_le.1 hP.L2h_near
  have hll := hL.loglog
  set ℓ := log (log (P.N : ℝ)) with hℓ
  have hL100 : ℓ - 1 ≤ (P.L2h : ℝ) := by linarith
  have hsq : 29 * ℓ ^ 2 + 100 ≤ 30 * (P.L2h : ℝ) ^ 2 := by
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ ℓ - 1) hL100,
      mul_nonneg (sub_nonneg.2 hll) (by linarith : (0 : ℝ) ≤ ℓ)]
  have h1 : exp (29 * ℓ ^ 2 + 100) ≤ exp (30 * (P.L2h : ℝ) ^ 2) := exp_le_exp.2 hsq
  rw [exp_add] at h1
  have h2 : (101 : ℝ) ≤ exp 100 := by linarith [add_one_le_exp (100 : ℝ)]
  have h3 := exp_pos (29 * ℓ ^ 2)
  have h4 : exp (29 * ℓ ^ 2) * 101 ≤ exp (29 * ℓ ^ 2) * exp 100 :=
    mul_le_mul_of_nonneg_left h2 h3.le
  have h5 : 1 ≤ exp (29 * ℓ ^ 2) := one_le_exp (by positivity)
  linarith

/-- `M ≤ 36 e^{30(ln ln N + 1)²} W` (from `W = ⌊M/(6K_ξ)⌋`, `W ≥ 1`, `K_ξ ≤ 3e^{30(ℓ+1)²}`). -/
theorem M_le_W {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.M : ℝ) ≤ 36 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) * P.W := by
  have hK := Kξ_le hP hL
  have hKg := Kξ_ge_four_exp hP hL
  have hW1 := W_ge hP hL
  have hE1 : (1 : ℝ) ≤ exp (29 * (log (log (P.N : ℝ))) ^ 2) := one_le_exp (by positivity)
  have hKpos : (0 : ℝ) < P.Kξ := by linarith
  have hKnat : 0 < 6 * P.Kξ := by
    have : 0 < P.Kξ := by exact_mod_cast hKpos
    omega
  have hdiv := nat_div_gt P.M (6 * P.Kξ) hKnat
  have hWe : ((P.M / (6 * P.Kξ) : ℕ) : ℝ) = (P.W : ℝ) := rfl
  rw [hWe] at hdiv
  have h6 : (0 : ℝ) < ((6 * P.Kξ : ℕ) : ℝ) := by exact_mod_cast hKnat
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h6] at hdiv
  obtain ⟨hm8, -, -, -⟩ := m_facts hP hL
  have hW1' : (1 : ℝ) ≤ P.W := le_trans (one_le_exp (by linarith)) hW1
  push_cast at hdiv
  have h7 : ((P.W : ℝ) + 1) * (6 * P.Kξ) ≤ (2 * P.W) * (6 * P.Kξ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : (2 * (P.W : ℝ)) * (6 * P.Kξ) ≤
      (2 * P.W) * (6 * (3 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h7, h8, hdiv]

/-- Geometry of a root `a = (a, b) ∈ R_{q₀}`: `b > 0`, `3b ≤ a`, `a ≥ 750`, `gcd(a, b) = 1`,
`a ≤ e^{Λ_{2/3}/4}`, and `y ≤ Q₀ ⇒ y ≤ a²`. -/
theorem root_geom {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ q₀ : ℕ}
    (hq : q₀ ∈ P.goodRootPrimes g₀ g₁) {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q₀) :
    0 < w.2 ∧ 3 * w.2 ≤ w.1 ∧ 750 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 ∧
      (w.1 : ℝ) ≤ exp (Lambda23 (P.N : ℝ) / 4) ∧
      (∀ y : ℕ, 1 ≤ y → y ≤ P.Q0 → (y : ℝ) ≤ (w.1 : ℝ) ^ 2) := by
  obtain ⟨hB, hg, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hq2
  obtain ⟨h1, h2, h3, h4⟩ := box_facts hB
  obtain ⟨ha0, ha', hla1, hla2⟩ := a_log hP hL hBq hq2 hB
  obtain ⟨hQ160, hQ1, hQ2⟩ := Q0_facts hP hL
  obtain ⟨hm8, e2, e1, hmU⟩ := m_facts hP hL
  have hl := hL.lam
  have hU := hL.U
  have hl3m : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]
    nlinarith [mul_nonneg (sub_nonneg.2 hU) (by linarith : (0 : ℝ) ≤ Lambda13 (P.N : ℝ))]
  have hbpos : (0 : ℝ) < w.2 := by linarith
  have hb : 0 < w.2 := by exact_mod_cast hbpos
  have h3b : (3 : ℝ) * w.2 ≤ w.1 := by linarith
  have h750 : (750 : ℝ) ≤ w.1 := by linarith
  refine ⟨hb, by exact_mod_cast h3b, by exact_mod_cast h750, hg, ?_, ?_⟩
  · exact (log_le_iff_le_exp ha0).1 (by linarith)
  · intro y hy1 hyQ
    have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    have hy0 : (0 : ℝ) < y := by linarith
    have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
    have hly : log (y : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hy0 hyQ'
    have h2a : log ((w.1 : ℝ) ^ 2) = 2 * log (w.1 : ℝ) := by rw [log_pow]; norm_num
    have hlogle : log (y : ℝ) ≤ log ((w.1 : ℝ) ^ 2) := by rw [h2a]; linarith
    exact (log_le_log_iff hy0 (pow_pos ha0 2)).1 hlogle

end Params

/-- `|4u(ln y − κ₀) − ln(M a^d)| ≤ 1/2` at a root (the sharp form of `root_point`). -/
theorem PolyCtx.root_half (C : PolyCtx) {q₀ : ℕ} {w : ℤ × ℤ} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁)
    (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    |4 * ((C.tuned0 w).1 : ℝ) * (log ((C.tuned0 w).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 1 / 2 := by
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  have hT := Params.root_case hP hL hq1 hq2 hB
  have key : |4 * ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).1 : ℝ) *
      (log ((C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) 2).2 : ℝ) - κ0) -
      log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 1 / 2 := by
    have := hT.2.2.2.2.2.2.2.1
    push_cast at this
    linarith
  exact key

/-- `|4u(ln y − κ₀) − ln z₀| ≤ 2` at a root, for `z₀` within `e^{−29(ln ln N)²}` of `M a^d`. -/
theorem PolyCtx.ap_pt (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 : ℕ} (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)) :
    |4 * ((C.tuned0 w).1 : ℝ) * (log ((C.tuned0 w).2 : ℝ) - κ0) - log (z0 : ℝ)| ≤ 2 := by
  obtain ⟨-, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hhalf := C.root_half hP hL hq hw
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 10000 :=
    exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  have hclose := abs_log_sub_log_le_of_abs_sub_le hD hε0 (by linarith) hz
  obtain ⟨h1a, h1b⟩ := abs_le.1 hhalf
  obtain ⟨h2a, h2b⟩ := abs_le.1 hclose
  rw [abs_le]
  constructor <;> linarith

end IntegerFactorization
