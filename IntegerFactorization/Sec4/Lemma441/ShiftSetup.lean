module

public import IntegerFactorization.Sec4.Lemma441.NodeData

@[expose] public section

/-!
# Lemma 4.4(1), part 3: linear-algebraic setting of the shift, numerics, bridges.
-/

namespace IntegerFactorization

open Real

/-! ### Linear-algebraic setting of the shift -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `F_δ(a, b) = ∑ δᵢ aⁱ b^{d−i}`. -/
def Fhom (δ : C.Vec) (a b : ℤ) : ℤ :=
  ∑ i : Fin (C.d + 1), δ i * a ^ (i : ℕ) * b ^ (C.d - (i : ℕ))

theorem Fhom_add (δ δ' : C.Vec) (a b : ℤ) :
    C.Fhom (δ + δ') a b = C.Fhom δ a b + C.Fhom δ' a b := by
  unfold Fhom
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Fhom_neg (δ : C.Vec) (a b : ℤ) : C.Fhom (-δ) a b = - C.Fhom δ a b := by
  unfold Fhom
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem Fhom_zero (a b : ℤ) : C.Fhom 0 a b = 0 := by
  unfold Fhom
  simp

/-- `f_{c̃ + δ}(a, b) = f_{c̃}(a, b) + 3 F_δ(a, b)`. -/
theorem bx_f_add (c δ : C.Vec) (a b : ℤ) :
    C.f (c + δ) a b = C.f c a b + 3 * C.Fhom δ a b := by
  unfold PolyCtx.f PolyCtx.Fhom PolyCtx.coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

/-- The subgroup of shifts preserving the slice `U_s`: `F_δ(a*_t) = 0`, and `q ∣ F_δ(r_q, 1)` on the
`S` side. -/
def Ls (D : NodeData) (s : Bool) : AddSubgroup C.Vec where
  carrier := {δ | (∀ t, C.Fhom δ (D.astar t).1 (D.astar t).2 = 0) ∧
    (s = true → (D.q : ℤ) ∣ C.Fhom δ D.rq 1)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun t => C.Fhom_zero _ _, fun _ => by rw [C.Fhom_zero]; exact dvd_zero _⟩
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨fun t => by simp [C.Fhom_add, ha1 t, hb1 t],
      fun hs => by rw [C.Fhom_add]; exact dvd_add (ha2 hs) (hb2 hs)⟩
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    exact ⟨fun t => by simp [C.Fhom_neg, ha1 t],
      fun hs => by rw [C.Fhom_neg]; exact (dvd_neg).2 (ha2 hs)⟩

theorem mem_Ls {D : NodeData} {s : Bool} {δ : C.Vec} :
    δ ∈ C.Ls D s ↔ (∀ t, C.Fhom δ (D.astar t).1 (D.astar t).2 = 0) ∧
      (s = true → (D.q : ℤ) ∣ C.Fhom δ D.rq 1) := Iff.rfl

open Classical in
/-- The slice `U_s` is a coset of `L_s` in `B̃`. -/
theorem sl_eq_filter (D : NodeData) (hqp : D.q.Prime) (hq3 : ¬ D.q ∣ 3) (s : Bool)
    {cstar : C.Vec} (hcs : cstar ∈ C.sl D s) :
    C.sl D s = C.Bt.filter fun c => c - cstar ∈ C.Ls D s := by
  classical
  have hpq : Prime (D.q : ℤ) := Nat.prime_iff_prime_int.1 hqp
  have hq3' : ¬ (D.q : ℤ) ∣ 3 := by
    intro h; exact hq3 (by exact_mod_cast h)
  ext c
  cases s
  · rw [C.sl_false] at hcs ⊢
    simp only [PolyCtx.sliceO, Finset.mem_filter] at hcs ⊢
    obtain ⟨hcsB, hcs1⟩ := hcs
    constructor
    · rintro ⟨hcB, hc1⟩
      refine ⟨hcB, (C.mem_Ls).2 ⟨fun t => ?_, fun h => absurd h (by simp)⟩⟩
      have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
      rw [add_sub_cancel] at h1
      have h2 := hc1 t
      have h3 := hcs1 t
      omega
    · rintro ⟨hcB, hF⟩
      obtain ⟨hF1, -⟩ := (C.mem_Ls).1 hF
      refine ⟨hcB, fun t => ?_⟩
      have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
      rw [add_sub_cancel] at h1
      have h2 := hF1 t
      have h3 := hcs1 t
      omega
  · rw [C.sl_true] at hcs ⊢
    simp only [PolyCtx.sliceS, Finset.mem_filter] at hcs ⊢
    obtain ⟨hcsB, hcs1, hcs2⟩ := hcs
    constructor
    · rintro ⟨hcB, hc1, hc2⟩
      refine ⟨hcB, (C.mem_Ls).2 ⟨fun t => ?_, fun _ => ?_⟩⟩
      · have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
        rw [add_sub_cancel] at h1
        have h2 := hc1 t
        have h3 := hcs1 t
        omega
      · have h1 := C.bx_f_add cstar (c - cstar) D.rq 1
        rw [add_sub_cancel] at h1
        have h4 : (D.q : ℤ) ∣ 3 * C.Fhom (c - cstar) D.rq 1 := by
          have : 3 * C.Fhom (c - cstar) D.rq 1 = C.f c D.rq 1 - C.f cstar D.rq 1 := by omega
          rw [this]; exact dvd_sub hc2 hcs2
        rcases hpq.dvd_or_dvd h4 with h | h
        · exact absurd h hq3'
        · exact h
    · rintro ⟨hcB, hF⟩
      obtain ⟨hF1, hF2⟩ := (C.mem_Ls).1 hF
      refine ⟨hcB, fun t => ?_, ?_⟩
      · have h1 := C.bx_f_add cstar (c - cstar) (D.astar t).1 (D.astar t).2
        rw [add_sub_cancel] at h1
        have h2 := hF1 t
        have h3 := hcs1 t
        omega
      · have h1 := C.bx_f_add cstar (c - cstar) D.rq 1
        rw [add_sub_cancel] at h1
        rw [h1]
        exact dvd_add hcs2 (dvd_mul_of_dvd_right (hF2 rfl) 3)

/-- The shift vector `δ(x) ∈ ℤ^{d+1}`: coefficients of `G(X) H_x(X)`. -/
noncomputable def boxδ (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) : C.Vec :=
  fun i => (D.Ghat w₂ * NodeData.Hhat n x).coeff (i : ℕ)

/-- `Λ = 3 P_anc(a₁,b₁)(b₂a₁ − a₂b₁)`: `f_{c̃+δ(x)}(a₁) = f_{c̃}(a₁) + Λ S_n(x)`. -/
def lam (_C : PolyCtx) (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℤ :=
  3 * (∏ t : Fin D.r, ((D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2)) *
    (w₂.2 * w₁.1 - w₂.1 * w₁.2)

theorem Fhom_boxδ (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (hn : C.d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    C.Fhom (C.boxδ D w₂ n x) a b =
      (∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) *
        ∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) :=
  bx_GH_hom D w₂ C.d n hn x a b hb

/-- `f_{c̃ + δ(x)}(a₁, b₁) = f_{c̃}(a₁, b₁) + Λ S_n(x)`. -/
theorem f_boxδ (D : NodeData) (w₁ w₂ : ℤ × ℤ) (n : ℕ) (hn : C.d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (hb : w₁.2 ≠ 0) (c : C.Vec) :
    C.f (c + C.boxδ D w₂ n x) w₁.1 w₁.2 = C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ *
      ∑ k : Fin (n + 1), x k * (w₁.1 ^ (k : ℕ) * (-w₁.2) ^ (n - (k : ℕ))) := by
  rw [C.bx_f_add, C.Fhom_boxδ D w₂ n hn x w₁.1 w₁.2 hb]
  unfold lam
  ring

end PolyCtx

/-! #### `P₀` shift bridges (mirroring `Lemma442`) and the proved derivations of the moment bounds

As in L4.4(2): the geometric content (Proposition 2.4 applied to the shift `δ(w)`, Lemma
4.2(3)(a),(4), the AP-hypothesis checks of Lemma 3.5(4)(a)/(b), 3.6(3)) is one bridge per
claim; Lemma 3.5(4)(a), 3.5(3) continuity and the arithmetic are proved. Every bridge is for `P₀`
(`lap = false`) and for either side `s` (`true` = `U_S`, `false` = `U_O`). -/

theorem exp_neg_llN_sq_small : EvParams fun P =>
    exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧ exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 ∧
      exp (-30 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 28) (b := 27) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 30) (b := 27) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN; unfold Params.llN
  exact ⟨h1, by linarith, by linarith⟩

/-- Pure arithmetic: closeness of `avgW` to `ν` from `|a − n| ≤ e n`, `|n − ν| ≤ e₈ ν`,
`e₈ ≤ e/100`. -/
theorem avg_alg {a n v e e8 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 100) (_he8 : 0 ≤ e8)
    (he8' : e8 ≤ e / 100) (hv : 0 ≤ v) (h1 : |a - n| ≤ e * n) (h2 : |n - v| ≤ e8 * v) :
    |a - v| ≤ 11 / 10 * e * v := by
  obtain ⟨h1l, h1r⟩ := abs_le.1 h1
  obtain ⟨h2l, h2r⟩ := abs_le.1 h2
  have k1 := mul_le_mul_of_nonneg_right he8' hv
  have k2 : e * n ≤ e * (v + e8 * v) := mul_le_mul_of_nonneg_left (by linarith) he0
  have k3 : e * e8 * v ≤ e * (e / 100) * v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he8' he0) hv
  have k4 : e * e * v ≤ e * (1 / 100) * v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he he0) hv
  have k5 := mul_nonneg he0 hv
  have n0 : 0 ≤ n := by nlinarith [mul_nonneg (show 0 ≤ 1 - e8 by linarith) hv]
  have k6 := mul_nonneg he0 n0
  rw [abs_le]; constructor <;> nlinarith [k1, k2, k3, k4, k5, k6]

/-- Lemma 3.5(4)(a) in the form used here (`APAsympHyp` bundled). -/
theorem abs_avgW_sub_nu_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y u z0 R mAP : ℕ, APAsympHyp P y u z0 R mAP →
      |avgW y u z0 mAP R - nu (z0 : ℝ) y u| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) y u :=
  (lemma_3_5_4a hC).mono fun _P _ h y u z0 R mAP hA =>
    h y u z0 R mAP hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2

/-- `avgW` is within `1.1 e^{−27(ln ln N)²} ν_s(a)` of `ν_s(a)` under the hypotheses of Lemma
3.5(4)(a) with `z₀ ≈ X_s(a)` (Lemma 3.5(4)(a) and the continuity of `ν`, Lemma 3.5(3)). -/
theorem abs_avgW_sub_νs_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ (s : Bool) (z0 R mAP : ℕ),
      APAsympHyp P (C.tn D w s).2 (C.tn D w s).1 z0 R mAP →
      |(z0 : ℝ) - C.Xs D w s| ≤ exp (-29 * P.llN ^ 2) * C.Xs D w s →
      |avgW (C.tn D w s).2 (C.tn D w s).1 z0 mAP R - C.νs D w s| ≤
        11 / 10 * exp (-27 * P.llN ^ 2) * C.νs D w s := by
  refine ((abs_avgW_sub_nu_le hC).and ((abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and
    ((latBoxPrim_card_ν_tn_bounds hC).and exp_neg_llN_sq_small))).mono ?_
  rintro P hP ⟨h4a, hcont, hnu, hs1, hs2, -⟩ C hCP D A hset w hw s z0 R mAP hA hz0
  subst hCP
  obtain ⟨hadm, hX0, hz, -⟩ :=
    (hnu C rfl D A hset).2.2 w (C.A_subset_latBoxPrim hset.2.2.2.2.2 hw) s
  have h1 := h4a _ _ z0 R mAP hA
  have h2 := hcont _ _ hadm _ hX0 (hz.trans (by norm_num)) (z0 : ℝ) hz0
  rw [← C.νs_eq D w s] at h2
  exact avg_alg (exp_pos _).le hs1 (exp_pos _).le hs2 (C.νs_nonneg D w s) h1 h2

/-! ### Real-number lemmas for the pointwise bounds and their assembly -/

theorem bx_up_alg {x ν Qt εP : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2)
    (_hQ0 : 0 ≤ Qt) (hQ : Qt ≤ x / 10) (hε0 : 0 ≤ εP) (hε : εP ≤ x * ν / 40) :
    Qt * ((1 + 11 / 10 * x) * ν) + (1 + 11 / 10 * x) * ν * (1 + εP) + εP ≤ (1 + 2 * x) * ν := by
  have ht : 0 ≤ x * ν := mul_nonneg hx0 hν0
  have hAb : (1 + 11 / 10 * x) * ν ≤ 1.011 * ν := by
    nlinarith [mul_le_mul_of_nonneg_right hx hν0]
  have hAb0 : 0 ≤ (1 + 11 / 10 * x) * ν := by positivity
  have h1 : Qt * ((1 + 11 / 10 * x) * ν) ≤ (x / 10) * (1.011 * ν) :=
    mul_le_mul hQ hAb hAb0 (by positivity)
  have h2 : (1 + 11 / 10 * x) * ν * εP ≤ (1.011 * ν) * (x * ν / 40) :=
    mul_le_mul hAb hε hε0 (by positivity)
  have h3 : (1.011 * ν) * (x * ν / 40) ≤ 1.011 * 2 * (x * ν) / 40 := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 hν2)]
  nlinarith [h1, h2, h3, hε, ht]

theorem bx_lo_alg {x ν s εP : ℝ} (hx0 : 0 ≤ x) (_hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2)
    (hs0 : 0 ≤ s) (hs : s ≤ x / 10) (hε0 : 0 ≤ εP) (hε : εP ≤ x * ν / 40) :
    (1 - 2 * x) * ν ≤ (1 - 11 / 10 * x) * ν * (1 - εP - s) - εP := by
  have ht : 0 ≤ x * ν := mul_nonneg hx0 hν0
  have h1 : ν * s ≤ ν * (x / 10) := mul_le_mul_of_nonneg_left hs hν0
  have h2 : ν * εP ≤ ν * (x * ν / 40) := mul_le_mul_of_nonneg_left hε hν0
  have h3 : ν * (x * ν / 40) ≤ 2 * (x * ν) / 40 := by
    nlinarith [mul_nonneg ht (sub_nonneg.2 hν2)]
  have h5 : (1 - 11 / 10 * x) * (ν * (εP + s)) ≤ ν * (εP + s) := by
    nlinarith [mul_nonneg hx0 (mul_nonneg hν0 (add_nonneg hε0 hs0))]
  nlinarith [h1, h2, h3, h5, ht, hε]

/-- Assembly of the upper bound: `E_U[Φ] ≤ (1+4x)ν` from the box mixture. -/
theorem bx_asm_up {E M ν x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ x * ν / 100) (hel0 : 0 ≤ el) (hel : el ≤ x / 100)
    (hE0 : 0 ≤ E) (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ (1 + 2 * x) * ν + ε) :
    E ≤ (1 + 4 * x) * ν := by
  have h1 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
  have hR : (1 - el) * E ≤ (1 + 2 * x) * ν + 2 * ε := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hel' : el ≤ 1 / 2 := by linarith
  have hR0 : 0 ≤ (1 + 2 * x) * ν + 2 * ε := by positivity
  have hE : E ≤ ((1 + 2 * x) * ν + 2 * ε) * (1 + 2 * el) := by
    have h2 : 0 < 1 - el := by linarith
    have : E ≤ ((1 + 2 * x) * ν + 2 * ε) / (1 - el) := by
      rw [le_div_iff₀ h2]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ h2]
    nlinarith [mul_nonneg hR0 (mul_nonneg hel0 (sub_nonneg.2 hel'))]
  have hxν : 0 ≤ x * ν := mul_nonneg hx0 hν0
  nlinarith [mul_le_mul_of_nonneg_right hel hν0, mul_le_mul_of_nonneg_right hel hxν,
    mul_le_mul_of_nonneg_right hel hε0, mul_le_mul_of_nonneg_right hx hxν,
    mul_le_mul_of_nonneg_left hε hx0, mul_nonneg hx0 hxν]

/-- Assembly of the lower bound. -/
theorem bx_asm_lo {E M ν x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν0 : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε : ε ≤ x * ν / 100) (hel0 : 0 ≤ el) (hel : el ≤ x / 100)
    (hE0 : 0 ≤ E) (hmix : M ≤ exp el * E + ε) (hM : (1 - 2 * x) * ν - ε ≤ M) :
    (1 - 3 * x) * ν ≤ E := by
  have hel' : el ≤ 1 / 2 := by linarith
  have h1 := exp_le_one_add_two hel0 hel'
  have h2 : (1 - 2 * x) * ν - 2 * ε ≤ (1 + 2 * el) * E := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hxν : 0 ≤ x * ν := mul_nonneg hx0 hν0
  by_contra hcon
  push Not at hcon
  have h3 : (1 + 2 * el) * E < (1 + 2 * el) * ((1 - 3 * x) * ν) :=
    mul_lt_mul_of_pos_left hcon (by linarith)
  have h4 : el * ν ≤ x / 100 * ν := mul_le_mul_of_nonneg_right hel hν0
  nlinarith [h2, h3, h4, hε, hxν, mul_nonneg hel0 hxν, mul_nonneg hx0 hxν]

/-! ### Parameters of the box shift and the pointwise bound -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `n = d − r − 1`. -/
def boxN (D : NodeData) : ℕ := C.d - D.r - 1

/-- `W₀ = ⌊e^{−32(ln ln N)²} W / ((d+1) Λ₀ (1 + ‖G‖₁))⌋`. -/
noncomputable def boxW0 (D : NodeData) (w₂ : ℤ × ℤ) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
    (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))⌋₊

/-- `Δ = W₀ (1 + ‖G‖₁) ≥ ‖δ(x)‖_∞`. -/
noncomputable def boxΔ (D : NodeData) (w₂ : ℤ × ℤ) : ℕ := C.boxW0 D w₂ * D.GL1 w₂ C.d

/-- The top of the support `R_n = W₀ ∑ᵢ |a|ⁱ|b|^{n−i}` of `q̃_n` (Proposition 2.4). -/
noncomputable def boxRn (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  C.boxW0 D w₂ * ∑ i ∈ Finset.range (C.boxN D + 1),
    (|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat

/-- The splitting point `R_min = ⌊e^{−32(ln ln N)²} W₀ aⁿ⌋` (`C = max(|a|,|b|)`). -/
noncomputable def boxRmin (D : NodeData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D⌋₊

/-- `λ_s`: the step of the progression `z₀ + λ_s z` (`Λ/q` on the `S` side, `Λ` on the `O` side). -/
def lamS (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) : ℤ :=
  if s then C.lam D w₁ w₂ / D.q else C.lam D w₁ w₂

/-- `m_AP = |λ_s|`. -/
def mAPs (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) : ℕ := (C.lamS D w₁ w₂ s).natAbs

/-- `z₀ = f_{c̃}(a)/q` on the `S` side, `f_{c̃}(a)` on the `O` side. -/
def Z0c (D : NodeData) (w : ℤ × ℤ) (s : Bool) (c : C.Vec) : ℤ :=
  if s then C.f c w.1 w.2 / D.q else C.f c w.1 w.2

/-- `q ∣ f_{c̃}(r_q, 1)` and `a ≡ r_q b (mod q)` give `q ∣ f_{c̃}(a, b)`. -/
theorem f_dvd_of_lat {c : C.Vec} {a b rq q : ℤ} (hf : q ∣ C.f c rq 1) (hlat : q ∣ a - rq * b) :
    q ∣ C.f c a b := by
  have h1 : C.f c a b = b ^ C.d * C.f c rq 1 +
      ∑ i : Fin (C.d + 1), C.coeff c i * b ^ (C.d - (i : ℕ)) *
          (a ^ (i : ℕ) - (rq * b) ^ (i : ℕ)) := by
    unfold PolyCtx.f
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ C.d := Nat.lt_succ_iff.1 i.2
    have : b ^ C.d = b ^ (i : ℕ) * b ^ (C.d - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this]
    simp only [one_pow, mul_pow]
    ring
  rw [h1]
  refine dvd_add (dvd_mul_of_dvd_right hf _) (Finset.dvd_sum fun i _ => ?_)
  exact dvd_mul_of_dvd_right (dvd_trans hlat (sub_dvd_pow_sub_pow _ _ _)) _

theorem gs_shift_eq (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (S : ℤ)
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) :
    C.gs D w₁ s (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S) : ℝ) := by
  cases s
  · simp [PolyCtx.gs, PolyCtx.gV, PolyCtx.tn, PolyCtx.Z0c, PolyCtx.lamS]
  · obtain ⟨u, hu⟩ := hqf rfl
    obtain ⟨v, hv⟩ := hql
    simp only [PolyCtx.gs, PolyCtx.gU, PolyCtx.tn, PolyCtx.Z0c, PolyCtx.lamS, ite_true]
    rw [hu, hv]
    have e1 : ((D.q : ℤ) * u + (D.q : ℤ) * v * S) / D.q = u + v * S := by
      rw [show (D.q : ℤ) * u + (D.q : ℤ) * v * S = (D.q : ℤ) * (u + v * S) by ring]
      exact Int.mul_ediv_cancel_left _ hq0
    have e2 : (D.q : ℤ) * u / D.q = u := Int.mul_ediv_cancel_left _ hq0
    have e3 : (D.q : ℤ) * v / D.q = v := Int.mul_ediv_cancel_left _ hq0
    rw [e1, e2, e3]

/-- **Pointwise bound for the box average, abstract form.** `Fz(z) = w̃_{y,u}(Z + λ z)`,
`m_AP = |λ|`; `ν` is the main term, and the window averages `avgW(R)` are within `1.1xν` of `ν` for
`R ∈ [R_min, R_n]` unless `q ∣ Z` and `q ∣ m_AP` (then all values vanish). -/
theorem bx_pt_abs (y u n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Fz : ℤ → ℝ)
    {x ν Cb : ℝ} (hFz : ∀ z, Fz z = (wt y u (Z + lS * z) : ℝ))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hν0 : 0 ≤ ν) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, wt y u (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn,
      |avgW y u Z.toNat mA R - ν| ≤ 11 / 10 * x * ν)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ x / 10)
    (_hs : (Rmin : ℝ) / (W₀ * Cb ^ n) ≤ x / 10)
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ x * ν / 40) :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ (1 + 2 * x) * ν ∧
      (¬ q ∣ Z → (1 - 2 * x) * ν ≤
        (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
          ((2 * (W₀ : ℝ) + 1) ^ (n + 1))) := by
  classical
  have hCb0 : 0 ≤ Cb := by rw [hCb]; exact_mod_cast le_trans (abs_nonneg _) (le_max_left _ _)
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = (wt y u ((Z.toNat : ℤ) + (mA : ℤ) * t) : ℝ) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R = avgW y u Z.toNat mA R := by
    intro R
    have hsum : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, Fz z = ∑ t ∈ Finset.Icc (-(R : ℤ)) R, G t := by
      by_cases h : 0 ≤ lS
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFz, hG, hmA, abs_of_nonneg h, hZnat]
      · push Not at h
        rw [← bx_sum_neg R G]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e : Z + lS * z = Z + -lS * -z := by ring
        rw [hFz, hG, hmA, abs_of_neg h, hZnat, e]
    unfold winAvg avgW
    rw [hsum]
    simp only [hG]
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · -- all values vanish
    have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]; simp
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]; simp
    have hs0 : (∑ v ∈ boxZ n W₀,
        Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero' _
    rw [hs0, zero_div]
    exact ⟨by positivity, fun hnq => absurd hbad.1 hnq⟩
  · have hav' := hav hbad
    have hRb : IntegerFactorization.boxRn n a b W₀ = Rn := hRn.symm
    have hAb0' : 0 ≤ (1 - 11 / 10 * x) * ν := mul_nonneg (by linarith) hν0
    have hbw := box_window n a b W₀ hn1 ha hb hab hW Rmin (hRb ▸ hRmin) Fz hFz01
      ((1 - 11 / 10 * x) * ν) ((1 + 11 / 10 * x) * ν) hAb0' (fun R h1 h2 => by
        have h := abs_le.1 (hav' R (Finset.mem_Icc.2 ⟨h1, hRb ▸ h2⟩))
        rw [hwin]
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩)
    have hν2 : ν ≤ 2 := by
      have hRm : Rmin ∈ Finset.Icc Rmin Rn := Finset.mem_Icc.2 ⟨le_rfl, hRmin⟩
      have h1 := (abs_le.1 (hav' Rmin hRm)).1
      have h2 : avgW y u Z.toNat mA Rmin ≤ 1 := by
        rw [← hwin Rmin]; exact winAvg_le_one (fun z => (hFz01 z).2) Rmin
      linarith only [h1, h2, mul_le_mul_of_nonneg_right hx hν0]
    have hεP0 : 0 ≤ 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by positivity
    have hQ0 : 0 ≤ 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by positivity
    have hη : boxEta n a b W₀ = 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by
      unfold boxEta; rw [hCb]
    have hρ : boxRho n a b W₀ Rmin = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by
      unfold boxRho; rw [hCb]; ring
    have hE : (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) = boxEf n W₀ (fun w => Fz (boxS n a b w)) := rfl
    rw [hE]
    refine ⟨?_, fun _ => ?_⟩
    · calc _ ≤ _ := hbw.1
        _ = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) * ((1 + 11 / 10 * x) * ν) +
            (1 + 11 / 10 * x) * ν * (1 + 9 * (n : ℝ) * (n + 1) * Cb / W₀) +
            9 * (n : ℝ) * (n + 1) * Cb / W₀ := by rw [hη, hρ]; ring
        _ ≤ _ := bx_up_alg hx0 hx hν0 hν2 hQ0 hQ hεP0 hεP
    · calc _ ≤ _ := bx_lo_alg hx0 hx hν0 hν2 hQ0 hQ hεP0 hεP
        _ = _ := by rw [hη, hρ]
        _ ≤ _ := hbw.2

/-- **Pointwise bound for the box average** (the `P₀` computation of PDF p. 36 at one
`c̃`): the box average of `g_s(f_{c̃+δ(x)}(a₁))` is at most `(1+2x)ν`, and at least `(1−2x)ν` unless
`q ∣ z₀`; `x = e^{−27(ln ln N)²}`. -/
theorem bx_pt (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec)
    {n W₀ Rmin Rn : ℕ} {x ν Cb : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂)
    (hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν = C.νs D w₁ s) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        |avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R - ν| ≤
          11 / 10 * x * ν)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ x / 10)
    (hs : (Rmin : ℝ) / (W₀ * Cb ^ n) ≤ x / 10)
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ x * ν / 40) :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
        (1 + 2 * x) * ν ∧
      (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c) →
        (1 - 2 * x) * ν ≤
          C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c) := by
  classical
  have hν0 : 0 ≤ ν := by rw [hν]; exact C.νs_nonneg D w₁ s
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have hFz01 : ∀ z : ℤ, (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1
      (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * z)
    rwa [C.gs_shift_eq D w₁ w₂ s c z hq0 hqf hql] at this
  have key := bx_pt_abs (C.tn D w₁ s).2 (C.tn D w₁ s).1 n W₀ Rmin Rn w₁.1 w₁.2
    (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s) (C.mAPs D w₁ w₂ s) (D.q : ℤ)
    (fun z => (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ))
    (fun z => rfl) hFz01 hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hν0 hx0 hx hzero hav hQ hs hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀,
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ)))) : ℝ)) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact C.gs_shift_eq D w₁ w₂ s c _ hq0 hqf hql
  rw [hbox]
  exact key

end PolyCtx

/-! ### Numerics, legitimacy of the box shift, the arithmetic bridges -/

theorem box_shift_numeric : EvParams fun P =>
    LargeN P.N ∧ exp (-27 * P.llN ^ 2) ≤ 1 / 100 ∧
    100 * exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) ∧
    1000 * L13 P.N (-5) ≤ exp (-27 * P.llN ^ 2) ∧
    100 * L13 P.N (-5) ≤ exp (-27 * P.llN ^ 2) * L13 P.N (-0.97) ∧
    40 * L23 P.N (-7) ≤ exp (-27 * P.llN ^ 2) * L13 P.N (-0.97) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_exp_loglog_le (a := 27) (η := 1 / 100) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 100 (a := 32) (b := 27) (by norm_num),
    eventually_exp_loglog_sq_le_L13 27 (δ := 1) (by norm_num),
    eventually_const_le_L13 1000 (δ := 1) (by norm_num),
    eventually_const_mul_L13_le 100 (a := -5) (b := -1.97) (by norm_num),
    eventually_const_le_L13 40 (δ := 1) (by norm_num)]
    with N hL h27 h32 hsq h1000 hc h40 P hPN _
  subst hPN
  unfold Params.llN
  have hΛ0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hsq' : 27 * log (log (P.N : ℝ)) ^ 2 ≤ Lambda13 (P.N : ℝ) := by
    unfold L13 at hsq
    have := exp_le_exp.1 hsq
    linarith
  have e1 : exp (-Lambda13 (P.N : ℝ)) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) :=
    exp_le_exp.2 (by linarith)
  have h1000' : 1000 ≤ exp (Lambda13 (P.N : ℝ)) := by simpa [L13] using h1000
  have h40' : 40 ≤ exp (Lambda13 (P.N : ℝ)) := by simpa [L13] using h40
  have hL23 : 0 < L23 (P.N : ℝ) (-7) := exp_pos _
  obtain ⟨-, e2⟩ := hL.scales
  have hΛ : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; nlinarith [hL.U, hL.lam]
  refine ⟨hL, h27, h32, ?_, ?_, ?_⟩
  · calc 1000 * L13 (P.N : ℝ) (-5) ≤ exp (Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-5) :=
          mul_le_mul_of_nonneg_right h1000' (exp_pos _).le
      _ = exp (-4 * Lambda13 (P.N : ℝ)) := by
          unfold L13; rw [← exp_add]; congr 1; ring
      _ ≤ exp (-Lambda13 (P.N : ℝ)) := exp_le_exp.2 (by linarith)
      _ ≤ _ := e1
  · calc 100 * L13 (P.N : ℝ) (-5) ≤ L13 (P.N : ℝ) (-1.97) := hc
      _ = exp (-Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-0.97) := by
          unfold L13; rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (exp_pos _).le
  · calc 40 * L23 (P.N : ℝ) (-7) ≤ exp (Lambda13 (P.N : ℝ)) * L23 (P.N : ℝ) (-7) :=
          mul_le_mul_of_nonneg_right h40' hL23.le
      _ = exp (Lambda13 (P.N : ℝ) + -7 * Lambda23 (P.N : ℝ)) := by
          unfold L23; rw [← exp_add]
      _ ≤ exp (-Lambda13 (P.N : ℝ) + -0.97 * Lambda13 (P.N : ℝ)) :=
          exp_le_exp.2 (by linarith)
      _ = exp (-Lambda13 (P.N : ℝ)) * L13 (P.N : ℝ) (-0.97) := by
          unfold L13; rw [exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (exp_pos _).le

namespace PolyCtx

variable (C : PolyCtx)

theorem box_n (hP : C.P.Spec) (hL : LargeN C.P.N) (D : NodeData) (hr : D.r ≤ (C.P.J + 1) / 2) :
    C.d = D.r + 1 + C.boxN D ∧ 1 ≤ C.boxN D := by
  obtain ⟨h1, -⟩ := Params.dJ hP hL
  have h1' : C.P.J + 4 < C.d := h1
  unfold PolyCtx.boxN
  omega

/-- The numerical properties of `Δ = W₀(1 + ‖G‖₁)`: `1 ≤ Δ`, `8Δ ≤ W`,
`ε_lip ≤ e^{−32(ln ln N)²}`. -/
theorem box_Delta (hP : C.P.Spec) (hL : LargeN C.P.N) (hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8)
    (D : NodeData) (w₂ : ℤ × ℤ) (hW0 : 1 ≤ C.boxW0 D w₂) :
    1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ C.P.W ∧
      ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W ≤ exp (-32 * C.P.llN ^ 2) := by
  have hG : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
  have hΛ0 : 1 ≤ C.P.Λ0 := by
    obtain ⟨h1a, h1b⟩ := abs_le.1 hP.Λ13h_near
    have h2 := hL.lam
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    intro h
    have := Nat.ceil_eq_zero.1 h
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    linarith
  have hWpos : (0 : ℝ) < C.P.W := by
    have := Params.W_ge hP hL
    exact lt_of_lt_of_le (exp_pos _) this
  have hden : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0
    have : (1 : ℝ) ≤ D.GL1 w₂ C.d := by exact_mod_cast hG
    positivity
  have hfl : (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤
      exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.boxW0 D w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) :=
      Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hden] at h1
  have hd1 : (1 : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
    have : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0
    have : (0 : ℝ) ≤ C.P.d := by positivity
    nlinarith
  have hΔ : ((C.boxΔ D w₂ : ℕ) : ℝ) = (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) := by
    unfold PolyCtx.boxΔ; push_cast; ring
  have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    rw [hΔ]; linarith [hfl]
  refine ⟨?_, ?_, ?_⟩
  · unfold PolyCtx.boxΔ; exact Nat.mul_pos hW0 hG
  · have h1 : (C.boxΔ D w₂ : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ := by
      have h0 : (0 : ℝ) ≤ C.boxΔ D w₂ := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hd1 h0]
    have h2 : (8 : ℝ) * C.boxΔ D w₂ ≤ C.P.W := by
      have : exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) ≤ 1 / 8 * C.P.W :=
        mul_le_mul_of_nonneg_right hsmall hWpos.le
      linarith
    exact_mod_cast h2
  · rw [div_le_iff₀ hWpos]; exact hlip

/-- A node-slice element is divisible as in the paper: `q ∣ f_{c̃}(a)` on the `S` side. -/
theorem sl_dvd (D : NodeData) {c : C.Vec} (hc : c ∈ C.sl D true) {w : ℤ × ℤ}
    (hw : w ∈ C.P.latBoxPrim D.q D.rq) : (D.q : ℤ) ∣ C.f c w.1 w.2 := by
  classical
  rw [C.sl_true] at hc
  simp only [PolyCtx.sliceS, Finset.mem_filter] at hc
  have hlat : Params.InLam D.q D.rq w := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2
  exact C.f_dvd_of_lat hc.2.2 hlat

/-- Legitimacy of the box shift: membership in `L_s`, the `ℓ^∞` bound and invariance of `f(a₂)`. -/
theorem box_legit (D : NodeData) (w₂ : ℤ × ℤ) (s : Bool) (n W₀ : ℕ) (hn : C.d = D.r + 1 + n)
    (hanc : ∀ t, (D.astar t).2 ≠ 0) (hb2 : w₂.2 ≠ 0)
    (hlat : s = true → (D.q : ℤ) ∣ w₂.1 - (D.rq : ℤ) * w₂.2) (x : Fin (n + 1) → ℤ)
    (hx : x ∈ boxZ n W₀) :
    C.boxδ D w₂ n x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ n x) ≤ W₀ * D.GL1 w₂ C.d ∧
      ∀ c, C.f (c + C.boxδ D w₂ n x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2 := by
  refine ⟨(C.mem_Ls).2 ⟨fun t => ?_, fun hs => ?_⟩, ?_, fun c => ?_⟩
  · rw [C.Fhom_boxδ D w₂ n hn x _ _ (hanc t)]
    have : (∏ t' : Fin D.r, ((D.astar t').2 * (D.astar t).1 - (D.astar t').1 * (D.astar t).2)) =
        0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
    rw [this]; simp
  · rw [C.Fhom_boxδ D w₂ n hn x D.rq 1 one_ne_zero]
    have h := hlat hs
    have : w₂.2 * (D.rq : ℤ) - w₂.1 * 1 = -(w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [this]; exact (dvd_neg).2 h
  · unfold PolyCtx.linf
    refine Finset.sup_le fun i _ => ?_
    have hxk : ∀ k, |x k| ≤ (W₀ : ℤ) := by
      intro k
      have := Fintype.mem_piFinset.1 hx k
      rw [Finset.mem_Icc] at this
      exact abs_le.2 this
    have h := bx_GH_abs_le D w₂ n W₀ C.d x hxk (i : ℕ) (Nat.lt_succ_iff.1 i.2)
    have h2 : (((C.boxδ D w₂ n x i).natAbs : ℕ) : ℤ) ≤ ((W₀ * D.GL1 w₂ C.d : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact h
    exact_mod_cast h2
  · rw [C.bx_f_add, C.Fhom_boxδ D w₂ n hn x _ _ hb2]
    have : (w₂.2 * w₂.1 - w₂.1 * w₂.2) = 0 := by ring
    rw [this]; simp

/-! #### The arithmetic bridges (Lemma 2.8, Lemma 3.5(4)(a), Lemma 3.6(4)) -/

end PolyCtx

/-! #### `ℓ¹` mass of products of linear forms (for `‖G‖₁`) -/

/-- `∑_{k < N} |coeff_k P|`. -/
noncomputable def l1Z (N : ℕ) (P : Polynomial ℤ) : ℤ := ∑ k ∈ Finset.range N, |P.coeff k|

theorem l1Z_lin_mul (b a : ℤ) (P : Polynomial ℤ) (n : ℕ) (hP : P.natDegree ≤ n) :
    l1Z (n + 2) ((Polynomial.C b * Polynomial.X - Polynomial.C a) * P) ≤
      (|b| + |a|) * l1Z (n + 1) P := by
  have hco : ∀ k, ((Polynomial.C b * Polynomial.X - Polynomial.C a) * P).coeff k =
      b * (Polynomial.X * P).coeff k - a * P.coeff k := by
    intro k
    have : (Polynomial.C b * Polynomial.X - Polynomial.C a) * P =
        Polynomial.C b * (Polynomial.X * P) - Polynomial.C a * P := by ring
    rw [this, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hP' : P.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hXP : ∑ k ∈ Finset.range (n + 2), |(Polynomial.X * P).coeff k| =
      ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, abs_zero, add_zero]
  have hP2 : ∑ k ∈ Finset.range (n + 2), |P.coeff k| =
      ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_range_succ, hP', abs_zero, add_zero]
  unfold l1Z
  have h1 : ∑ k ∈ Finset.range (n + 2),
        |((Polynomial.C b * Polynomial.X - Polynomial.C a) * P).coeff k| ≤
      ∑ k ∈ Finset.range (n + 2),
        (|b| * |(Polynomial.X * P).coeff k| + |a| * |P.coeff k|) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hco k, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
  have h2 : ∑ k ∈ Finset.range (n + 2),
        (|b| * |(Polynomial.X * P).coeff k| + |a| * |P.coeff k|) =
      (|b| + |a|) * ∑ k ∈ Finset.range (n + 1), |P.coeff k| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hXP, hP2]; ring
  exact h1.trans h2.le

theorem l1Z_prod_lin {ι : Type*} [DecidableEq ι] (s : Finset ι) (b a : ι → ℤ) :
    (∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X - Polynomial.C (a i))).natDegree ≤ s.card ∧
    l1Z (s.card + 1) (∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X - Polynomial.C (a i))) ≤
      ∏ i ∈ s, (|b i| + |a i|) := by
  induction s using Finset.induction_on with
  | empty => simp [l1Z]
  | insert j s hj ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    refine ⟨?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      have : (Polynomial.C (b j) * Polynomial.X - Polynomial.C (a j)).natDegree ≤ 1 := by
        rw [sub_eq_add_neg, ← map_neg]; exact Polynomial.natDegree_linear_le
      omega
    · refine (l1Z_lin_mul (b j) (a j) _ s.card ih1).trans ?_
      exact mul_le_mul_of_nonneg_left ih2 (by positivity)

/-- `1 + ‖G‖₁ ≤ 1 + ∏_t(|b*_t| + |a*_t|)·(|b₂| + |a₂|)`. -/
theorem NodeData.GL1_le (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) (hd : D.r + 1 ≤ d) :
    ((D.GL1 w₂ d : ℕ) : ℤ) ≤
      1 + (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) := by
  classical
  obtain ⟨h1, h2⟩ := l1Z_prod_lin (Finset.univ : Finset (Fin D.r))
    (fun t => (D.astar t).2) (fun t => (D.astar t).1)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  have h3 := l1Z_lin_mul w₂.2 w₂.1 _ D.r h1
  have hG : D.Ghat w₂ = (Polynomial.C w₂.2 * Polynomial.X - Polynomial.C w₂.1) *
      ∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1) := by
    unfold NodeData.Ghat; ring
  have hz : ∀ k ∈ Finset.range (d + 1), k ∉ Finset.range (D.r + 2) →
      |(D.Ghat w₂).coeff k| = 0 := by
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := D.Ghat_natDegree w₂; omega),
      abs_zero]
  have hsum : ∑ k ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff k).natAbs : ℤ) =
      l1Z (D.r + 2) (D.Ghat w₂) := by
    calc ∑ k ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff k).natAbs : ℤ)
        = ∑ k ∈ Finset.range (d + 1), |(D.Ghat w₂).coeff k| :=
          Finset.sum_congr rfl fun k _ => (Int.abs_eq_natAbs _).symm
      _ = l1Z (D.r + 2) (D.Ghat w₂) :=
          (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) hz).symm
  have hGLeq : ((D.GL1 w₂ d : ℕ) : ℤ) = 1 + l1Z (D.r + 2) (D.Ghat w₂) := by
    unfold NodeData.GL1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, hsum]
  rw [hGLeq, hG]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ |w₂.2| + |w₂.1|)
  have h5 : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) =
      (|w₂.2| + |w₂.1|) * ∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|) := mul_comm _ _
  rw [h5]
  linarith

theorem exp_four_ge : (33 : ℝ) ≤ exp 4 := by
  have h1 := Real.exp_one_gt_d9
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [h4]; norm_num at h5 ⊢; linarith

theorem exp_three_ge : (8 : ℝ) ≤ exp 3 := by
  have h1 := Real.exp_one_gt_d9
  have h4 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [h4]; norm_num at h5 ⊢; linarith

theorem mul_le_exp_aux {A t : ℝ} (hA : 0 ≤ A) (ht : 2 * A ≤ t) : A * t ≤ Real.exp t := by
  have h0 : 0 ≤ t := by linarith
  have := Real.quadratic_le_exp_of_nonneg h0
  nlinarith [mul_nonneg h0 (sub_nonneg.2 ht)]

/-- **Arithmetic of the box (PDF p. 36)**: `W₀ = ⌊e^{−32(ln ln N)²} W/((d+1)Λ₀ (1+‖G‖₁))⌋`
with `‖G‖₁ ≤ ∏_t(2a*_t)·(2E_q) ≤ L_N(2/3, 0.75)` (Lemma 2.8(3), `ev_prod_bound`) and
`W ≥ e^{7.995Λ_{2/3}}` (Lemma 2.8(2)) give `W₀ ≥ L_N(2/3, 7.1)`, hence the three inequalities; and
`R_min ≤ R_n` since `R_n ≥ W₀ Cⁿ` (the term `i = n` or `i = 0` of the sum). -/
theorem boxW0_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      exp (32 * P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) ∧
      4 * (C.boxN D : ℤ) * max |w₁.1| |w₁.2| ≤ (C.boxW0 D w₂ : ℤ) ∧
      9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) /
        C.boxW0 D w₂ ≤ L23 P.N (-7) ∧
      C.boxRmin D w₁ w₂ ≤ C.boxRn D w₁ w₂ ∧
      exp (33 * P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) ∧
      exp (-33 * P.llN ^ 2) * (P.W : ℝ) /
        (((P.d : ℝ) + 1) * P.Λ0 * (D.GL1 w₂ P.d : ℝ)) ≤ (C.boxW0 D w₂ : ℝ) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset w₁ hw₁ w₂ hw₂
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  have hW := Params.W_ge hP hL
  obtain ⟨-, hE2', hE3'⟩ := Params.E_log hP hL hBq1 hqQ
  have hΛh := abs_le.1 hP.Λ13h_near
  have hU := hL.U
  have hl := hL.lam
  have hll : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hL.lamloglog
  have hll0 : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hw₁B := hBqA w₁ hw₁
  have hw₂B := hBqA w₂ hw₂
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hw₁B
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw₂B
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  -- sizes of `Lambda`'s
  set Lb := Lambda23 (C.P.N : ℝ) with hLbdef
  set Lm := Lambda13 (C.P.N : ℝ) with hLmdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hLmLb : 10 ^ 6 * Lm ≤ Lb := by
    rw [e2]
    nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ Lm)]
  have hULb : U ≤ Lb := by
    rw [e2]
    nlinarith only [mul_nonneg (sub_nonneg.2 (by linarith only [hl] : (1 : ℝ) ≤ Lm))
      (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hLb0 : 0 ≤ Lb := by linarith only [hm]
  have hll32 : 32 * C.P.llN ^ 2 ≤ 0.001 * Lb := by
    have : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll0]
    nlinarith only [this, hll, hLmLb, sq_nonneg C.P.llN, hll0]
  -- `‖G‖₁`
  have hbox := (C.ev_anc_facts hP hL hNH').2.2
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hGL := D.GL1_le w₂ C.d (by omega)
  have hprodZ : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) ≤
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
    refine mul_le_mul (Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)) ?_
      (by positivity) (Finset.prod_nonneg fun t _ => by obtain ⟨b1, b2, b3, b4⟩ := hbox t; omega)
    rw [abs_of_nonneg (show 0 ≤ w₂.2 by omega), abs_of_nonneg (show 0 ≤ w₂.1 by omega)]
    omega
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 1) (by norm_num) (fun _ => w₂)
    (fun _ => ⟨by show 1 ≤ w₂.1; omega, c2⟩)
  have hheq : (∏ s : Fin (D.r + 1), 2 * (Fin.append D.astar (fun _ : Fin 1 => w₂) s).1 : ℤ) =
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [hheq] at hprodev
  have hGLint : ((D.GL1 w₂ C.d : ℕ) : ℤ) ≤
      1 + (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by linarith only [hGL, hprodZ]
  have hGLr : (D.GL1 w₂ C.d : ℝ) ≤ 1 + L23 C.P.N 0.75 := by
    have h1 : (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) ≤
        1 + ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) : ℤ)) : ℝ) := by
      exact_mod_cast hGLint
    have h2 : (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) = ((D.GL1 w₂ C.d : ℕ) : ℝ) := by simp
    linarith only [h1, h2, hprodev]
  have hexp1 : (1 : ℝ) ≤ exp (0.75 * Lb) := one_le_exp (by linarith only [hLb0])
  have hG2 : (D.GL1 w₂ C.d : ℝ) ≤ 2 * exp (0.75 * Lb) := by
    have : L23 C.P.N 0.75 = exp (0.75 * Lb) := rfl
    linarith only [this, hGLr, hexp1]
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  -- `Λ₀`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    exact_mod_cast this
  have hΛ0le : (C.P.Λ0 : ℝ) ≤ 33 * Lm := by
    have h0q : (0 : ℚ) ≤ 32 * C.P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hl]
      have h4 : (0 : ℚ) ≤ C.P.Λ13h := by exact_mod_cast h3
      linarith only [h4]
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (C.P.Λ0 : ℝ) ≤ 32 * ((C.P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith only [h6, hΛh.2, hl]
  have hden0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos (mul_pos (by positivity) (by linarith only [hΛ0one])) (by linarith only [hG1])
  have h66 : 66 * Lb ≤ exp (0.01 * Lb) := by
    have := mul_le_exp_aux (A := 6600) (t := 0.01 * Lb) (by norm_num) (by linarith only [hm])
    linarith only [this]
  have hdenle : ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) ≤ exp (0.761 * Lb) := by
    have h1 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 33 * Lb := by
      have e : ((C.P.d : ℝ) + 1) ≤ U := by linarith only [hd2, hU]
      calc ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ U * (33 * Lm) :=
            mul_le_mul e hΛ0le (by positivity) (by linarith only [hU])
        _ = 33 * Lb := by rw [e2]; ring
    calc ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)
        ≤ (33 * Lb) * (2 * exp (0.75 * Lb)) := mul_le_mul h1 hG2 (by linarith only [hG1])
          (by linarith only [hLb0])
      _ = (66 * Lb) * exp (0.75 * Lb) := by ring
      _ ≤ exp (0.01 * Lb) * exp (0.75 * Lb) := mul_le_mul_of_nonneg_right h66 (exp_pos _).le
      _ = exp (0.76 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (0.761 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
  have hnumge : exp (7.994 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have hs : exp (-0.001 * Lb) ≤ exp (-32 * C.P.llN ^ 2) := exp_le_exp.2 (by linarith only [hll32])
    calc exp (7.994 * Lb) = exp (-0.001 * Lb) * exp (7.995 * Lb) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hs hW (exp_pos _).le (exp_pos _).le
  have hx : exp (7.233 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := by
    rw [le_div_iff₀ hden0]
    calc exp (7.233 * Lb) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))
        ≤ exp (7.233 * Lb) * exp (0.761 * Lb) := mul_le_mul_of_nonneg_left hdenle (exp_pos _).le
      _ = exp (7.994 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := hnumge
  have hW0 : exp (7.2 * Lb) ≤ (C.boxW0 D w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    have h2 : exp (7.2 * Lb) + 1 ≤ exp (7.233 * Lb) := by
      have e1 : exp (7.233 * Lb) = exp (7.2 * Lb) * exp (0.033 * Lb) := by
        rw [← exp_add]; congr 1; ring
      have e2' : 2 ≤ exp (0.033 * Lb) := by
        have := add_one_le_exp (0.033 * Lb); linarith only [this, hm]
      have e3 : 1 ≤ exp (7.2 * Lb) := one_le_exp (by linarith only [hLb0])
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2' (exp_pos (7.2 * Lb)).le
      linarith only [this, e3]
    unfold PolyCtx.boxW0
    linarith only [hfl, h2, hx]
  have hW0pos : (0 : ℝ) < (C.boxW0 D w₂ : ℝ) := lt_of_lt_of_le (exp_pos _) hW0
  -- sizes of `n` and `max(|a|,|b|)`
  have hEle : (C.P.Efun D.q : ℝ) ≤ exp (0.17 * Lb) := by
    have hq0 : (0 : ℝ) < D.q := by exact_mod_cast (by omega : 0 < D.q)
    have hlq : log (D.q : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
    have hE0 : (0 : ℝ) < C.P.Efun D.q := by exact_mod_cast hEq1
    calc (C.P.Efun D.q : ℝ) = exp (log (C.P.Efun D.q : ℝ)) := (exp_log hE0).symm
      _ ≤ exp (0.17 * Lb) := exp_le_exp.2 (by linarith only [hE2', hlq, hq2, hLmLb, hm])
  have hmmE : max |w₁.1| |w₁.2| ≤ (C.P.Efun D.q : ℤ) :=
    max_le (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
  have hmmR : ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ≤ exp (0.17 * Lb) :=
    le_trans (by exact_mod_cast hmmE) hEle
  have hm0 : (0 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by
    exact_mod_cast (le_max_of_le_left (abs_nonneg w₁.1) : (0 : ℤ) ≤ max |w₁.1| |w₁.2|)
  have hnle : C.boxN D ≤ C.d := by omega
  have hnR : (C.boxN D : ℝ) ≤ Lb := by
    have h1 : (C.boxN D : ℝ) ≤ (C.P.d : ℝ) := by exact_mod_cast hnle
    linarith only [h1, hd2, hULb, hm]
  have hn0 : (0 : ℝ) ≤ (C.boxN D : ℝ) := Nat.cast_nonneg _
  have hexp1' : exp (0.001 * Lb) ≤ exp (7.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
  -- the four claims
  have k1 : exp (32 * C.P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) :=
    le_trans (exp_le_exp.2 (by linarith only [hll32])) (hexp1'.trans hW0)
  have k2 : (4 : ℝ) * (C.boxN D : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ≤ C.boxW0 D w₂ := by
    have h4 : 4 * Lb ≤ exp (0.01 * Lb) := by
      have := mul_le_exp_aux (A := 400) (t := 0.01 * Lb) (by norm_num) (by linarith only [hm])
      linarith only [this]
    have hnm := mul_le_mul hnR hmmR hm0 hLb0
    calc (4 : ℝ) * (C.boxN D : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ)
        ≤ 4 * Lb * exp (0.17 * Lb) := by linarith only [hnm]
      _ ≤ exp (0.01 * Lb) * exp (0.17 * Lb) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
      _ = exp (0.18 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (7.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
      _ ≤ _ := hW0
  have k3 : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) /
      C.boxW0 D w₂ ≤ L23 C.P.N (-7) := by
    rw [div_le_iff₀ hW0pos]
    have h5 : 5 * Lb ≤ exp (0.005 * Lb) := by
      have := mul_le_exp_aux (A := 1000) (t := 0.005 * Lb) (by norm_num) (by linarith only [hm])
      linarith only [this]
    have hLsq : 18 * Lb ^ 2 ≤ exp (0.01 * Lb) :=
      calc 18 * Lb ^ 2 ≤ (5 * Lb) * (5 * Lb) := by nlinarith only [sq_nonneg Lb]
        _ ≤ exp (0.005 * Lb) * exp (0.005 * Lb) :=
          mul_le_mul h5 h5 (by linarith only [hLb0]) (exp_pos _).le
        _ = exp (0.01 * Lb) := by rw [← exp_add]; congr 1; ring
    have hnn : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) ≤ 18 * Lb ^ 2 := by
      have h1 := mul_le_mul hnR hnR hn0 hLb0
      have h2 : Lb ≤ Lb ^ 2 := by nlinarith only [hm, hLb0, mul_nonneg hLb0 (sub_nonneg.2 hm)]
      nlinarith only [h1, hnR, h2]
    have hL7 : exp (0.2 * Lb) ≤ L23 C.P.N (-7) * (C.boxW0 D w₂ : ℝ) :=
      calc exp (0.2 * Lb) = exp (-7 * Lb) * exp (7.2 * Lb) := by
            rw [← exp_add]; congr 1; ring
        _ ≤ L23 C.P.N (-7) * (C.boxW0 D w₂ : ℝ) :=
            mul_le_mul_of_nonneg_left hW0 (exp_pos _).le
    calc 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ)
        ≤ 18 * Lb ^ 2 * exp (0.17 * Lb) :=
          mul_le_mul hnn hmmR hm0 (by positivity)
      _ ≤ exp (0.01 * Lb) * exp (0.17 * Lb) := mul_le_mul_of_nonneg_right hLsq (exp_pos _).le
      _ = exp (0.18 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (0.2 * Lb) := exp_le_exp.2 (by linarith only [hLb0])
      _ ≤ _ := hL7
  have k4 : C.boxRmin D w₁ w₂ ≤ C.boxRn D w₁ w₂ := by
    have key : ∃ i ∈ Finset.range (C.boxN D + 1),
        (max |w₁.1| |w₁.2|) ^ C.boxN D = |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) := by
      rcases le_total |w₁.2| |w₁.1| with h | h
      · refine ⟨C.boxN D, Finset.mem_range.2 (by omega), ?_⟩
        rw [max_eq_left h]; simp
      · refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
        rw [max_eq_right h]; simp
    obtain ⟨i, hi, hieq⟩ := key
    have hT : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℤ) =
        (max |w₁.1| |w₁.2|) ^ C.boxN D := by
      rw [Int.toNat_of_nonneg (show 0 ≤ |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) by positivity),
        hieq]
    have hTR : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) =
        ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hT
      simp only [Int.cast_natCast, Int.cast_pow] at this
      exact this
    have hexp0 : exp (-32 * C.P.llN ^ 2) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith only [sq_nonneg C.P.llN])
    unfold PolyCtx.boxRmin PolyCtx.boxRn
    refine (Nat.floor_le_of_le ?_).trans (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun i => (|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat)
        (fun _ _ => Nat.zero_le _) hi))
    simp only [Nat.cast_mul]
    rw [hTR]
    calc exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
          ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D
        ≤ 1 * (C.boxW0 D w₂ : ℝ) * ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
          have : 0 ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := pow_nonneg hm0 _
          nlinarith only [mul_nonneg (sub_nonneg.2 hexp0) (mul_nonneg hW0pos.le this)]
      _ = _ := by ring
  have k5 : exp (33 * C.P.llN ^ 2) ≤ (C.boxW0 D w₂ : ℝ) :=
    (exp_le_exp.2 (by linarith only [hll32, hLb0])).trans hW0
  have k6 : exp (-33 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤ (C.boxW0 D w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
      (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    have h2x : 2 ≤ exp (7.233 * Lb) := by
      have := add_one_le_exp (7.233 * Lb); linarith only [this, hm]
    have hx2 : 2 ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := h2x.trans hx
    have e1 : exp (-C.P.llN ^ 2) ≤ 1 / 2 := by
      rw [exp_neg]
      have h2 : 2 ≤ exp (C.P.llN ^ 2) := by
        nlinarith only [add_one_le_exp (C.P.llN ^ 2), hll0,
          mul_nonneg (sub_nonneg.2 hll0) (sub_nonneg.2 hll0)]
      calc (exp (C.P.llN ^ 2))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 2 := by norm_num
    have e2 : exp (-33 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) =
        exp (-C.P.llN ^ 2) * (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ))) := by
      have : exp (-33 * C.P.llN ^ 2) = exp (-C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
        rw [← exp_add]; congr 1; ring
      rw [this]; ring
    rw [e2]
    unfold PolyCtx.boxW0
    have :=
        mul_le_mul_of_nonneg_right e1
        (by positivity : (0 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)))
    linarith only [this, hfl, hx2]
  refine ⟨k1, ?_, k3, k4, k5, k6⟩
  exact_mod_cast k2


end IntegerFactorization
