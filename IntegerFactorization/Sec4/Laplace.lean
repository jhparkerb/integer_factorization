import IntegerFactorization.Sec3.LatticeBox

/-!
# Definition 4.1 and Lemma 4.2 — the mod-3-pinned discrete Laplace ensemble
(`paper.txt:2288–2590`) — items D4.1, L4.2(1)–(4)

The sampler half of L4.2(2) (`P_alg`, its cost and `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`) is
`lemma_4_2_2_sampler` in `Sec4/Sampler.lean`.
-/

namespace IntegerFactorization

open Real Polynomial

/-- Context of Definition 4.1: parameters, base pair `(g₀, g₁)`, and the coefficients
`h̄₀, …, h̄_{d−1} ∈ {0,1,2}` of the monic irreducible `h₀ ∈ 𝔽₃[X]`. -/
structure PolyCtx where
  P : Params
  g₀ : ℕ
  g₁ : ℕ
  hbar : ℕ → ℕ

namespace PolyCtx

variable (C : PolyCtx)

abbrev d : ℕ := C.P.d
abbrev N : ℕ := C.P.N

/-- `h₀(X) = X^d + ∑_{i<d} h̄ᵢ Xⁱ ∈ 𝔽₃[X]`. -/
noncomputable def h0 : (ZMod 3)[X] :=
  X ^ C.d + ∑ i ∈ Finset.range C.d, C_ (C.hbar i : ZMod 3) * X ^ i
where C_ := Polynomial.C

/-- Hypotheses of Definition 4.1. -/
def Hyp : Prop :=
  BaseHyp C.P C.g₀ C.g₁ ∧ Nat.Coprime (C.g₀ * C.g₁) 3 ∧ (∀ i, C.hbar i < 3) ∧
    Irreducible C.h0

/-- Coefficient vectors `c̃ ∈ ℤ^{d+1}`. -/
abbrev Vec := Fin (C.d + 1) → ℤ

/-- `c̄ = (h̄₀, …, h̄_{d−1}, M + 3W + 1)`. -/
def cbar (i : Fin (C.d + 1)) : ℤ :=
  if (i : ℕ) < C.d then C.hbar i else C.P.M + 3 * C.P.W + 1

/-- `c(c̃) = c̄ + 3c̃`. -/
def coeff (c : C.Vec) (i : Fin (C.d + 1)) : ℤ := C.cbar i + 3 * c i

/-- `f_{c̃}(a, b) = ∑ cᵢ(c̃) aⁱ b^{d−i}`. -/
def f (c : C.Vec) (a b : ℤ) : ℤ := ∑ i, C.coeff c i * a ^ (i : ℕ) * b ^ (C.d - i)

/-- `f_{c̃}(X, 1) ∈ ℤ[X]`. -/
noncomputable def fX (c : C.Vec) : ℤ[X] := ∑ i, Polynomial.C (C.coeff c i) * X ^ (i : ℕ)

/-- `m_N = g₀ g₁⁻¹ mod N`. -/
def mN : ℕ := ((C.g₀ : ZMod C.N) * (C.g₁ : ZMod C.N)⁻¹).val

/-- `r_N = −f₀(g₀,g₁) (3 g₁^d)⁻¹ mod N`. -/
def rN : ℕ := ((-(C.f 0 C.g₀ C.g₁) : ZMod C.N) * ((3 * C.g₁ ^ C.d : ℕ) : ZMod C.N)⁻¹).val

/-- `c̃ ∈ L̃_N`: `∑ c̃ᵢ m_Nⁱ ≡ r_N (mod N)`. -/
def InLN (c : C.Vec) : Prop := ((∑ i, c i * (C.mN : ℤ) ^ (i : ℕ) : ℤ) : ZMod C.N) = C.rN

/-- `‖c̃‖₁`. -/
def l1 (c : C.Vec) : ℕ := ∑ i, (c i).natAbs

/-- `‖c̃‖_∞`. -/
def linf (c : C.Vec) : ℕ := Finset.univ.sup fun i => (c i).natAbs

/-- `B̃ = [−W, W]^{d+1}`. -/
def Bt : Finset C.Vec := Fintype.piFinset fun _ => Finset.Icc (-(C.P.W : ℤ)) C.P.W

open Classical in
/-- `B̃_core = {‖c̃‖₁ ≤ W/4}`, `B̃_mid = {‖c̃‖₁ ≤ W/2}`. -/
noncomputable def Bcore : Finset C.Vec := C.Bt.filter fun c => 4 * C.l1 c ≤ C.P.W
open Classical in
noncomputable def Bmid : Finset C.Vec := C.Bt.filter fun c => 2 * C.l1 c ≤ C.P.W

open Classical in
noncomputable def LNBt : Finset C.Vec := C.Bt.filter C.InLN

/-- `α_Lap = Λ₀ / W`. -/
noncomputable def αLap : ℝ := C.P.Λ0 / C.P.W

open Classical in
/-- `G_Lap(c̃) = exp(−α_Lap ‖c̃‖₁) 1_{c̃ ∈ B̃}`. -/
noncomputable def GLap (c : C.Vec) : ℝ := if c ∈ C.Bt then exp (-C.αLap * C.l1 c) else 0

/-- `Z₀(U) = ∑_{c̃ ∈ U} G_Lap(c̃)`. -/
noncomputable def Z0 (U : Finset C.Vec) : ℝ := ∑ c ∈ U, C.GLap c

/-- `E_{P₀(·|U)}[Ψ]`. -/
noncomputable def E0 (U : Finset C.Vec) (Ψ : C.Vec → ℝ) : ℝ :=
  (∑ c ∈ U, C.GLap c * Ψ c) / C.Z0 U

/-- `P₀(A | U)`. -/
noncomputable def P0 (U A : Finset C.Vec) : ℝ := C.Z0 (U ∩ A) / C.Z0 U

end PolyCtx

/- `lemma_4_2_2_tails` (L4.2(2) global tails) is stated and proved at the end of this file. -/

/-- Data of Lemma 4.2(3): evaluation points `v₁, …, v_R` and an optional special prime
`(q, r_q)` whose condition `f_{c̃}(r_q, 1) ≡ 0 (mod q)` is intersected into the fibers. -/
structure EvalData (C : PolyCtx) where
  R : ℕ
  v : Fin R → ℤ × ℤ
  opt : Option (ℕ × ℕ)

namespace EvalData

variable {C : PolyCtx} (V : EvalData C)

/-- `E(c̃) = (f_{c̃}(v₁), …, f_{c̃}(v_R))`. -/
def E (c : C.Vec) : Fin V.R → ℤ := fun s => C.f c (V.v s).1 (V.v s).2

/-- The optional condition `f_{c̃}(r_q, 1) ≡ 0 (mod q)`. -/
def OptCond (c : C.Vec) : Prop :=
  match V.opt with
  | none => True
  | some (q, rq) => (q : ℤ) ∣ C.f c rq 1

open Classical in
/-- `U_r = {c̃ ∈ B̃ : f_{c̃}(v_s) = w_s (s < r)}` (with the optional condition). For `r = R`
this is the fiber `F_w`. -/
noncomputable def slice (r : ℕ) (w : Fin V.R → ℤ) : Finset C.Vec :=
  C.Bt.filter fun c => (∀ s : Fin V.R, (s : ℕ) < r → V.E c s = w s) ∧ V.OptCond c

/-- Hypotheses of Lemma 4.2(3). -/
def Hyp : Prop :=
  V.R ≤ (C.P.J + 1) / 2 + 3 ∧
    (∀ s t, s ≠ t → (V.v s).1 * (V.v t).2 ≠ (V.v s).2 * (V.v t).1) ∧
    (∀ s, Int.gcd (V.v s).1 (V.v s).2 = 1 ∧ 3 * (V.v s).2 ≤ (V.v s).1 ∧ 3 ≤ 3 * (V.v s).2) ∧
    ((∏ s, (2 * (V.v s).1) : ℤ) : ℝ) ≤ L23 C.N 0.80 ∧
    (∀ s, Int.gcd ((V.v s).1 * C.g₁ - (V.v s).2 * C.g₀) C.N = 1) ∧
    (∀ q rq, V.opt = some (q, rq) → q.Prime ∧ C.P.B < q ∧ q ≤ C.P.Q0 ∧ ¬ q ∣ 3 * C.N ∧ rq < q)

end EvalData

/- `lemma_4_2_3` (L4.2(3)) is stated and proved at the end of this file. -/

/-! ### Shift comparison for the Laplace weight (used by L4.2(4)) -/

namespace PolyCtx
variable (C : PolyCtx)

theorem linf_le_iff {c : C.Vec} {k : ℕ} : C.linf c ≤ k ↔ ∀ i, (c i).natAbs ≤ k := by
  unfold linf; exact Finset.sup_le_iff.trans (by simp)

theorem natAbs_le_linf (c : C.Vec) (i : Fin (C.d + 1)) : (c i).natAbs ≤ C.linf c :=
  (C.linf_le_iff).1 le_rfl i

theorem mem_Bt_iff {c : C.Vec} : c ∈ C.Bt ↔ C.linf c ≤ C.P.W := by
  rw [linf_le_iff]
  unfold Bt
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc]
  omega

theorem linf_add_le (c δ : C.Vec) : C.linf (c + δ) ≤ C.linf c + C.linf δ := by
  rw [linf_le_iff]; intro i
  have := Int.natAbs_add_le (c i) (δ i)
  have := C.natAbs_le_linf c i; have := C.natAbs_le_linf δ i
  simp only [Pi.add_apply]; omega

theorem linf_sub_le (c δ : C.Vec) : C.linf (c - δ) ≤ C.linf c + C.linf δ := by
  rw [linf_le_iff]; intro i
  have := Int.natAbs_sub_le (c i) (δ i)
  have := C.natAbs_le_linf c i; have := C.natAbs_le_linf δ i
  simp only [Pi.sub_apply]; omega

theorem l1_le_linf (δ : C.Vec) : (C.l1 δ : ℝ) ≤ (C.d + 1) * C.linf δ := by
  unfold l1
  have : ∑ i, (δ i).natAbs ≤ ∑ _i : Fin (C.d + 1), C.linf δ :=
    Finset.sum_le_sum fun i _ => C.natAbs_le_linf δ i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact_mod_cast this

theorem l1_add_le (c δ : C.Vec) : C.l1 c ≤ C.l1 (c + δ) + C.l1 δ := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have := Int.natAbs_sub_le (c i + δ i) (δ i)
  simp only [Pi.add_apply, add_sub_cancel_right] at this ⊢; omega

theorem l1_add_le' (c δ : C.Vec) : C.l1 (c + δ) ≤ C.l1 c + C.l1 δ := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  exact Int.natAbs_add_le _ _

theorem GLap_nonneg (c : C.Vec) : 0 ≤ C.GLap c := by
  unfold GLap; split_ifs <;> positivity

theorem αLap_nonneg : 0 ≤ C.αLap := by unfold αLap; positivity

/-- Shift comparison: `G(c) ≤ e^{α ‖δ‖₁} G(c + δ)` when both lie in `B̃`. -/
theorem GLap_shift_le {c δ : C.Vec} (hc : c ∈ C.Bt) (hcδ : c + δ ∈ C.Bt) :
    C.GLap c ≤ exp (C.αLap * C.l1 δ) * C.GLap (c + δ) := by
  unfold GLap
  rw [if_pos hc, if_pos hcδ, ← exp_add]
  apply exp_le_exp.2
  have h := C.l1_add_le' c δ
  have h' : (C.l1 (c + δ) : ℝ) ≤ C.l1 c + C.l1 δ := by exact_mod_cast h
  have := C.αLap_nonneg
  nlinarith

theorem GLap_shift_ge {c δ : C.Vec} (hc : c ∈ C.Bt) (hcδ : c + δ ∈ C.Bt) :
    C.GLap (c + δ) ≤ exp (C.αLap * C.l1 δ) * C.GLap c := by
  unfold GLap
  rw [if_pos hc, if_pos hcδ, ← exp_add]
  apply exp_le_exp.2
  have h := C.l1_add_le c δ
  have h' : (C.l1 c : ℝ) ≤ C.l1 (c + δ) + C.l1 δ := by exact_mod_cast h
  have := C.αLap_nonneg
  nlinarith

/-- One shift: `e^{-ε} Σ GΦ − Z₀(T) ≤ Σ G(c)Φ(c+δ) ≤ e^{ε} Σ GΦ + Z₀(T)`. -/
theorem shift_sum_bounds {U : Finset C.Vec} {δ : C.Vec} {ε : ℝ} (Φ : C.Vec → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc 0 1) (hUB : ∀ c ∈ U, c ∈ C.Bt)
    (hU1 : ∀ c ∈ U, ¬ 8 * C.linf c > 5 * C.P.W → c + δ ∈ U)
    (hU2 : ∀ y ∈ U, ¬ 8 * C.linf y > 5 * C.P.W → y - δ ∈ U)
    (hε : C.αLap * C.l1 δ ≤ ε) :
    ∑ c ∈ U, C.GLap c * Φ (c + δ) ≤
        exp ε * ∑ c ∈ U, C.GLap c * Φ c + C.Z0 (U.filter fun c => 8 * C.linf c > 5 * C.P.W) ∧
    exp (-ε) * ∑ c ∈ U, C.GLap c * Φ c - C.Z0 (U.filter fun c => 8 * C.linf c > 5 * C.P.W) ≤
        ∑ c ∈ U, C.GLap c * Φ (c + δ) := by
  classical
  set p : C.Vec → Prop := fun c => 8 * C.linf c > 5 * C.P.W
  set T := U.filter p
  set U' := U.filter fun c => ¬ p c
  have hG := C.GLap_nonneg
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => (hΦ x).1
  have hΦ1 : ∀ x, Φ x ≤ 1 := fun x => (hΦ x).2
  have hexp : exp (C.αLap * C.l1 δ) ≤ exp ε := exp_le_exp.2 hε
  have hT : ∀ Ψ : C.Vec → ℝ, (∀ x, Ψ x ∈ Set.Icc 0 1) →
      ∑ c ∈ T, C.GLap c * Ψ c ≤ C.Z0 T := by
    intro Ψ hΨ
    unfold Z0
    exact Finset.sum_le_sum fun c _ => by
      have := hG c; have := (hΨ c).2; have := (hΨ c).1; nlinarith
  have hsplit : ∀ Ψ : C.Vec → ℝ, ∑ c ∈ U, C.GLap c * Ψ c =
      ∑ c ∈ T, C.GLap c * Ψ c + ∑ c ∈ U', C.GLap c * Ψ c := fun Ψ =>
    (Finset.sum_filter_add_sum_filter_not U p _).symm
  have hA0 : 0 ≤ ∑ c ∈ T, C.GLap c * Φ c :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hG c) (hΦ0 c)
  constructor
  · -- upper bound
    have h1 : ∑ c ∈ U', C.GLap c * Φ (c + δ) ≤ exp ε * ∑ c ∈ U, C.GLap c * Φ c := by
      calc ∑ c ∈ U', C.GLap c * Φ (c + δ)
          ≤ ∑ c ∈ U', exp ε * (C.GLap (c + δ) * Φ (c + δ)) := by
            apply Finset.sum_le_sum; intro c hc
            rw [Finset.mem_filter] at hc
            have hcB := hUB c hc.1
            have hcδ := hUB _ (hU1 c hc.1 hc.2)
            have hsh := C.GLap_shift_le hcB hcδ
            have := hΦ0 (c + δ)
            have : C.GLap c ≤ exp ε * C.GLap (c + δ) :=
              hsh.trans (mul_le_mul_of_nonneg_right hexp (hG _))
            nlinarith
        _ = exp ε * ∑ y ∈ U'.map (addRightEmbedding δ), C.GLap y * Φ y := by
            rw [Finset.mul_sum, Finset.sum_map]; rfl
        _ ≤ exp ε * ∑ c ∈ U, C.GLap c * Φ c := by
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro y hy
              rw [Finset.mem_map] at hy
              obtain ⟨c, hc, rfl⟩ := hy
              rw [Finset.mem_filter] at hc
              exact hU1 c hc.1 hc.2
            · intro y _ _; exact mul_nonneg (hG y) (hΦ0 y)
    have h2 := hT (fun c => Φ (c + δ)) (fun x => hΦ _)
    rw [hsplit (fun c => Φ (c + δ))]
    linarith
  · -- lower bound
    have h1 : exp (-ε) * ∑ c ∈ U', C.GLap c * Φ c ≤ ∑ c ∈ U, C.GLap c * Φ (c + δ) := by
      calc exp (-ε) * ∑ c ∈ U', C.GLap c * Φ c
          ≤ ∑ y ∈ U', C.GLap (y - δ) * Φ (y - δ + δ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro y hy
            rw [Finset.mem_filter] at hy
            have hyB := hUB y hy.1
            have hy' := hUB _ (hU2 y hy.1 hy.2)
            have h := C.GLap_shift_ge (c := y - δ) (δ := δ) hy' (by simpa using hyB)
            simp only [sub_add_cancel] at h ⊢
            have : exp (-ε) * C.GLap y ≤ C.GLap (y - δ) := by
              rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
              exact h.trans (mul_le_mul_of_nonneg_right hexp (hG _))
            have := hΦ0 y
            nlinarith
        _ = ∑ c ∈ U'.map (addRightEmbedding (-δ)), C.GLap c * Φ (c + δ) := by
            rw [Finset.sum_map]; simp [sub_eq_add_neg]
        _ ≤ ∑ c ∈ U, C.GLap c * Φ (c + δ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro c hc
              rw [Finset.mem_map] at hc
              obtain ⟨y, hy, rfl⟩ := hc
              rw [Finset.mem_filter] at hy
              have := hU2 y hy.1 hy.2
              simpa [sub_eq_add_neg] using this
            · intro y _ _; exact mul_nonneg (hG y) (hΦ0 _)
    have h2 := hT Φ hΦ
    have hsp := hsplit Φ
    have he : exp (-ε) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact le_trans (mul_nonneg C.αLap_nonneg (by positivity)) hε
    have he0 := exp_pos (-ε)
    have : exp (-ε) * ∑ c ∈ T, C.GLap c * Φ c ≤ C.Z0 T := by nlinarith
    nlinarith

end PolyCtx

open Classical in
/-- **L4.2(4)** multiplicative Laplace sub-averaging. The random shift `δ` has law `μ`
(finitely supported, nonnegative, total mass `1`) on `L ∩ [−Δ, Δ]^{d+1}`. -/
theorem lemma_4_2_4 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (cstar : C.Vec) (L : AddSubgroup C.Vec) (εtail : ℝ) (Δ : ℕ) (μ : C.Vec →₀ ℝ),
      let U := C.Bt.filter fun c => c - cstar ∈ L
      0 ≤ εtail → C.Z0 (U.filter fun c => 8 * C.linf c > 5 * P.W) ≤ εtail * C.Z0 U →
      (∀ δ ∈ μ.support, δ ∈ L ∧ C.linf δ ≤ Δ) → (∀ δ, 0 ≤ μ δ) → μ.sum (fun _ m => m) = 1 →
      1 ≤ Δ → 8 * Δ ≤ P.W →
      let εlip : ℝ := (P.d + 1) * P.Λ0 * Δ / P.W
      εlip ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc 0 1) →
        exp (-εlip) * C.E0 U Φ - εtail ≤ μ.sum (fun δ m => m * C.E0 U (fun c => Φ (c + δ))) ∧
        μ.sum (fun δ m => m * C.E0 U (fun c => Φ (c + δ))) ≤ exp εlip * C.E0 U Φ + εtail := by
  refine ⟨0, fun P _ _ => ?_⟩
  intro C hCP _ cstar L εtail Δ μ U hε0 htail hsupp hμ0 hμ1 hΔ1 hΔW εlip _ Φ hΦ
  subst hCP
  set T := C.Z0 (U.filter fun c => 8 * C.linf c > 5 * C.P.W)
  have hW0 : (0 : ℝ) < C.P.W := by
    have : 0 < C.P.W := by omega
    exact_mod_cast this
  -- per-shift bounds
  have hper : ∀ δ ∈ μ.support,
      ∑ c ∈ U, C.GLap c * Φ (c + δ) ≤ exp εlip * ∑ c ∈ U, C.GLap c * Φ c + T ∧
      exp (-εlip) * ∑ c ∈ U, C.GLap c * Φ c - T ≤ ∑ c ∈ U, C.GLap c * Φ (c + δ) := by
    intro δ hδ
    obtain ⟨hδL, hδΔ⟩ := hsupp δ hδ
    apply C.shift_sum_bounds Φ hΦ
    · intro c hc; exact (Finset.mem_filter.1 hc).1
    · intro c hc hnot
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨C.mem_Bt_iff.2 ?_, ?_⟩
      · have := C.linf_add_le c δ; push Not at hnot; omega
      · rw [show c + δ - cstar = (c - cstar) + δ by abel]; exact L.add_mem hc.2 hδL
    · intro y hy hnot
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨C.mem_Bt_iff.2 ?_, ?_⟩
      · have := C.linf_sub_le y δ; push Not at hnot; omega
      · rw [show y - δ - cstar = (y - cstar) - δ by abel]; exact L.sub_mem hy.2 hδL
    · have h1 := C.l1_le_linf δ
      have h2 : (C.linf δ : ℝ) ≤ Δ := by exact_mod_cast hδΔ
      have hα : C.αLap = C.P.Λ0 / C.P.W := rfl
      simp only [εlip, hα]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hW0]
      have : (C.l1 δ : ℝ) ≤ (C.d + 1) * Δ := h1.trans (by gcongr)
      have hΛ : (0 : ℝ) ≤ C.P.Λ0 := by positivity
      calc (C.P.Λ0 : ℝ) * C.l1 δ ≤ C.P.Λ0 * ((C.d + 1) * Δ) := mul_le_mul_of_nonneg_left this hΛ
        _ = _ := by ring
  have hsum : ∀ K : ℝ, μ.sum (fun _ m => m * K) = K := by
    intro K
    unfold Finsupp.sum at hμ1 ⊢
    rw [← Finset.sum_mul, hμ1, one_mul]
  have hZ0 : 0 ≤ C.Z0 U := Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  rcases eq_or_lt_of_le hZ0 with hZ | hZ
  · -- empty-weight slice: all expectations are `0`
    have h0 : ∀ Ψ, C.E0 U Ψ = 0 := fun Ψ => by unfold PolyCtx.E0; rw [← hZ, div_zero]
    simp only [h0, mul_zero]
    unfold Finsupp.sum; simp only [Finset.sum_const_zero]
    constructor <;> linarith
  have hT : T / C.Z0 U ≤ εtail := by rw [div_le_iff₀ hZ]; exact htail
  constructor
  · calc exp (-εlip) * C.E0 U Φ - εtail = μ.sum (fun _ m => m * (exp (-εlip) * C.E0 U Φ - εtail)) :=
          (hsum _).symm
      _ ≤ _ := by
          unfold Finsupp.sum
          apply Finset.sum_le_sum; intro δ hδ
          apply mul_le_mul_of_nonneg_left _ (hμ0 δ)
          have := (hper δ hδ).2
          unfold PolyCtx.E0
          rw [mul_div_assoc', le_div_iff₀ hZ, sub_mul, div_mul_cancel₀ _ hZ.ne']
          have : εtail * C.Z0 U ≥ T := htail
          linarith
  · calc μ.sum (fun δ m => m * C.E0 U (fun c => Φ (c + δ)))
        ≤ μ.sum (fun _ m => m * (exp εlip * C.E0 U Φ + εtail)) := by
          unfold Finsupp.sum
          apply Finset.sum_le_sum; intro δ hδ
          apply mul_le_mul_of_nonneg_left _ (hμ0 δ)
          have := (hper δ hδ).1
          unfold PolyCtx.E0
          rw [mul_div_assoc', div_le_iff₀ hZ, add_mul, div_mul_cancel₀ _ hZ.ne']
          have : εtail * C.Z0 U ≥ T := htail
          linarith
      _ = _ := hsum _

/-! ### L4.2(2) tails and L4.2(3): helper lemmas -/

theorem L13_pos (x c : ℝ) : 0 < L13 x c := exp_pos _

theorem L13_mono_arg {x a b : ℝ} (hΛ : 0 ≤ Lambda13 x) (h : a ≤ b) : L13 x a ≤ L13 x b :=
  exp_le_exp.2 (mul_le_mul_of_nonneg_right h hΛ)

/-- `L_x(1/3, b) ≤ 1/8` for `b ≤ -1` once `Λ_{1/3}(x) ≥ 10`. -/
theorem L13_small {x b : ℝ} (hΛ : 10 ≤ Lambda13 x) (hb : b ≤ -1) : L13 x b ≤ 1 / 8 := by
  unfold L13
  have h1 : b * Lambda13 x ≤ -10 := by nlinarith
  have h2 : exp (b * Lambda13 x) ≤ exp (-10) := exp_le_exp.2 h1
  have h3 : (11 : ℝ) ≤ exp 10 := by have := add_one_le_exp (10 : ℝ); linarith
  have h4 : exp (-10) = (exp 10)⁻¹ := exp_neg 10
  have h5 : (exp 10)⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem L13_le_frac {x a b : ℝ} (hΛ : 10 ≤ Lambda13 x) (hab : b ≤ a - 1) :
    L13 x b ≤ L13 x a / 8 := by
  have h0 : 0 ≤ Lambda13 x := by linarith
  have h1 : L13 x b ≤ L13 x (a + -1) := L13_mono_arg h0 (by linarith)
  rw [← L13_mul] at h1
  have h2 := L13_small hΛ (show (-1 : ℝ) ≤ -1 by norm_num)
  have h3 : 0 ≤ L13 x a := (L13_pos _ _).le
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- Algebra of the tail transfer: `N S ≤ 2 s + L₂ X`, `s ≤ L₁ X`, `X ≤ 2 N Y` give `S ≤ L Y`. -/
theorem assemble_ratio {n X Y S s L L1 L2 : ℝ} (hn : 0 < n) (hX : 0 < X) (hL : 0 ≤ L)
    (hY : X ≤ 2 * n * Y) (hs : s ≤ L1 * X) (hS : n * S ≤ 2 * s + L2 * X)
    (hL1 : L1 ≤ L / 8) (hL2 : L2 ≤ L / 8) : S ≤ L * Y := by
  have hY0 : 0 < Y := by
    by_contra h; push_neg at h
    nlinarith [mul_nonneg hn.le (neg_nonneg.2 h)]
  have h1 : s ≤ L / 8 * X := hs.trans (mul_le_mul_of_nonneg_right hL1 hX.le)
  have h2 : L2 * X ≤ L / 8 * X := mul_le_mul_of_nonneg_right hL2 hX.le
  have h3 : L * X ≤ L * (2 * n * Y) := mul_le_mul_of_nonneg_left hY hL
  have h4 : n * S ≤ n * (L * Y) := by
    nlinarith [mul_nonneg (mul_nonneg hn.le hL) hY0.le]
  exact le_of_mul_le_mul_left h4 hn

namespace PolyCtx

variable (C : PolyCtx)

theorem zero_mem_Bt : (0 : C.Vec) ∈ C.Bt :=
  C.mem_Bt_iff.2 (C.linf_le_iff.2 fun i => by simp)

theorem GLap_pos {c : C.Vec} (hc : c ∈ C.Bt) : 0 < C.GLap c := by
  unfold GLap; rw [if_pos hc]; exact exp_pos _

theorem Z0_nonneg (U : Finset C.Vec) : 0 ≤ C.Z0 U :=
  Finset.sum_nonneg fun c _ => C.GLap_nonneg c

theorem Z0_mono {U V : Finset C.Vec} (h : U ⊆ V) : C.Z0 U ≤ C.Z0 V :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun c _ _ => C.GLap_nonneg c

theorem Z0_pos {U : Finset C.Vec} {c : C.Vec} (hcU : c ∈ U) (hc : c ∈ C.Bt) : 0 < C.Z0 U := by
  unfold Z0
  exact lt_of_lt_of_le (C.GLap_pos hc)
    (Finset.single_le_sum (f := C.GLap) (fun c _ => C.GLap_nonneg c) hcU)

theorem Z0_Bt_pos : 0 < C.Z0 C.Bt := C.Z0_pos C.zero_mem_Bt C.zero_mem_Bt

theorem linf_le_l1 (c : C.Vec) : C.linf c ≤ C.l1 c := by
  rw [linf_le_iff]; intro i
  unfold l1
  exact Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem Bcore_subset_Bmid : C.Bcore ⊆ C.Bmid := by
  intro c hc
  rw [Bcore, Finset.mem_filter] at hc
  obtain ⟨hcB, hc4⟩ := hc
  rw [Bmid, Finset.mem_filter]
  exact ⟨hcB, by omega⟩

end PolyCtx

/-! #### L4.2(2): analytic steps (sorried) -/

/-- Markov bound for `P₀`: `P₀(‖c̃‖₁ > 0.24 W) ≤ L_N(1/3, −3.5)` (`paper.txt:2437–2440`). -/
theorem tail_P0_l1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 (C.Bt.filter fun c => 24 * P.W < 100 * C.l1 c) ≤ L13 P.N (-7 / 2) * C.Z0 C.Bt := by
  sorry

/-- `P₀(‖c̃‖_∞ > W/2) ≤ L_N(1/3, −15)` (`paper.txt:2440–2441`). -/
theorem tail_P0_linf : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 (C.Bt.filter fun c => P.W < 2 * C.linf c) ≤ L13 P.N (-15) * C.Z0 C.Bt := by
  sorry

/-- `Z₀(L̃_N ∩ B̃) = (1 + o(1)) Z₀(B̃)/N` (tiling by `c̃ + P_{d+1}`; `paper.txt:2441–2446`),
weakened to a factor `2`. -/
theorem LN_mass : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 C.Bt ≤ 2 * P.N * C.Z0 C.LNBt := by
  sorry

/-- Tile comparison for the `ℓ¹`-tail set: `N Z₀(L̃_N ∩ {‖·‖₁ > W/4}) ≤ 2 Z₀(B̃ ∩ {‖·‖₁ > 0.24W})
+ L_N(1/3, −30) Z₀(B̃)` (`paper.txt:2441–2446`). -/
theorem LN_tail_l1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    P.N * C.Z0 (C.LNBt.filter fun c => P.W < 4 * C.l1 c) ≤
      2 * C.Z0 (C.Bt.filter fun c => 24 * P.W < 100 * C.l1 c) + L13 P.N (-30) * C.Z0 C.Bt := by
  sorry

/-- Tile comparison for the `ℓ^∞`-tail set (`paper.txt:2446–2447`). -/
theorem LN_tail_linf : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    P.N * C.Z0 (C.LNBt.filter fun c => 8 * C.linf c > 5 * P.W) ≤
      2 * C.Z0 (C.Bt.filter fun c => P.W < 2 * C.linf c) + L13 P.N (-30) * C.Z0 C.Bt := by
  sorry

/-- **L4.2(2)**, global tails of `P₀` and `P_Lap`. -/
theorem lemma_4_2_2_tails : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.P0 C.Bt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt.filter fun c => 8 * C.linf c > 5 * P.W) ≤ L13 P.N (-5) := by
  obtain ⟨N₀, hN₀⟩ := (((tail_P0_l1.and tail_P0_linf).and LN_mass).and LN_tail_l1).and
    LN_tail_linf
  obtain ⟨N₁, hN₁⟩ : EvParams fun P => 10 ≤ Lambda13 P.N := EvParams.of_eventually (by
    filter_upwards [eventually_Lambda13_ge 10] with N hN P hPN _
    subst hPN; exact hN)
  refine ⟨max N₀ N₁, fun P hS hN => ?_⟩
  intro C hCP hHyp
  subst hCP
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hN₀ C.P hS (le_trans (le_max_left _ _) hN)
  have h1 := h1 C rfl hHyp
  have h2 := h2 C rfl hHyp
  have h3 := h3 C rfl hHyp
  have h4 := h4 C rfl hHyp
  have h5 := h5 C rfl hHyp
  have hΛ := hN₁ C.P hS (le_trans (le_max_right _ _) hN)
  have hΛ0 : 0 ≤ Lambda13 C.P.N := by linarith
  have hN0 : (0 : ℝ) < C.P.N := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hS.N_gt
  have hX := C.Z0_Bt_pos
  have hY : 0 < C.Z0 C.LNBt := by
    by_contra h; push_neg at h
    nlinarith [mul_nonneg hN0.le (neg_nonneg.2 h)]
  -- the set `B̃ \ B̃_core` lies in `{‖·‖₁ > 0.24 W}`
  have hsub1 : C.Bt ∩ (C.Bt \ C.Bcore) ⊆ C.Bt.filter fun c => 24 * C.P.W < 100 * C.l1 c := by
    intro c hc
    rw [Finset.mem_inter, Finset.mem_sdiff] at hc
    obtain ⟨hcB, -, hnc⟩ := hc
    refine Finset.mem_filter.2 ⟨hcB, ?_⟩
    have : ¬ (4 * C.l1 c ≤ C.P.W) := fun h => hnc (by
      rw [PolyCtx.Bcore]; exact Finset.mem_filter.2 ⟨hcB, h⟩)
    omega
  have hsub2 : C.LNBt ∩ (C.Bt \ C.Bcore) ⊆ C.LNBt.filter fun c => C.P.W < 4 * C.l1 c := by
    intro c hc
    rw [Finset.mem_inter, Finset.mem_sdiff] at hc
    obtain ⟨hcL, hcB, hnc⟩ := hc
    refine Finset.mem_filter.2 ⟨hcL, ?_⟩
    have : ¬ (4 * C.l1 c ≤ C.P.W) := fun h => hnc (by
      rw [PolyCtx.Bcore]; exact Finset.mem_filter.2 ⟨hcB, h⟩)
    omega
  have hsub3 : C.LNBt ∩ (C.Bt.filter fun c => 8 * C.linf c > 5 * C.P.W) ⊆
      C.LNBt.filter fun c => 8 * C.linf c > 5 * C.P.W := by
    intro c hc
    rw [Finset.mem_inter] at hc
    exact Finset.mem_filter.2 ⟨hc.1, (Finset.mem_filter.1 hc.2).2⟩
  have hLnn : ∀ a : ℝ, 0 ≤ L13 C.P.N a := fun a => (L13_pos _ _).le
  refine ⟨?_, ?_, ?_⟩
  · unfold PolyCtx.P0
    rw [div_le_iff₀ hX]
    calc C.Z0 (C.Bt ∩ (C.Bt \ C.Bcore)) ≤ C.Z0 (C.Bt.filter fun c => 24 * C.P.W < 100 * C.l1 c) :=
          C.Z0_mono hsub1
      _ ≤ L13 C.P.N (-7 / 2) * C.Z0 C.Bt := h1
      _ ≤ L13 C.P.N (-5 / 2) * C.Z0 C.Bt :=
          mul_le_mul_of_nonneg_right (L13_mono_arg hΛ0 (by norm_num)) hX.le
  · unfold PolyCtx.P0
    rw [div_le_iff₀ hY]
    refine assemble_ratio (n := (C.P.N : ℝ)) (X := C.Z0 C.Bt)
      (s := C.Z0 (C.Bt.filter fun c => 24 * C.P.W < 100 * C.l1 c))
      (L1 := L13 C.P.N (-7 / 2)) (L2 := L13 C.P.N (-30))
      hN0 hX (hLnn _) h3 h1 ?_ (L13_le_frac hΛ (by norm_num)) (L13_le_frac hΛ (by norm_num))
    exact (mul_le_mul_of_nonneg_left (C.Z0_mono hsub2) hN0.le).trans h4
  · unfold PolyCtx.P0
    rw [div_le_iff₀ hY]
    refine assemble_ratio (n := (C.P.N : ℝ)) (X := C.Z0 C.Bt)
      (s := C.Z0 (C.Bt.filter fun c => C.P.W < 2 * C.linf c))
      (L1 := L13 C.P.N (-15)) (L2 := L13 C.P.N (-30))
      hN0 hX (hLnn _) h3 h2 ?_ (L13_le_frac hΛ (by norm_num)) (L13_le_frac hΛ (by norm_num))
    exact (mul_le_mul_of_nonneg_left (C.Z0_mono hsub3) hN0.le).trans h5

/-! ### L4.2(3): helper lemmas and sorried analytic steps -/

namespace EvalData

variable {C : PolyCtx} (V : EvalData C)

theorem mem_slice {r : ℕ} {w : Fin V.R → ℤ} {c : C.Vec} :
    c ∈ V.slice r w ↔ c ∈ C.Bt ∧ (∀ s : Fin V.R, (s : ℕ) < r → V.E c s = w s) ∧ V.OptCond c := by
  unfold slice
  rw [Finset.mem_filter]

/-- The fiber `F_x` meets `B̃_mid`. -/
def good (x : Fin V.R → ℤ) : Prop := (V.slice V.R x ∩ C.Bmid).Nonempty

end EvalData

/-- **L4.2(3)(a)**, first part, for every initial segment of the evaluation points
(`paper.txt:2517–2524`; the hypotheses of `EvalData.Hyp` are monotone in `R`). -/
theorem fiber_tail_mid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bcore).Nonempty →
        C.Z0 (V.slice r w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice r w) := by
  sorry

/-- **L4.2(3)(b)**, for every initial segment of the evaluation points
(`paper.txt:2525–2538`). -/
theorem fiber_decouple : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bmid).Nonempty →
        |C.Z0 (V.slice r w ∩ C.LNBt) - C.Z0 (V.slice r w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice r w) / P.N := by
  sorry

/-! #### Expectation transfer (L4.2(3)(c)) from (a) and (b) -/

/-- Fiberwise decomposition of a weighted sum. -/
theorem sum_fiber_weighted {α β : Type*} [DecidableEq β] (U : Finset α) (T : Finset β) (e : α → β)
    (hmap : ∀ c ∈ U, e c ∈ T) (g : α → ℝ) (ψ : β → ℝ) :
    ∑ c ∈ U, g c * ψ (e c) = ∑ x ∈ T, (∑ c ∈ U with e c = x, g c) * ψ x :=
  calc ∑ c ∈ U, g c * ψ (e c)
      = ∑ x ∈ T, ∑ c ∈ U with e c = x, g c * ψ (e c) :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]

theorem abs_div_bounds {a b n ε : ℝ} (hn : 0 < n) (h : |a - b / n| ≤ ε * b / n) :
    (1 - ε) * b ≤ n * a ∧ n * a ≤ (1 + ε) * b := by
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (1 - ε) * b / n = b / n - ε * b / n := by ring
  have e2 : (1 + ε) * b / n = b / n + ε * b / n := by ring
  have h3 : (1 - ε) * b / n ≤ a := by linarith
  have h4 : a ≤ (1 + ε) * b / n := by linarith
  rw [div_le_iff₀ hn] at h3
  rw [le_div_iff₀ hn] at h4
  constructor <;> nlinarith

/-- Pure-real core of the transfer estimate. -/
theorem real_core {E Z S ZL SL Zg Zb ZLg ZLb Sg Sb SLg SLb n ε : ℝ}
    (hn : 0 < n) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 5) (hZ : 0 < Z) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hSE : S = E * Z)
    (hZs : Z = Zg + Zb) (hZLs : ZL = ZLg + ZLb) (hSs : S = Sg + Sb) (hSLs : SL = SLg + SLb)
    (hZb0 : 0 ≤ Zb) (hZb : Zb ≤ ε * Z) (hSb0 : 0 ≤ Sb) (hSbZb : Sb ≤ Zb)
    (hSLb0 : 0 ≤ SLb) (hSLbZLb : SLb ≤ ZLb) (hSLg0 : 0 ≤ SLg)
    (g1 : (1 - ε) * Zg ≤ n * ZLg) (g2 : (1 - ε) * Sg ≤ n * SLg) (g3 : n * SLg ≤ (1 + ε) * Sg)
    (hU1 : (1 - ε) * Z ≤ n * ZL) (hU2 : n * ZL ≤ (1 + ε) * Z) :
    |SL / ZL - E| ≤ 2 * ε * E + 5 * ε := by
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hZg : (1 - ε) * Z ≤ Zg := by nlinarith
  have hZLb : n * ZLb ≤ 3 * ε * Z := by
    have h1 : (1 - ε) * ((1 - ε) * Z) ≤ (1 - ε) * Zg := mul_le_mul_of_nonneg_left hZg h1ε
    have h2 : 0 ≤ ε ^ 2 * Z := mul_nonneg (sq_nonneg ε) hZ.le
    have h3 : n * ZL = n * ZLg + n * ZLb := by rw [hZLs]; ring
    nlinarith
  have hSLb : n * SLb ≤ 3 * ε * Z := (mul_le_mul_of_nonneg_left hSLbZLb hn.le).trans hZLb
  have hZLpos : 0 < ZL := by
    by_contra h; push_neg at h
    have h1 : 0 < (1 - ε) * Z := mul_pos (by linarith) hZ
    nlinarith [mul_nonneg hn.le (neg_nonneg.2 h)]
  have hSg : Sg ≤ S := by linarith
  have hsum : n * SL = n * SLg + n * SLb := by rw [hSLs]; ring
  have hup : n * SL ≤ (1 + ε) * S + 3 * ε * Z := by
    have : (1 + ε) * Sg ≤ (1 + ε) * S := mul_le_mul_of_nonneg_left hSg (by linarith)
    linarith
  have hlow : (1 - ε) * (S - ε * Z) ≤ n * SL := by
    have h1 : (1 - ε) * (S - ε * Z) ≤ (1 - ε) * Sg :=
      mul_le_mul_of_nonneg_left (by linarith) h1ε
    have : 0 ≤ n * SLb := mul_nonneg hn.le hSLb0
    linarith
  have hSL0 : 0 ≤ SL := by rw [hSLs]; linarith
  subst hSE
  rw [abs_le]
  constructor
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 - 2 * ε) * E - 5 * ε := ⟨_, rfl⟩
    have hge : Y ≤ SL / ZL := by
      rcases le_or_gt Y 0 with hY0 | hY0
      · exact hY0.trans (div_nonneg hSL0 hZLpos.le)
      · rw [le_div_iff₀ hZLpos]
        have key1 : (1 + ε) * Y ≤ (1 - ε) * (E - ε) := by
          rw [hY]
          nlinarith [mul_nonneg (mul_nonneg hε0 hε0) hE0, mul_nonneg hε0 hε0]
        have h5 : (1 + ε) * Y * Z ≤ (1 - ε) * (E - ε) * Z :=
          mul_le_mul_of_nonneg_right key1 hZ.le
        have h6 : Y * (n * ZL) ≤ Y * ((1 + ε) * Z) := mul_le_mul_of_nonneg_left hU2 hY0.le
        have h7 : n * (Y * ZL) ≤ n * SL := by nlinarith
        exact le_of_mul_le_mul_left h7 hn
    linarith
  · obtain ⟨X, hX⟩ : ∃ X, X = (1 + 2 * ε) * E + 5 * ε := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; nlinarith [mul_nonneg hε0 hE0]
    have hle : SL / ZL ≤ X := by
      rw [div_le_iff₀ hZLpos]
      have key2 : (1 + ε) * E + 3 * ε ≤ (1 - ε) * X := by
        rw [hX]
        have h2 : 0 ≤ 2 - 2 * ε * E - 5 * ε := by
          nlinarith [mul_le_mul_of_nonneg_left hE1 hε0]
        nlinarith [mul_nonneg hε0 h2]
      have h5 : ((1 + ε) * E + 3 * ε) * Z ≤ (1 - ε) * X * Z :=
        mul_le_mul_of_nonneg_right key2 hZ.le
      have h6 : X * ((1 - ε) * Z) ≤ X * (n * ZL) := mul_le_mul_of_nonneg_left hU1 hX0
      have h7 : n * SL ≤ n * (X * ZL) := by nlinarith
      exact le_of_mul_le_mul_left h7 hn
    linarith

/-- The abstract fiber-transfer estimate (`paper.txt:2539–2551`). -/
theorem fiber_transfer_abstract {β : Type*} (T : Finset β) (A L ψ : β → ℝ) (good : β → Prop)
    [DecidablePred good] (n ε : ℝ) (hn : 0 < n) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 5)
    (hA : ∀ x ∈ T, 0 ≤ A x) (hL : ∀ x ∈ T, 0 ≤ L x)
    (hZ : 0 < ∑ x ∈ T, A x) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hbad : ∑ x ∈ T.filter (fun x => ¬ good x), A x ≤ ε * ∑ x ∈ T, A x)
    (hgood : ∀ x ∈ T, good x → |L x - A x / n| ≤ ε * A x / n)
    (hU : |∑ x ∈ T, L x - (∑ x ∈ T, A x) / n| ≤ ε * (∑ x ∈ T, A x) / n) :
    |(∑ x ∈ T, L x * ψ x) / (∑ x ∈ T, L x) - (∑ x ∈ T, A x * ψ x) / (∑ x ∈ T, A x)| ≤
      2 * ε * ((∑ x ∈ T, A x * ψ x) / (∑ x ∈ T, A x)) + 5 * ε := by
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψ x).1
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x => (hψ x).2
  have hAψ : ∀ x ∈ T, A x * ψ x ≤ A x := fun x hx => by
    nlinarith [mul_nonneg (hA x hx) (sub_nonneg.2 (hψ1 x))]
  have hLψ : ∀ x ∈ T, L x * ψ x ≤ L x := fun x hx => by
    nlinarith [mul_nonneg (hL x hx) (sub_nonneg.2 (hψ1 x))]
  have hTg_sub : T.filter good ⊆ T := Finset.filter_subset _ _
  have hTb_sub : T.filter (fun x => ¬ good x) ⊆ T := Finset.filter_subset _ _
  have hsplit : ∀ g : β → ℝ, ∑ x ∈ T, g x =
      ∑ x ∈ T.filter good, g x + ∑ x ∈ T.filter (fun x => ¬ good x), g x := fun g =>
    (Finset.sum_filter_add_sum_filter_not T good g).symm
  have hgood' : ∀ x ∈ T.filter good, (1 - ε) * A x ≤ n * L x ∧ n * L x ≤ (1 + ε) * A x :=
    fun x hx => by
      obtain ⟨hxT, hxg⟩ := Finset.mem_filter.1 hx
      exact abs_div_bounds hn (hgood x hxT hxg)
  have g1 : (1 - ε) * ∑ x ∈ T.filter good, A x ≤ n * ∑ x ∈ T.filter good, L x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (hgood' x hx).1
  have g2 : (1 - ε) * ∑ x ∈ T.filter good, A x * ψ x ≤ n * ∑ x ∈ T.filter good, L x * ψ x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (hgood' x hx).1 (hψ0 x)
    nlinarith [this]
  have g3 : n * ∑ x ∈ T.filter good, L x * ψ x ≤ (1 + ε) * ∑ x ∈ T.filter good, A x * ψ x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (hgood' x hx).2 (hψ0 x)
    nlinarith [this]
  obtain ⟨hU1, hU2⟩ := abs_div_bounds hn hU
  have hZb0 : 0 ≤ ∑ x ∈ T.filter (fun x => ¬ good x), A x :=
    Finset.sum_nonneg fun x hx => hA x (hTb_sub hx)
  have hE0 : 0 ≤ (∑ x ∈ T, A x * ψ x) / ∑ x ∈ T, A x :=
    div_nonneg (Finset.sum_nonneg fun x hx => mul_nonneg (hA x hx) (hψ0 x)) hZ.le
  have hE1 : (∑ x ∈ T, A x * ψ x) / ∑ x ∈ T, A x ≤ 1 := by
    rw [div_le_one hZ]
    exact Finset.sum_le_sum hAψ
  have hSE : ∑ x ∈ T, A x * ψ x =
      (∑ x ∈ T, A x * ψ x) / (∑ x ∈ T, A x) * ∑ x ∈ T, A x :=
    (div_mul_cancel₀ _ hZ.ne').symm
  exact real_core hn hε0 hε hZ hE0 hE1 hSE (hsplit A) (hsplit L) (hsplit fun x => A x * ψ x)
    (hsplit fun x => L x * ψ x) hZb0 hbad
    (Finset.sum_nonneg fun x hx => mul_nonneg (hA x (hTb_sub hx)) (hψ0 x))
    (Finset.sum_le_sum fun x hx => hAψ x (hTb_sub hx))
    (Finset.sum_nonneg fun x hx => mul_nonneg (hL x (hTb_sub hx)) (hψ0 x))
    (Finset.sum_le_sum fun x hx => hLψ x (hTb_sub hx))
    (Finset.sum_nonneg fun x hx => mul_nonneg (hL x (hTg_sub hx)) (hψ0 x))
    g1 g2 g3 hU1 hU2

/-- L4.2(3)(c) from (a) and (b). -/
theorem transfer_c (C : PolyCtx) (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (n ε : ℝ)
    (hn : 0 < n) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 5)
    (hne : (V.slice r w ∩ C.Bcore).Nonempty)
    (ha : C.Z0 (V.slice r w \ C.Bmid) ≤ ε * C.Z0 (V.slice r w))
    (hb : ∀ (r' : ℕ) (w' : Fin V.R → ℤ), r' ≤ V.R → (V.slice r' w' ∩ C.Bmid).Nonempty →
      |C.Z0 (V.slice r' w' ∩ C.LNBt) - C.Z0 (V.slice r' w') / n| ≤
        ε * C.Z0 (V.slice r' w') / n)
    (hr : r ≤ V.R) (φ : (Fin V.R → ℤ) → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    |C.E0 (V.slice r w ∩ C.LNBt) (φ ∘ V.E) - C.E0 (V.slice r w) (φ ∘ V.E)| ≤
      2 * ε * C.E0 (V.slice r w) (φ ∘ V.E) + 5 * ε := by
  classical
  have hmap : ∀ c ∈ V.slice r w, V.E c ∈ (V.slice r w).image V.E :=
    fun c hc => Finset.mem_image_of_mem _ hc
  have hmapL : ∀ c ∈ V.slice r w ∩ C.LNBt, V.E c ∈ (V.slice r w).image V.E :=
    fun c hc => hmap c (Finset.mem_inter.1 hc).1
  obtain ⟨A, hA_def⟩ : ∃ A : (Fin V.R → ℤ) → ℝ,
      ∀ x, A x = ∑ c ∈ (V.slice r w) with V.E c = x, C.GLap c := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : (Fin V.R → ℤ) → ℝ,
      ∀ x, L x = ∑ c ∈ (V.slice r w ∩ C.LNBt) with V.E c = x, C.GLap c := ⟨_, fun _ => rfl⟩
  -- fibers of `U` are the slices with `r = R`
  have fiber_eq : ∀ x ∈ (V.slice r w).image V.E,
      (V.slice r w).filter (fun c => V.E c = x) = V.slice V.R x := by
    intro x hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hx
    ext c
    rw [Finset.mem_filter, V.mem_slice, V.mem_slice]
    constructor
    · rintro ⟨⟨hB, hw, ho⟩, hE⟩
      exact ⟨hB, fun s _ => by rw [hE], ho⟩
    · rintro ⟨hB, hw, ho⟩
      refine ⟨⟨hB, fun s hs => ?_, ho⟩, funext fun s => hw s s.2⟩
      exact (hw s s.2).trans ((V.mem_slice.1 hc').2.1 s hs)
  have fiber_eq_LN : ∀ x ∈ (V.slice r w).image V.E,
      (V.slice r w ∩ C.LNBt).filter (fun c => V.E c = x) = V.slice V.R x ∩ C.LNBt := by
    intro x hx
    have h := fiber_eq x hx
    ext c
    have h' := Finset.ext_iff.1 h c
    rw [Finset.mem_filter, Finset.mem_filter] at h'
    rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hU, hL⟩, hE⟩
      exact ⟨h'.1 ⟨hU, hE⟩, hL⟩
    · rintro ⟨hS, hL⟩
      have := h'.2 hS
      exact ⟨⟨this.1, hL⟩, this.2⟩
  have hAx : ∀ x ∈ (V.slice r w).image V.E, A x = C.Z0 (V.slice V.R x) := by
    intro x hx; rw [hA_def, fiber_eq x hx, PolyCtx.Z0]
  have hLx : ∀ x ∈ (V.slice r w).image V.E, L x = C.Z0 (V.slice V.R x ∩ C.LNBt) := by
    intro x hx; rw [hL_def, fiber_eq_LN x hx, PolyCtx.Z0]
  have hZ_eq : ∑ x ∈ (V.slice r w).image V.E, A x = C.Z0 (V.slice r w) := by
    calc ∑ x ∈ (V.slice r w).image V.E, A x
        = ∑ x ∈ (V.slice r w).image V.E, ∑ c ∈ (V.slice r w) with V.E c = x, C.GLap c :=
          Finset.sum_congr rfl fun x _ => hA_def x
      _ = C.Z0 (V.slice r w) := Finset.sum_fiberwise_of_maps_to hmap _
  have hZL_eq : ∑ x ∈ (V.slice r w).image V.E, L x = C.Z0 (V.slice r w ∩ C.LNBt) := by
    calc ∑ x ∈ (V.slice r w).image V.E, L x
        = ∑ x ∈ (V.slice r w).image V.E,
            ∑ c ∈ (V.slice r w ∩ C.LNBt) with V.E c = x, C.GLap c :=
          Finset.sum_congr rfl fun x _ => hL_def x
      _ = C.Z0 (V.slice r w ∩ C.LNBt) := Finset.sum_fiberwise_of_maps_to hmapL _
  have hA0 : ∀ x ∈ (V.slice r w).image V.E, 0 ≤ A x := fun x _ => by
    rw [hA_def]; exact Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  have hL0 : ∀ x ∈ (V.slice r w).image V.E, 0 ≤ L x := fun x _ => by
    rw [hL_def]; exact Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  have hZpos : 0 < ∑ x ∈ (V.slice r w).image V.E, A x := by
    rw [hZ_eq]
    obtain ⟨c, hc⟩ := hne
    exact C.Z0_pos (Finset.mem_inter.1 hc).1 (Finset.mem_filter.1 (Finset.mem_inter.1 hc).2).1
  have hbad : ∑ x ∈ ((V.slice r w).image V.E).filter (fun x => ¬ V.good x), A x ≤
      ε * ∑ x ∈ (V.slice r w).image V.E, A x := by
    calc ∑ x ∈ ((V.slice r w).image V.E).filter (fun x => ¬ V.good x), A x
        = ∑ x ∈ ((V.slice r w).image V.E).filter (fun x => ¬ V.good x),
            ∑ c ∈ ((V.slice r w).filter fun c => ¬ V.good (V.E c)) with V.E c = x,
              C.GLap c := by
          refine Finset.sum_congr rfl fun x hx => ?_
          obtain ⟨hxT, hxg⟩ := Finset.mem_filter.1 hx
          rw [hA_def]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext c
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          constructor
          · rintro ⟨hcU, hE⟩
            exact ⟨⟨hcU, by rw [hE]; exact hxg⟩, hE⟩
          · rintro ⟨⟨hcU, _⟩, hE⟩
            exact ⟨hcU, hE⟩
      _ = ∑ c ∈ (V.slice r w).filter (fun c => ¬ V.good (V.E c)), C.GLap c :=
          Finset.sum_fiberwise_of_maps_to (fun c hc =>
            Finset.mem_filter.2 ⟨hmap c (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩) _
      _ ≤ C.Z0 (V.slice r w \ C.Bmid) := by
          unfold PolyCtx.Z0
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => C.GLap_nonneg c
          intro c hc
          obtain ⟨hcU, hng⟩ := Finset.mem_filter.1 hc
          refine Finset.mem_sdiff.2 ⟨hcU, fun hmid => hng ?_⟩
          obtain ⟨hB, -, ho⟩ := V.mem_slice.1 hcU
          show (V.slice V.R (V.E c) ∩ C.Bmid).Nonempty
          exact ⟨c, Finset.mem_inter.2 ⟨V.mem_slice.2 ⟨hB, fun s _ => rfl, ho⟩, hmid⟩⟩
      _ ≤ ε * C.Z0 (V.slice r w) := ha
      _ = _ := by rw [hZ_eq]
  have hgood : ∀ x ∈ (V.slice r w).image V.E, V.good x → |L x - A x / n| ≤ ε * A x / n := by
    intro x hx hg
    rw [hAx x hx, hLx x hx]
    exact hb V.R x le_rfl hg
  have hU : |∑ x ∈ (V.slice r w).image V.E, L x - (∑ x ∈ (V.slice r w).image V.E, A x) / n| ≤
      ε * (∑ x ∈ (V.slice r w).image V.E, A x) / n := by
    rw [hZ_eq, hZL_eq]
    exact hb r w hr (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _)
      C.Bcore_subset_Bmid))
  have key := fiber_transfer_abstract ((V.slice r w).image V.E) A L φ V.good n ε hn hε0 hε hA0 hL0
    hZpos hφ hbad hgood hU
  have h1 : ∑ c ∈ V.slice r w, C.GLap c * φ (V.E c) =
      ∑ x ∈ (V.slice r w).image V.E, A x * φ x :=
    (sum_fiber_weighted (V.slice r w) _ V.E hmap C.GLap φ).trans
      (Finset.sum_congr rfl fun x _ => by rw [hA_def])
  have h1L : ∑ c ∈ V.slice r w ∩ C.LNBt, C.GLap c * φ (V.E c) =
      ∑ x ∈ (V.slice r w).image V.E, L x * φ x :=
    (sum_fiber_weighted (V.slice r w ∩ C.LNBt) _ V.E hmapL C.GLap φ).trans
      (Finset.sum_congr rfl fun x _ => by rw [hL_def])
  have hEU : C.E0 (V.slice r w) (φ ∘ V.E) =
      (∑ x ∈ (V.slice r w).image V.E, A x * φ x) / ∑ x ∈ (V.slice r w).image V.E, A x :=
    calc C.E0 (V.slice r w) (φ ∘ V.E)
        = (∑ c ∈ V.slice r w, C.GLap c * φ (V.E c)) / C.Z0 (V.slice r w) := rfl
      _ = _ := by rw [h1, hZ_eq]
  have hEL : C.E0 (V.slice r w ∩ C.LNBt) (φ ∘ V.E) =
      (∑ x ∈ (V.slice r w).image V.E, L x * φ x) / ∑ x ∈ (V.slice r w).image V.E, L x :=
    calc C.E0 (V.slice r w ∩ C.LNBt) (φ ∘ V.E)
        = (∑ c ∈ V.slice r w ∩ C.LNBt, C.GLap c * φ (V.E c)) / C.Z0 (V.slice r w ∩ C.LNBt) := rfl
      _ = _ := by rw [h1L, hZL_eq]
  rw [hEU, hEL]
  exact key

/-- **L4.2(3)** fiber tail (a), mod-`N` decoupling (b), and expectation transfer (c). -/
theorem lemma_4_2_3 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ w : Fin V.R → ℤ,
      -- (a)
      ((V.slice V.R w ∩ C.Bcore).Nonempty →
        C.Z0 (V.slice V.R w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice V.R w) ∧
        C.Z0 ((V.slice V.R w).filter fun c => 8 * C.linf c > 5 * P.W) ≤
          L13 P.N (-5) * C.Z0 (V.slice V.R w)) ∧
      -- (b)
      ((V.slice V.R w ∩ C.Bmid).Nonempty →
        |C.Z0 (V.slice V.R w ∩ C.LNBt) - C.Z0 (V.slice V.R w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice V.R w) / P.N) ∧
      -- (c)
      (∀ r ≤ V.R, (V.slice r w ∩ C.Bcore).Nonempty → ∀ φ : (Fin V.R → ℤ) → ℝ,
        (∀ x, φ x ∈ Set.Icc 0 1) →
        |C.E0 (V.slice r w ∩ C.LNBt) (φ ∘ V.E) - C.E0 (V.slice r w) (φ ∘ V.E)| ≤
          2 * L13 P.N (-5) * C.E0 (V.slice r w) (φ ∘ V.E) + 5 * L13 P.N (-5)) := by
  obtain ⟨N₀, hN₀⟩ := fiber_tail_mid.and fiber_decouple
  obtain ⟨N₁, hN₁⟩ : EvParams fun P => 10 ≤ Lambda13 P.N := EvParams.of_eventually (by
    filter_upwards [eventually_Lambda13_ge 10] with N hN P hPN _
    subst hPN; exact hN)
  refine ⟨max N₀ N₁, fun P hS hN => ?_⟩
  intro C hCP hHyp
  subst hCP
  obtain ⟨hA, hB⟩ := hN₀ C.P hS (le_trans (le_max_left _ _) hN)
  have hΛ := hN₁ C.P hS (le_trans (le_max_right _ _) hN)
  have hN0 : (0 : ℝ) < C.P.N := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hS.N_gt
  have hε8 := L13_small (x := (C.P.N : ℝ)) (b := -5) hΛ (by norm_num)
  have hε0 : 0 ≤ L13 C.P.N (-5) := (L13_pos _ _).le
  intro V hV w
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    have h1 := hA C rfl hHyp V hV V.R le_rfl w hne
    refine ⟨h1, le_trans ?_ h1⟩
    apply C.Z0_mono
    intro c hc
    obtain ⟨hcS, h8⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_sdiff.2 ⟨hcS, fun hmid => ?_⟩
    rw [PolyCtx.Bmid, Finset.mem_filter] at hmid
    obtain ⟨-, hm⟩ := hmid
    have := C.linf_le_l1 c
    omega
  · intro hne
    exact hB C rfl hHyp V hV V.R le_rfl w hne
  · intro r hr hne φ hφ
    exact transfer_c C V r w _ _ hN0 hε0 (by linarith) hne
      (hA C rfl hHyp V hV r hr w hne) (fun r' w' hr' hne' => hB C rfl hHyp V hV r' hr' w' hne')
      hr φ hφ

end IntegerFactorization
