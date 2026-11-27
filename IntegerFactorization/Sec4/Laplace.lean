import IntegerFactorization.Sec3.LatticeBox
import IntegerFactorization.Prop22Box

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

/-! #### Chernoff machinery for the tails of `P₀` -/

/-- Sum over `[-W, W]` of a function of `|x|`. -/
theorem sum_Icc_natAbs (f : ℕ → ℝ) (W : ℕ) :
    ∑ x ∈ Finset.Icc (-(W : ℤ)) W, f x.natAbs = 2 * ∑ k ∈ Finset.range (W + 1), f k - f 0 := by
  induction W with
  | zero => simp <;> ring
  | succ W ih =>
    have hset : Finset.Icc (-((W + 1 : ℕ) : ℤ)) ((W + 1 : ℕ) : ℤ) =
        insert (-((W + 1 : ℕ) : ℤ)) (insert ((W + 1 : ℕ) : ℤ) (Finset.Icc (-(W : ℤ)) W)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have e1 : ((W + 1 : ℕ) : ℤ).natAbs = W + 1 := by omega
    have e2 : (-((W + 1 : ℕ) : ℤ)).natAbs = W + 1 := by omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ _ (W + 1), e1, e2]
    · ring
    all_goals (simp only [Finset.mem_insert, Finset.mem_Icc]; omega)

theorem sum_exp_Icc (a : ℝ) (W : ℕ) :
    ∑ x ∈ Finset.Icc (-(W : ℤ)) W, exp (-a * (x.natAbs : ℝ)) =
      2 * ∑ k ∈ Finset.range (W + 1), exp (-a) ^ k - 1 := by
  refine (sum_Icc_natAbs (fun k : ℕ => exp (-a * (k : ℝ))) W).trans ?_
  have h : ∀ k : ℕ, exp (-a * (k : ℝ)) = exp (-a) ^ k := fun k => by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [h, Nat.cast_zero, mul_zero, exp_zero, pow_zero]

theorem geom_upper {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (W : ℕ) :
    (∑ x ∈ Finset.Icc (-(W : ℤ)) W, exp (-a * (x.natAbs : ℝ))) * a ≤ 4 := by
  rw [sum_exp_Icc]
  have hr0 : 0 ≤ exp (-a) := (exp_pos _).le
  have hr1 : exp (-a) ≤ 1 / (1 + a) := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp a])
  have hr1' : exp (-a) * (1 + a) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hr1
  have hrle : exp (-a) ≤ 1 := by nlinarith [mul_nonneg hr0 ha.le]
  have h1r : a / 2 ≤ 1 - exp (-a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hrle) (sub_nonneg.2 ha1)]
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (W + 1), exp (-a) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg hr0 k
  have hgeom := geom_sum_mul_neg (exp (-a)) (W + 1)
  have hpow : 0 ≤ exp (-a) ^ (W + 1) := pow_nonneg hr0 _
  have hs1 : (∑ k ∈ Finset.range (W + 1), exp (-a) ^ k) * (1 - exp (-a)) ≤ 1 := by
    rw [hgeom]; linarith
  have hs2 : (∑ k ∈ Finset.range (W + 1), exp (-a) ^ k) * (a / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1r hs0).trans hs1
  nlinarith

theorem geom_lower {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) (W : ℕ)
    (hW : exp (-(a * W)) ≤ 1 / 20) :
    9 / 5 ≤ (∑ x ∈ Finset.Icc (-(W : ℤ)) W, exp (-a * (x.natAbs : ℝ))) * a := by
  rw [sum_exp_Icc]
  have hr0 : 0 ≤ exp (-a) := (exp_pos _).le
  have hr : 1 - a ≤ exp (-a) := by have := add_one_le_exp (-a); linarith
  have hr1 : exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpow : exp (-a) ^ (W + 1) ≤ 1 / 20 := by
    have h1 : exp (-a) ^ (W + 1) ≤ exp (-a) ^ W := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ W)
    have h2 : exp (-a) ^ W = exp (-(a * W)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (W + 1), exp (-a) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg hr0 k
  have hgeom := geom_sum_mul_neg (exp (-a)) (W + 1)
  have hs1 : 19 / 20 ≤ (∑ k ∈ Finset.range (W + 1), exp (-a) ^ k) * (1 - exp (-a)) := by
    rw [hgeom]; linarith
  have hs2 : (∑ k ∈ Finset.range (W + 1), exp (-a) ^ k) * (1 - exp (-a)) ≤
      (∑ k ∈ Finset.range (W + 1), exp (-a) ^ k) * a :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  nlinarith

theorem ratio_le {T Sf α γ K : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hK0 : 0 ≤ K)
    (hT : T * γ ≤ 4) (hS : 9 / 5 ≤ Sf * α) (hK : 20 * α ≤ 9 * K * γ) : T ≤ K * Sf := by
  have h1 : T * γ * α ≤ 4 * α := mul_le_mul_of_nonneg_right hT hα.le
  have h2 : K * γ * (9 / 5) ≤ K * γ * (Sf * α) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hK0 hγ.le)
  have h3 : T * (γ * α) ≤ (K * Sf) * (γ * α) := by nlinarith
  exact le_of_mul_le_mul_right h3 (mul_pos hγ hα)

theorem exp_neg_le_of {x : ℝ} (hx : 19 ≤ x) : exp (-x) ≤ 1 / 20 := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp x])

namespace PolyCtx

variable (C : PolyCtx)

theorem GLap_of_mem {c : C.Vec} (hc : c ∈ C.Bt) : C.GLap c = exp (-C.αLap * C.l1 c) := by
  unfold GLap; rw [if_pos hc]

theorem sum_Bt_exp (b : ℝ) : ∑ c ∈ C.Bt, exp (-b * (C.l1 c : ℝ)) =
    (∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W, exp (-b * (x.natAbs : ℝ))) ^ (C.d + 1) := by
  have h : ∀ c : C.Vec, exp (-b * (C.l1 c : ℝ)) = ∏ i, exp (-b * ((c i).natAbs : ℝ)) := by
    intro c; unfold l1
    rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  calc ∑ c ∈ C.Bt, exp (-b * (C.l1 c : ℝ))
      = ∑ c ∈ C.Bt, ∏ i, exp (-b * ((c i).natAbs : ℝ)) := Finset.sum_congr rfl fun c _ => h c
    _ = ∏ i : Fin (C.d + 1), ∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W, exp (-b * (x.natAbs : ℝ)) :=
        (Finset.prod_univ_sum (fun _ => Finset.Icc (-(C.P.W : ℤ)) C.P.W)
          fun _ x => exp (-b * (x.natAbs : ℝ))).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem Z0_Bt_eq : C.Z0 C.Bt =
    (∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W, exp (-C.αLap * (x.natAbs : ℝ))) ^ (C.d + 1) := by
  unfold PolyCtx.Z0
  rw [← C.sum_Bt_exp C.αLap]
  exact Finset.sum_congr rfl fun c hc => C.GLap_of_mem hc

theorem Z0_le_chernoff {S : Finset C.Vec} (hS : S ⊆ C.Bt) {β t : ℝ} (hβ : 0 ≤ β)
    (ht : ∀ c ∈ S, t ≤ (C.l1 c : ℝ)) :
    C.Z0 S ≤ exp (-β * t) *
      (∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W,
        exp (-(C.αLap - β) * (x.natAbs : ℝ))) ^ (C.d + 1) := by
  rw [← C.sum_Bt_exp (C.αLap - β)]
  calc C.Z0 S = ∑ c ∈ S, C.GLap c := rfl
    _ ≤ ∑ c ∈ S, exp (-β * t) * exp (-(C.αLap - β) * (C.l1 c : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [C.GLap_of_mem (hS hc), ← exp_add]
        apply exp_le_exp.2
        have := mul_nonneg hβ (sub_nonneg.2 (ht c hc))
        nlinarith
    _ ≤ ∑ c ∈ C.Bt, exp (-β * t) * exp (-(C.αLap - β) * (C.l1 c : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun c _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum]

theorem Z0_tail_final {S : Finset C.Vec} (hS : S ⊆ C.Bt) {β t K : ℝ} (hβ0 : 0 ≤ β)
    (hβα : β < C.αLap) (ht : ∀ c ∈ S, t ≤ (C.l1 c : ℝ)) (hK0 : 0 ≤ K)
    (hK : 20 * C.αLap ≤ 9 * K * (C.αLap - β)) (hα1 : C.αLap ≤ 1 / 10)
    (hW : exp (-(C.αLap * C.P.W)) ≤ 1 / 20) :
    C.Z0 S ≤ exp (-β * t) * K ^ (C.d + 1) * C.Z0 C.Bt := by
  have hα0 : 0 < C.αLap := by linarith
  have hγ : 0 < C.αLap - β := by linarith
  have hT := geom_upper hγ (by linarith) C.P.W
  have hSf := geom_lower hα0 hα1 C.P.W hW
  have hTK := ratio_le hα0 hγ hK0 hT hSf hK
  have hT0 : 0 ≤ ∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W,
      exp (-(C.αLap - β) * (x.natAbs : ℝ)) := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  calc C.Z0 S ≤ _ := C.Z0_le_chernoff hS hβ0 ht
    _ ≤ exp (-β * t) * (K * ∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W,
          exp (-C.αLap * (x.natAbs : ℝ))) ^ (C.d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hTK _) (exp_pos _).le
    _ = exp (-β * t) * K ^ (C.d + 1) * C.Z0 C.Bt := by
        rw [C.Z0_Bt_eq, mul_pow, mul_assoc]

end PolyCtx

/-- Numerical facts about `W`, `Λ₀`, `d` for large `N`. -/
theorem tail_params : EvParams fun P => 0 < (P.W : ℝ) ∧ 32 * (Lambda13 P.N - 1) ≤ (P.Λ0 : ℝ) ∧
    10 * (P.Λ0 : ℝ) ≤ P.W ∧ (P.d : ℝ) + 1 ≤ Lambda13 P.N / 200 + 3 ∧
    (10 : ℝ) ^ 4 ≤ Lambda13 P.N := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  have hl := hL.lam
  have hΛ := abs_le.1 hP.Λ13h_near
  have hlo : 32 * (P.Λ13h : ℝ) ≤ (P.Λ0 : ℝ) := by
    unfold Params.Λ0; exact_mod_cast Nat.le_ceil (32 * P.Λ13h)
  have hnn : (0 : ℚ) ≤ 32 * P.Λ13h := by
    have : (0 : ℝ) ≤ 32 * (P.Λ13h : ℝ) := by linarith [hΛ.1, hΛ.2]
    exact_mod_cast this
  have hhi : (P.Λ0 : ℝ) < 32 * (P.Λ13h : ℝ) + 1 := by
    unfold Params.Λ0; exact_mod_cast Nat.ceil_lt_add_one hnn
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  have hW := Params.W_ge hP hL
  have hU := hL.U
  have hΛ23 : (10 : ℝ) ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; nlinarith
  have hexp : Lambda23 (P.N : ℝ) ≤ exp (7.995 * Lambda23 (P.N : ℝ)) := by
    have := add_one_le_exp (7.995 * Lambda23 (P.N : ℝ)); nlinarith [hm]
  have hWbig : (10 : ℝ) ^ 6 * Lambda13 (P.N : ℝ) ≤ (P.W : ℝ) := by linarith
  obtain ⟨-, hd⟩ := Params.d_near hP hL
  have hlog : 1 < log (P.N : ℝ) := by linarith [hL.logN]
  have hUL := Ups_mul_loglog hlog
  have hll := hL.loglog
  have hU0 : 0 ≤ Ups (P.N : ℝ) := by linarith
  have h105 : 105 * Ups (P.N : ℝ) ≤ Lambda13 (P.N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hll hU0]
  refine ⟨by linarith, by linarith, by linarith, by linarith, hl⟩

/-- **L4.2(2)**, Markov bound for `P₀`: `P₀(‖c̃‖₁ > 0.24 W) ≤ L_N(1/3, −3.5)`
(`paper.txt:2437–2440`). -/
theorem tail_P0_l1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 (C.Bt.filter fun c => 24 * P.W < 100 * C.l1 c) ≤ L13 P.N (-7 / 2) * C.Z0 C.Bt := by
  obtain ⟨N₀, hN₀⟩ := tail_params
  refine ⟨N₀, fun P hP hN => ?_⟩
  obtain ⟨hW0, hΛlo, hWΛ, hd, hl⟩ := hN₀ P hP hN
  intro C hCP _
  subst hCP
  have hΛ0 : 0 < (C.P.Λ0 : ℝ) := by linarith
  have hα0 : 0 < C.αLap := div_pos hΛ0 hW0
  have hαW : C.αLap * C.P.W = C.P.Λ0 := by unfold PolyCtx.αLap; exact div_mul_cancel₀ _ hW0.ne'
  have hα1 : C.αLap ≤ 1 / 10 := by
    unfold PolyCtx.αLap; rw [div_le_iff₀ hW0]; linarith
  have hd' : ((C.d : ℕ) : ℝ) + 1 ≤ Lambda13 (C.P.N : ℝ) / 200 + 3 := hd
  have hexpW : exp (-(C.αLap * C.P.W)) ≤ 1 / 20 := by
    rw [hαW]; exact exp_neg_le_of (by linarith)
  have hfin := C.Z0_tail_final (S := C.Bt.filter fun c => 24 * C.P.W < 100 * C.l1 c)
    (Finset.filter_subset _ _) (β := C.αLap / 2) (t := 6 / 25 * C.P.W) (K := 5)
    (by linarith) (by linarith) (fun c hc => by
      have h := (Finset.mem_filter.1 hc).2
      have h' : (24 : ℝ) * C.P.W < 100 * (C.l1 c : ℝ) := by exact_mod_cast h
      linarith) (by norm_num) (by linarith) hα1 hexpW
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (C.Z0_nonneg _))
  have h7 : (7 : ℝ) ≤ exp 2 := by
    have h := Real.exp_one_gt_d9
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith
  have h5n : (5 : ℝ) ^ (C.d + 1) ≤ exp ((C.d + 1 : ℕ) * 2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hA : -(C.αLap / 2) * (6 / 25 * (C.P.W : ℝ)) = -(3 / 25) * C.P.Λ0 := by
    rw [← hαW]; ring
  rw [hA]
  calc exp (-(3 / 25) * C.P.Λ0) * 5 ^ (C.d + 1)
      ≤ exp (-(3 / 25) * C.P.Λ0) * exp ((C.d + 1 : ℕ) * 2) :=
        mul_le_mul_of_nonneg_left h5n (exp_pos _).le
    _ = exp (-(3 / 25) * C.P.Λ0 + (C.d + 1 : ℕ) * 2) := (exp_add _ _).symm
    _ ≤ L13 C.P.N (-7 / 2) := by
        unfold L13
        apply exp_le_exp.2
        push_cast
        nlinarith

/-- **L4.2(2)**, `P₀(‖c̃‖_∞ > W/2) ≤ L_N(1/3, −15)` (`paper.txt:2440–2441`). -/
theorem tail_P0_linf : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 (C.Bt.filter fun c => P.W < 2 * C.linf c) ≤ L13 P.N (-15) * C.Z0 C.Bt := by
  obtain ⟨N₀, hN₀⟩ := tail_params
  refine ⟨N₀, fun P hP hN => ?_⟩
  obtain ⟨hW0, hΛlo, hWΛ, hd, hl⟩ := hN₀ P hP hN
  intro C hCP _
  subst hCP
  have hΛ0 : 0 < (C.P.Λ0 : ℝ) := by linarith
  have hα0 : 0 < C.αLap := div_pos hΛ0 hW0
  have hαW : C.αLap * C.P.W = C.P.Λ0 := by unfold PolyCtx.αLap; exact div_mul_cancel₀ _ hW0.ne'
  have hα1 : C.αLap ≤ 1 / 10 := by
    unfold PolyCtx.αLap; rw [div_le_iff₀ hW0]; linarith
  have hd' : ((C.d : ℕ) : ℝ) + 1 ≤ Lambda13 (C.P.N : ℝ) / 200 + 3 := hd
  have hexpW : exp (-(C.αLap * C.P.W)) ≤ 1 / 20 := by
    rw [hαW]; exact exp_neg_le_of (by linarith)
  have hfin := C.Z0_tail_final (S := C.Bt.filter fun c => C.P.W < 2 * C.linf c)
    (Finset.filter_subset _ _) (β := 31 / 32 * C.αLap) (t := 1 / 2 * C.P.W) (K := 72)
    (by linarith) (by linarith) (fun c hc => by
      have h := (Finset.mem_filter.1 hc).2
      have h' : (C.P.W : ℝ) < 2 * (C.linf c : ℝ) := by exact_mod_cast h
      have h'' : (C.linf c : ℝ) ≤ C.l1 c := by exact_mod_cast C.linf_le_l1 c
      linarith) (by norm_num) (by linarith) hα1 hexpW
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (C.Z0_nonneg _))
  have h72 : (72 : ℝ) ≤ exp 5 := by
    have h := Real.exp_one_gt_d9
    have : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (72 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have h72n : (72 : ℝ) ^ (C.d + 1) ≤ exp ((C.d + 1 : ℕ) * 5) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h72 _
  have hA : -(31 / 32 * C.αLap) * (1 / 2 * (C.P.W : ℝ)) = -(31 / 64) * C.P.Λ0 := by
    rw [← hαW]; ring
  rw [hA]
  calc exp (-(31 / 64) * C.P.Λ0) * 72 ^ (C.d + 1)
      ≤ exp (-(31 / 64) * C.P.Λ0) * exp ((C.d + 1 : ℕ) * 5) :=
        mul_le_mul_of_nonneg_left h72n (exp_pos _).le
    _ = exp (-(31 / 64) * C.P.Λ0 + (C.d + 1 : ℕ) * 5) := (exp_add _ _).symm
    _ ≤ L13 C.P.N (-15) := by
        unfold L13
        apply exp_le_exp.2
        push_cast
        nlinarith

/-! #### Averaging over the `N` cosets of `Λ` by short shifts -/

theorem exp_le_six_fifths {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 10) : exp x ≤ 6 / 5 := by
  have h := add_one_le_exp (-x)
  have h2 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp x := exp_pos x
  have h4 : exp x * (9 / 10) ≤ exp x * exp (-x) :=
    mul_le_mul_of_nonneg_left (by linarith) h3.le
  linarith

open Classical in
/-- Averaging (upper bound): the weight of a set `X` inside one class `r0` is at most `E/N` times
the weight of an ambient set `Y`, when `X - v_t ⊆ Y` for coset representatives `v_t`. -/
theorem avg_upper {α : Type*} [AddCommGroup α] {N : ℕ} [NeZero N] (poly : α →+ ZMod N)
    (w : α → ℝ) (hw0 : ∀ c, 0 ≤ w c) (r0 : ZMod N) (v : ZMod N → α)
    (hv : ∀ t, poly (v t) = r0 - t) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ c t, w c ≤ E * w (c - v t))
    (X Y : Finset α) (hX : ∀ c ∈ X, poly c = r0) (hXY : ∀ c ∈ X, ∀ t, c - v t ∈ Y) :
    (N : ℝ) * ∑ c ∈ X, w c ≤ E * ∑ y ∈ Y, w y := by
  have h1 : ∀ t : ZMod N, ∑ c ∈ X, w c ≤ E * ∑ y ∈ Y.filter (fun y => poly y = t), w y := by
    intro t
    calc ∑ c ∈ X, w c ≤ ∑ c ∈ X, E * w (c - v t) := Finset.sum_le_sum fun c _ => hE c t
      _ = E * ∑ c ∈ X, w (c - v t) := by rw [Finset.mul_sum]
      _ = E * ∑ y ∈ X.image (fun c => c - v t), w y := by
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      _ ≤ E * ∑ y ∈ Y.filter (fun y => poly y = t), w y := by
          refine mul_le_mul_of_nonneg_left ?_ hE0
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
            refine Finset.mem_filter.2 ⟨hXY c hc t, ?_⟩
            rw [map_sub, hX c hc, hv t]; ring
          · intro y _ _; exact hw0 y
  calc (N : ℝ) * ∑ c ∈ X, w c = ∑ t : ZMod N, ∑ c ∈ X, w c := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ ≤ ∑ t : ZMod N, E * ∑ y ∈ Y.filter (fun y => poly y = t), w y :=
        Finset.sum_le_sum fun t _ => h1 t
    _ = E * ∑ y ∈ Y, w y := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise Y (fun y => poly y) w]

open Classical in
/-- Averaging (lower bound): the weight of `Y` is at most `N E` times the weight of the class `X`,
when `y + v_{poly y} ∈ X` for all `y ∈ Y`. -/
theorem avg_lower {α : Type*} [AddCommGroup α] {N : ℕ} [NeZero N] (poly : α →+ ZMod N)
    (w : α → ℝ) (hw0 : ∀ c, 0 ≤ w c) (r0 : ZMod N) (v : ZMod N → α)
    (hv : ∀ t, poly (v t) = r0 - t) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ y t, w y ≤ E * w (y + v t))
    (X Y : Finset α) (hYX : ∀ y ∈ Y, y + v (poly y) ∈ X) :
    ∑ y ∈ Y, w y ≤ (N : ℝ) * E * ∑ c ∈ X, w c := by
  have h1 : ∀ t : ZMod N, ∑ y ∈ Y.filter (fun y => poly y = t), w y ≤ E * ∑ c ∈ X, w c := by
    intro t
    calc ∑ y ∈ Y.filter (fun y => poly y = t), w y
        ≤ ∑ y ∈ Y.filter (fun y => poly y = t), E * w (y + v t) :=
          Finset.sum_le_sum fun y _ => hE y t
      _ = E * ∑ y ∈ Y.filter (fun y => poly y = t), w (y + v t) := by rw [Finset.mul_sum]
      _ = E * ∑ c ∈ (Y.filter (fun y => poly y = t)).image (fun y => y + v t), w c := by
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      _ ≤ E * ∑ c ∈ X, w c := by
          refine mul_le_mul_of_nonneg_left ?_ hE0
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro c hc
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
            obtain ⟨hyY, hyt⟩ := Finset.mem_filter.1 hy
            have := hYX y hyY
            rwa [hyt] at this
          · intro y _ _; exact hw0 y
  calc ∑ y ∈ Y, w y = ∑ t : ZMod N, ∑ y ∈ Y.filter (fun y => poly y = t), w y :=
        (Finset.sum_fiberwise Y (fun y => poly y) w).symm
    _ ≤ ∑ t : ZMod N, E * ∑ c ∈ X, w c := Finset.sum_le_sum fun t _ => h1 t
    _ = (N : ℝ) * E * ∑ c ∈ X, w c := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

/-! #### Short coset representatives of `Λ_N` (Prop 2.2(1′)) -/

/-- Existence of a `(3/4)`-LLL-reduced basis of `Λₙ = {h : N ∣ ∑ hₛ mˢ}` (LLL run on the standard
basis `(N,0,…,0)`, `(−mⁱ mod N, 0,…,1,…,0)`; `Lattice/LLLTerm.lean :: lll_correct`). -/
theorem exists_LLL_basis (N m : ℤ) (n : ℕ) (hN : 0 < N) (hn : 2 ≤ n) :
    ∃ B : Fin n → Fin n → ℤ, (∀ i, InLambda N m (B i)) ∧
      (∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s) ∧
      LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) ∧
      LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) :=
  exists_lll_basis (n := n) N m hN (by omega)

/-- Every residue class mod `N` has a representative of sup norm `≤ n 2^{(n+1)/2} G`. -/
theorem short_rep (N G g₀ g₁ m : ℤ) {n : ℕ} (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N) (t : ℤ) :
    ∃ v : Fin n → ℤ, N ∣ (∑ s, v s * m ^ (s : ℕ)) - t ∧
      ∀ s, |(v s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * G := by
  obtain ⟨B, hmem, hspan, hli, hLLL⟩ := exists_LLL_basis N m n hN hn
  obtain ⟨hdet, hbound⟩ := prop22_parallelepiped N G g₀ g₁ m hn hG hg₀ hg₁ hcop hm hbig hN B
    hmem hspan hli hLLL
  have hn0 : 0 < n := by omega
  obtain ⟨z, hzdef⟩ : ∃ z : Fin n → ℤ, z = Pi.single (⟨0, hn0⟩ : Fin n) t := ⟨_, rfl⟩
  have hz : ∑ s, z s * m ^ (s : ℕ) = t := by
    rw [hzdef, Finset.sum_eq_single (⟨0, hn0⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hdetZ : (Matrix.of B).det ≠ 0 := by
    intro h; rw [h] at hdet; simp at hdet; omega
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = (Matrix.of B).map (Int.cast : ℤ → ℝ) :=
    ⟨_, rfl⟩
  have hMjs : ∀ j s, M j s = (B j s : ℝ) := fun j s => by rw [hM]; rfl
  have hMdet : IsUnit M.det := by
    have : M.det = ((Matrix.of B).det : ℝ) := by
      rw [hM]; exact (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of B)).symm
    rw [this]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hdetZ)
  obtain ⟨x, hxdef⟩ : ∃ x : Fin n → ℝ, x = Matrix.vecMul (fun s => (z s : ℝ)) M⁻¹ := ⟨_, rfl⟩
  have hx : ∀ s, ∑ j, x j * (B j s : ℝ) = (z s : ℝ) := by
    intro s
    have h1 : Matrix.vecMul x M = fun s => (z s : ℝ) := by
      rw [hxdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMdet, Matrix.vecMul_one]
    have := congrFun h1 s
    simp only [Matrix.vecMul, dotProduct, hMjs] at this
    exact this
  obtain ⟨k, hkdef⟩ : ∃ k : Fin n → ℤ, k = fun j => ⌊x j + 1 / 2⌋ := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : Fin n → ℤ, v = fun s => z s - ∑ j, k j * B j s := ⟨_, rfl⟩
  have hv : ∀ s, (v s : ℝ) = ∑ j, (x j - k j) * (B j s : ℝ) := by
    intro s
    have e : (∑ j, (x j - k j) * (B j s : ℝ)) = ∑ j, x j * (B j s : ℝ) - ∑ j, (k j : ℝ) * B j s := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hx s, hvdef]; push_cast; ring
  refine ⟨v, ?_, fun s => ?_⟩
  · have e1 : ∑ s, v s * m ^ (s : ℕ) = (∑ s, z s * m ^ (s : ℕ)) -
        ∑ j, k j * ∑ s, B j s * m ^ (s : ℕ) := by
      calc ∑ s, v s * m ^ (s : ℕ)
          = ∑ s, (z s * m ^ (s : ℕ) - ∑ j, k j * (B j s * m ^ (s : ℕ))) :=
            Finset.sum_congr rfl fun s _ => by
              rw [hvdef]; simp only [sub_mul, Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ s, z s * m ^ (s : ℕ) - ∑ s, ∑ j, k j * (B j s * m ^ (s : ℕ)) :=
            Finset.sum_sub_distrib _ _
        _ = ∑ s, z s * m ^ (s : ℕ) - ∑ j, ∑ s, k j * (B j s * m ^ (s : ℕ)) := by
            rw [Finset.sum_comm]
        _ = _ := by
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have e2 : (∑ s, v s * m ^ (s : ℕ)) - t = -∑ j, k j * ∑ s, B j s * m ^ (s : ℕ) := by
      rw [e1, hz]; ring
    rw [e2]
    exact dvd_neg.2 (Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hmem j) _)
  · rw [hv s]
    refine hbound (fun j => x j - k j) (fun j => ⟨?_, ?_⟩) s
    · have := Int.floor_le (x j + 1 / 2)
      rw [hkdef]; simp only; linarith
    · have := Int.lt_floor_add_one (x j + 1 / 2)
      rw [hkdef]; simp only; linarith

/-! #### The cosets of `Λ` inside `ℤ^{d+1}` -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `c̃ ↦ ∑ c̃ᵢ m_Nⁱ mod N`; `c̃ ∈ L̃_N` iff its value is `r_N`. -/
def polyHom : C.Vec →+ ZMod C.N where
  toFun c := ((∑ i, c i * (C.mN : ℤ) ^ (i : ℕ) : ℤ) : ZMod C.N)
  map_zero' := by simp
  map_add' c c' := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add]

theorem InLN_iff (c : C.Vec) : C.InLN c ↔ C.polyHom c = (C.rN : ZMod C.N) := Iff.rfl

/-- The weight `exp(-α ‖c̃‖₁)` without the box indicator. -/
noncomputable def wLap (c : C.Vec) : ℝ := exp (-C.αLap * (C.l1 c : ℝ))

theorem wLap_nonneg (c : C.Vec) : 0 ≤ C.wLap c := (exp_pos _).le

theorem Z0_eq_sum_w {U : Finset C.Vec} (hU : U ⊆ C.Bt) : C.Z0 U = ∑ c ∈ U, C.wLap c :=
  Finset.sum_congr rfl fun c hc => C.GLap_of_mem (hU hc)

theorem l1_le_of_bound {v : C.Vec} {η : ℝ} (hv : ∀ i, |(v i : ℝ)| ≤ η) :
    (C.l1 v : ℝ) ≤ (C.d + 1) * η := by
  unfold l1
  push_cast
  calc ∑ i, ((v i).natAbs : ℝ) ≤ ∑ _i : Fin (C.d + 1), η := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := hv i
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    _ = (C.d + 1) * η := by simp

theorem wLap_shift_le {c v : C.Vec} {η : ℝ} (hv : ∀ i, |(v i : ℝ)| ≤ η) :
    C.wLap c ≤ exp (C.αLap * ((C.d + 1) * η)) * C.wLap (c - v) := by
  unfold wLap
  rw [← exp_add]
  apply exp_le_exp.2
  have h1 := C.l1_add_le' c (-v)
  rw [← sub_eq_add_neg] at h1
  have hn : C.l1 (-v) = C.l1 v := by simp [PolyCtx.l1]
  rw [hn] at h1
  have h1' : (C.l1 (c - v) : ℝ) ≤ C.l1 c + C.l1 v := by exact_mod_cast h1
  have h2 := C.l1_le_of_bound hv
  have := C.αLap_nonneg
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (C.l1 (c - v) : ℝ) ≤ C.l1 c + (C.d + 1) * η) this]

theorem wLap_shift_ge {c v : C.Vec} {η : ℝ} (hv : ∀ i, |(v i : ℝ)| ≤ η) :
    C.wLap c ≤ exp (C.αLap * ((C.d + 1) * η)) * C.wLap (c + v) := by
  unfold wLap
  rw [← exp_add]
  apply exp_le_exp.2
  have h1 := C.l1_add_le' c v
  have h1' : (C.l1 (c + v) : ℝ) ≤ C.l1 c + C.l1 v := by exact_mod_cast h1
  have h2 := C.l1_le_of_bound hv
  have := C.αLap_nonneg
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (C.l1 (c + v) : ℝ) ≤ C.l1 c + (C.d + 1) * η) this]

end PolyCtx

/-- `η = (d+1) 2^{(d+2)/2} G`, the sup-norm bound of Prop 2.2(1′) for `n = d + 1`. -/
noncomputable def Params.etaR (P : Params) : ℝ :=
  ((P.d + 1 : ℕ) : ℝ) * 2 ^ ((((P.d + 1 : ℕ) : ℝ) + 1) / 2) * (P.G : ℝ)

theorem Params.etaR_nonneg (P : Params) : 0 ≤ P.etaR := by unfold Params.etaR; positivity

/-- Size of `η` relative to `W` (`G ≈ e^{3Λ₂/₃}`, `W ≥ e^{7.995 Λ₂/₃}`). -/
theorem eta_params : EvParams fun P => LargeN P.N ∧ 10 ≤ Lambda13 P.N ∧
    P.etaR ≤ P.W / 1000 ∧ (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * P.etaR ≤ P.W / 10 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  have hl := hL.lam
  have hΛ := abs_le.1 hP.Λ13h_near
  have hlo : 32 * (P.Λ13h : ℝ) ≤ (P.Λ0 : ℝ) := by
    unfold Params.Λ0; exact_mod_cast Nat.le_ceil (32 * P.Λ13h)
  have hnn : (0 : ℚ) ≤ 32 * P.Λ13h := by
    have : (0 : ℝ) ≤ 32 * (P.Λ13h : ℝ) := by linarith [hΛ.1, hΛ.2]
    exact_mod_cast this
  have hhi : (P.Λ0 : ℝ) < 32 * (P.Λ13h : ℝ) + 1 := by
    unfold Params.Λ0; exact_mod_cast Nat.ceil_lt_add_one hnn
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  have hW := Params.W_ge hP hL
  have hU := hL.U
  obtain ⟨-, hG1, hG0⟩ := Params.G_log hP hL
  obtain ⟨-, hd⟩ := Params.d_near hP hL
  have hΛ23 : (10 : ℝ) ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; nlinarith
  have hlog : 1 < log (P.N : ℝ) := by linarith [hL.logN]
  have hUL := Ups_mul_loglog hlog
  have hll := hL.loglog
  have hU0 : 0 ≤ Ups (P.N : ℝ) := by linarith
  have h105 : 105 * Ups (P.N : ℝ) ≤ Lambda13 (P.N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hll hU0]
  set ℓ := Lambda23 (P.N : ℝ) with hℓ
  have hΛ0ℓ : (P.Λ0 : ℝ) ≤ ℓ := by linarith
  have hnℓ : ((P.d + 1 : ℕ) : ℝ) ≤ ℓ := by push_cast; linarith
  have hGe : (P.G : ℝ) ≤ exp (3 * ℓ + 5) := by
    have := (Real.log_le_iff_le_exp hG0).1 (by linarith : log (P.G : ℝ) ≤ 3 * ℓ + 5)
    exact this
  have hn0 : (0 : ℝ) ≤ ((P.d + 1 : ℕ) : ℝ) := by positivity
  have hΛ00 : (0 : ℝ) ≤ P.Λ0 := by positivity
  have h2pow : (2 : ℝ) ^ ((((P.d + 1 : ℕ) : ℝ) + 1) / 2) ≤ exp (ℓ + 1) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply exp_le_exp.2
    have := Real.log_two_lt_d9
    have h0 : 0 ≤ (((P.d + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
    nlinarith
  have hexpℓ : ℓ ≤ exp ℓ := by linarith [add_one_le_exp ℓ]
  have hA : (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * ((P.d + 1 : ℕ) : ℝ) ≤ exp (3 * ℓ) := by
    have h1 : (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) ≤ exp ℓ * exp ℓ :=
      mul_le_mul (hΛ0ℓ.trans hexpℓ) (hnℓ.trans hexpℓ) hn0 (exp_pos _).le
    have h2 := mul_le_mul h1 (hnℓ.trans hexpℓ) hn0 (by positivity)
    calc _ ≤ exp ℓ * exp ℓ * exp ℓ := h2
      _ = exp (3 * ℓ) := by rw [← exp_add, ← exp_add]; ring_nf
  have hprod : (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * P.etaR ≤ exp (7 * ℓ + 6) := by
    have e : (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * P.etaR =
        ((P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * ((P.d + 1 : ℕ) : ℝ)) *
          2 ^ ((((P.d + 1 : ℕ) : ℝ) + 1) / 2) * (P.G : ℝ) := by
      unfold Params.etaR; ring
    rw [e]
    have h3 := mul_le_mul hA h2pow (by positivity) (exp_pos _).le
    have h4 := mul_le_mul h3 hGe (by positivity) (by positivity)
    calc _ ≤ exp (3 * ℓ) * exp (ℓ + 1) * exp (3 * ℓ + 5) := h4
      _ = exp (7 * ℓ + 6) := by rw [← exp_add, ← exp_add]; ring_nf
  have hbig : 10 * exp (7 * ℓ + 6) ≤ exp (7.995 * ℓ) := by
    have h1 : (10 : ℝ) ≤ exp (0.995 * ℓ - 6) := by
      have := add_one_le_exp (0.995 * ℓ - 6); nlinarith [hΛ23, hl]
    calc 10 * exp (7 * ℓ + 6) ≤ exp (0.995 * ℓ - 6) * exp (7 * ℓ + 6) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (7.995 * ℓ) := by rw [← exp_add]; ring_nf
  have hmain : (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * P.etaR ≤ P.W / 10 := by linarith
  have hΛ100 : (100 : ℝ) ≤ P.Λ0 := by linarith
  have hn1 : (1 : ℝ) ≤ ((P.d + 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ P.d + 1 := by omega
    exact_mod_cast this
  have hη0 := P.etaR_nonneg
  have hη : P.etaR ≤ P.W / 1000 := by
    have : 100 * P.etaR ≤ (P.Λ0 : ℝ) * ((P.d + 1 : ℕ) : ℝ) * P.etaR := by
      have := mul_le_mul hΛ100 hn1 (by norm_num) hΛ00
      nlinarith
    linarith
  exact ⟨hL, by linarith, hη, hmain⟩

namespace PolyCtx

variable (C : PolyCtx)

/-- Short representatives of every class mod `N` (L4.2: Prop 2.2(1′) for `Λ_{d+1}`). -/
theorem short_rep_C (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp) (t : ZMod C.N) :
    ∃ v : C.Vec, C.polyHom v = t ∧ ∀ i, |(v i : ℝ)| ≤ C.P.etaR := by
  obtain ⟨⟨-, hGg0, hg0G, hGg1, hg1G, hcop01, hcopN⟩, hcop3, -, -⟩ := hH
  have hNpos : 0 < C.P.N := by exact_mod_cast hL.N_pos
  haveI : NeZero C.N := ⟨hNpos.ne'⟩
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hG1 : 1 ≤ C.P.G := by exact_mod_cast hG0
  have hJ := Params.four_le_J hP hL
  obtain ⟨hJd, -⟩ := Params.dJ hP hL
  have hd2 : 2 ≤ C.d + 1 := by
    have : C.d = C.P.d := rfl
    omega
  have hg1N : Nat.Coprime C.g₁ C.P.N := Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hcopN
  have hm : (C.P.N : ℤ) ∣ (C.g₁ : ℤ) * C.mN - C.g₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : ((C.mN : ℕ) : ZMod C.N) = (C.g₀ : ZMod C.N) * (C.g₁ : ZMod C.N)⁻¹ := by
      unfold mN; exact ZMod.natCast_zmod_val _
    have h2 : (C.g₁ : ZMod C.N) * ((C.g₀ : ZMod C.N) * (C.g₁ : ZMod C.N)⁻¹) = C.g₀ := by
      rw [mul_left_comm, ZMod.coe_mul_inv_eq_one C.g₁ hg1N, mul_one]
    rw [h1, h2, sub_self]
  have hdd : C.d = C.P.d := rfl
  have hbig : (C.P.N : ℤ) < 2 * (C.g₁ : ℤ) ^ (C.d + 1 - 1) := by
    have h1 := Params.N_lt_G_pow hP hL
    have h2 : C.P.G ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ C.d :=
      (Nat.pow_le_pow_right hG1 (by omega)).trans (Nat.pow_le_pow_left hGg1 _)
    have h3 : C.P.N < C.g₁ ^ C.d := lt_of_lt_of_le h1 h2
    have h4 : C.d + 1 - 1 = C.d := by omega
    rw [h4]
    have h5 : (C.P.N : ℤ) < (C.g₁ : ℤ) ^ C.d := by exact_mod_cast h3
    nlinarith [pow_nonneg (Int.natCast_nonneg C.g₁) C.d]
  obtain ⟨v, hdvd, hb⟩ := short_rep (n := C.d + 1) (C.P.N : ℤ) (C.P.G : ℤ) C.g₀ C.g₁ (C.mN : ℤ)
    hd2 (by exact_mod_cast hG1)
    ⟨by exact_mod_cast le_trans hG1 hGg0, by exact_mod_cast hg0G⟩
    ⟨by exact_mod_cast le_trans hG1 hGg1, by exact_mod_cast hg1G⟩
    (Nat.isCoprime_iff_coprime.2 hcop01) hm hbig (by exact_mod_cast hNpos) (t.val : ℤ)
  refine ⟨v, ?_, fun i => ?_⟩
  · show ((∑ i, v i * (C.mN : ℤ) ^ (i : ℕ) : ℤ) : ZMod C.N) = t
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((t.val : ℤ))
      (∑ i, v i * (C.mN : ℤ) ^ (i : ℕ)) C.P.N).2 hdvd
    rw [← this, Int.cast_natCast]
    exact ZMod.natCast_zmod_val t
  · have := hb i
    unfold Params.etaR
    simpa using this

end PolyCtx

/-- `Z₀(B̃) ≤ 2 N Z₀(L̃_N ∩ B̃)`: averaging over the `N` cosets of `Λ` by short shifts
(`paper.txt:2441–2446`). -/
theorem LN_mass : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.Z0 C.Bt ≤ 2 * P.N * C.Z0 C.LNBt := by
  obtain ⟨N₀, hN₀⟩ := (eta_params.and tail_P0_linf).and tail_params
  refine ⟨N₀, fun P hP hN => ?_⟩
  obtain ⟨⟨⟨hL, hl10, hη, hη2⟩, htail⟩, ⟨hW0, hΛlo, hWΛ, hd, hl⟩⟩ := hN₀ P hP hN
  intro C hCP hH
  subst hCP
  classical
  have htail := htail C rfl hH
  have hNpos : 0 < C.P.N := by exact_mod_cast hL.N_pos
  haveI : NeZero C.N := ⟨hNpos.ne'⟩
  have hNr : (0 : ℝ) < C.P.N := by exact_mod_cast hNpos
  choose v hv hvb using fun t : ZMod C.N => C.short_rep_C hP hL hH ((C.rN : ZMod C.N) - t)
  have hη0 := C.P.etaR_nonneg
  have hΛ0pos : (0 : ℝ) < C.P.Λ0 := by linarith
  have hE1 : C.αLap * (((C.d : ℝ) + 1) * C.P.etaR) ≤ 1 / 10 := by
    unfold PolyCtx.αLap
    rw [div_mul_eq_mul_div, div_le_iff₀ hW0]
    push_cast at hη2
    nlinarith
  have hE0' : 0 ≤ C.αLap * (((C.d : ℝ) + 1) * C.P.etaR) := by
    have := C.αLap_nonneg
    positivity
  have hE6 := exp_le_six_fifths hE0' hE1
  have hEnn : 0 ≤ exp (C.αLap * (((C.d : ℝ) + 1) * C.P.etaR)) := (exp_pos _).le
  set Y : Finset C.Vec := C.Bt.filter fun c => (C.linf c : ℝ) + C.P.etaR ≤ C.P.W with hY
  have hYsub : Y ⊆ C.Bt := Finset.filter_subset _ _
  have hYX : ∀ y ∈ Y, y + v (C.polyHom y) ∈ C.LNBt := by
    intro y hy
    obtain ⟨hyB, hyW⟩ := Finset.mem_filter.1 hy
    have hvb' := hvb (C.polyHom y)
    refine Finset.mem_filter.2 ⟨C.mem_Bt_iff.2 (C.linf_le_iff.2 fun i => ?_), ?_⟩
    · have h1 : (((y + v (C.polyHom y)) i).natAbs : ℝ) ≤
          (y i).natAbs + (v (C.polyHom y) i).natAbs := by
        simp only [Pi.add_apply]
        exact_mod_cast Int.natAbs_add_le _ _
      have h2 : ((y i).natAbs : ℝ) ≤ C.linf y := by exact_mod_cast C.natAbs_le_linf y i
      have h3 : ((v (C.polyHom y) i).natAbs : ℝ) ≤ C.P.etaR := by
        have := hvb' i
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
      exact_mod_cast (show (((y + v (C.polyHom y)) i).natAbs : ℝ) ≤ C.P.W by linarith)
    · rw [PolyCtx.InLN_iff, map_add, hv]; ring
  have hmain := avg_lower C.polyHom C.wLap C.wLap_nonneg (C.rN : ZMod C.N) v hv _ hEnn
    (fun y t => C.wLap_shift_ge (hvb t)) C.LNBt Y hYX
  have hLsub : C.LNBt ⊆ C.Bt := Finset.filter_subset _ _
  rw [← C.Z0_eq_sum_w hYsub, ← C.Z0_eq_sum_w hLsub] at hmain
  -- the part of `B̃` outside `Y`
  have hsub : C.Bt \ Y ⊆ C.Bt.filter fun c => C.P.W < 2 * C.linf c := by
    intro c hc
    obtain ⟨hcB, hcY⟩ := Finset.mem_sdiff.1 hc
    refine Finset.mem_filter.2 ⟨hcB, ?_⟩
    have : ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) := fun h => hcY (Finset.mem_filter.2 ⟨hcB, h⟩)
    have h2 : (C.P.W : ℝ) < 2 * (C.linf c : ℝ) := by
      push_neg at this
      have : (0 : ℝ) ≤ C.linf c := by positivity
      linarith
    exact_mod_cast h2
  have hsplit : C.Z0 (C.Bt \ Y) + C.Z0 Y = C.Z0 C.Bt := Finset.sum_sdiff hYsub
  have hX := C.Z0_Bt_pos
  have hb1 : C.Z0 (C.Bt \ Y) ≤ C.Z0 C.Bt / 8 :=
    (C.Z0_mono hsub).trans (htail.trans (by
      have := L13_small (x := (C.P.N : ℝ)) (b := -15) hl10 (by norm_num)
      nlinarith))
  have hL0 := C.Z0_nonneg C.LNBt
  have hE' : (C.P.N : ℝ) * exp (C.αLap * (((C.d : ℝ) + 1) * C.P.etaR)) * C.Z0 C.LNBt ≤
      (C.P.N : ℝ) * (6 / 5) * C.Z0 C.LNBt :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE6 hNr.le) hL0
  nlinarith

/-! #### Chernoff bound on a larger cube, and the tile comparison for the tails -/

namespace PolyCtx

variable (C : PolyCtx)

/-- The cube `[-R, R]^{d+1}`. -/
def box (R : ℕ) : Finset C.Vec := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

theorem sum_box_exp (R : ℕ) (b : ℝ) : ∑ c ∈ C.box R, exp (-b * (C.l1 c : ℝ)) =
    (∑ x ∈ Finset.Icc (-(R : ℤ)) R, exp (-b * (x.natAbs : ℝ))) ^ (C.d + 1) := by
  have h : ∀ c : C.Vec, exp (-b * (C.l1 c : ℝ)) = ∏ i, exp (-b * ((c i).natAbs : ℝ)) := by
    intro c; unfold l1
    rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  calc ∑ c ∈ C.box R, exp (-b * (C.l1 c : ℝ))
      = ∑ c ∈ C.box R, ∏ i, exp (-b * ((c i).natAbs : ℝ)) := Finset.sum_congr rfl fun c _ => h c
    _ = ∏ i : Fin (C.d + 1), ∑ x ∈ Finset.Icc (-(R : ℤ)) R, exp (-b * (x.natAbs : ℝ)) :=
        (Finset.prod_univ_sum (fun _ => Finset.Icc (-(R : ℤ)) R)
          fun _ x => exp (-b * (x.natAbs : ℝ))).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem wsum_le_chernoff (R : ℕ) {S : Finset C.Vec} (hS : S ⊆ C.box R) {β t : ℝ} (hβ : 0 ≤ β)
    (ht : ∀ c ∈ S, t ≤ (C.l1 c : ℝ)) :
    ∑ c ∈ S, C.wLap c ≤ exp (-β * t) *
      (∑ x ∈ Finset.Icc (-(R : ℤ)) R,
        exp (-(C.αLap - β) * (x.natAbs : ℝ))) ^ (C.d + 1) := by
  rw [← C.sum_box_exp R (C.αLap - β)]
  calc ∑ c ∈ S, C.wLap c
      ≤ ∑ c ∈ S, exp (-β * t) * exp (-(C.αLap - β) * (C.l1 c : ℝ)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        unfold wLap
        rw [← exp_add]
        apply exp_le_exp.2
        have := mul_nonneg hβ (sub_nonneg.2 (ht c hc))
        nlinarith
    _ ≤ ∑ c ∈ C.box R, exp (-β * t) * exp (-(C.αLap - β) * (C.l1 c : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun c _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum]

theorem wsum_tail_final (R : ℕ) {S : Finset C.Vec} (hS : S ⊆ C.box R) {β t K : ℝ}
    (hβ0 : 0 ≤ β) (hβα : β < C.αLap) (ht : ∀ c ∈ S, t ≤ (C.l1 c : ℝ)) (hK0 : 0 ≤ K)
    (hK : 20 * C.αLap ≤ 9 * K * (C.αLap - β)) (hα1 : C.αLap ≤ 1 / 10)
    (hW : exp (-(C.αLap * C.P.W)) ≤ 1 / 20) :
    ∑ c ∈ S, C.wLap c ≤ exp (-β * t) * K ^ (C.d + 1) * C.Z0 C.Bt := by
  have hα0 : 0 < C.αLap := by linarith
  have hγ : 0 < C.αLap - β := by linarith
  have hT := geom_upper hγ (by linarith) R
  have hSf := geom_lower hα0 hα1 C.P.W hW
  have hTK := ratio_le hα0 hγ hK0 hT hSf hK
  have hT0 : 0 ≤ ∑ x ∈ Finset.Icc (-(R : ℤ)) R, exp (-(C.αLap - β) * (x.natAbs : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  calc ∑ c ∈ S, C.wLap c ≤ _ := C.wsum_le_chernoff R hS hβ0 ht
    _ ≤ exp (-β * t) * (K * ∑ x ∈ Finset.Icc (-(C.P.W : ℤ)) C.P.W,
          exp (-C.αLap * (x.natAbs : ℝ))) ^ (C.d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0 hTK _) (exp_pos _).le
    _ = exp (-β * t) * K ^ (C.d + 1) * C.Z0 C.Bt := by
        rw [C.Z0_Bt_eq, mul_pow, mul_assoc]

end PolyCtx

/-- The tile comparison for the `ℓ¹`- and `ℓ^∞`-tail sets of `P_Lap` (`paper.txt:2441–2447`):
averaging over the `N` cosets of `Λ` by short shifts, with the boundary layer
`{‖c̃‖_∞ > W − η}` handled on the larger cube `[−W−η, W+η]^{d+1}`. -/
theorem LN_tails_all : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (P.N * C.Z0 (C.LNBt.filter fun c => P.W < 4 * C.l1 c) ≤
      2 * C.Z0 (C.Bt.filter fun c => 24 * P.W < 100 * C.l1 c) + L13 P.N (-30) * C.Z0 C.Bt) ∧
    (P.N * C.Z0 (C.LNBt.filter fun c => 8 * C.linf c > 5 * P.W) ≤
      2 * C.Z0 (C.Bt.filter fun c => P.W < 2 * C.linf c) + L13 P.N (-30) * C.Z0 C.Bt) := by
  obtain ⟨N₀, hN₀⟩ := eta_params.and tail_params
  refine ⟨N₀, fun P hP hN => ?_⟩
  obtain ⟨⟨hL, hl10, hη, hη2⟩, ⟨hW0, hΛlo, hWΛ, hd, hl⟩⟩ := hN₀ P hP hN
  intro C hCP hH
  subst hCP
  classical
  have hNpos : 0 < C.P.N := by exact_mod_cast hL.N_pos
  haveI : NeZero C.N := ⟨hNpos.ne'⟩
  have hNr : (0 : ℝ) < C.P.N := by exact_mod_cast hNpos
  choose v hv hvb using fun t : ZMod C.N => C.short_rep_C hP hL hH ((C.rN : ZMod C.N) - t)
  have hη0 := C.P.etaR_nonneg
  have hΛ0pos : (0 : ℝ) < C.P.Λ0 := by linarith
  have hα0 : 0 < C.αLap := div_pos hΛ0pos hW0
  have hαW : C.αLap * C.P.W = C.P.Λ0 := by
    unfold PolyCtx.αLap; exact div_mul_cancel₀ _ hW0.ne'
  have hα1 : C.αLap ≤ 1 / 10 := by
    unfold PolyCtx.αLap; rw [div_le_iff₀ hW0]; linarith
  have hexpW : exp (-(C.αLap * C.P.W)) ≤ 1 / 20 := by
    rw [hαW]; exact exp_neg_le_of (by linarith)
  have hd' : ((C.d : ℕ) : ℝ) + 1 ≤ Lambda13 (C.P.N : ℝ) / 200 + 3 := hd
  have hE1 : C.αLap * (((C.d : ℝ) + 1) * C.P.etaR) ≤ 1 / 10 := by
    unfold PolyCtx.αLap
    rw [div_mul_eq_mul_div, div_le_iff₀ hW0]
    push_cast at hη2
    nlinarith
  have hd0 : (0 : ℝ) ≤ C.d := by positivity
  have hαη : C.αLap * C.P.etaR ≤ 1 / 10 := by
    nlinarith [mul_nonneg (mul_nonneg C.αLap_nonneg hd0) hη0]
  have hnη : ((C.d : ℝ) + 1) * C.P.etaR ≤ C.P.W / 1000 := by
    push_cast at hη2
    have h1 : 100 * (((C.d : ℝ) + 1) * C.P.etaR) ≤
        (C.P.Λ0 : ℝ) * (((C.d : ℝ) + 1) * C.P.etaR) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hE0' : 0 ≤ C.αLap * (((C.d : ℝ) + 1) * C.P.etaR) := by
    have := C.αLap_nonneg
    positivity
  have hE6 := exp_le_six_fifths hE0' hE1
  have hEnn : 0 ≤ exp (C.αLap * (((C.d : ℝ) + 1) * C.P.etaR)) := (exp_pos _).le
  have hLsub : C.LNBt ⊆ C.Bt := Finset.filter_subset _ _
  -- natural-number version of `η`
  have hηN : C.P.etaR ≤ (⌈C.P.etaR⌉₊ : ℝ) := Nat.le_ceil _
  have hηN1 : ((⌈C.P.etaR⌉₊ : ℕ) : ℝ) < C.P.etaR + 1 := Nat.ceil_lt_add_one hη0
  set ηN : ℕ := ⌈C.P.etaR⌉₊ with hηNdef
  have hvN : ∀ t i, (v t i).natAbs ≤ ηN := by
    intro t i
    have h := hvb t i
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
    exact_mod_cast h.trans hηN
  have hvR : ∀ t i, ((v t i).natAbs : ℝ) ≤ C.P.etaR := by
    intro t i
    have h := hvb t i
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  -- shifted points stay in `B̃` when `‖c̃‖_∞ + η ≤ W`
  have hshift_mem : ∀ (c : C.Vec) (t : ZMod C.N), c ∈ C.Bt → (C.linf c : ℝ) + C.P.etaR ≤ C.P.W →
      c - v t ∈ C.Bt := by
    intro c t hcB hcW
    refine C.mem_Bt_iff.2 (C.linf_le_iff.2 fun i => ?_)
    have h1 : (((c - v t) i).natAbs : ℝ) ≤ (c i).natAbs + (v t i).natAbs := by
      simp only [Pi.sub_apply]
      exact_mod_cast Int.natAbs_sub_le _ _
    have h2 : ((c i).natAbs : ℝ) ≤ C.linf c := by exact_mod_cast C.natAbs_le_linf c i
    have h3 := hvR t i
    exact_mod_cast (show (((c - v t) i).natAbs : ℝ) ≤ C.P.W by linarith)
  have hlinf_v : ∀ t, C.linf (v t) ≤ ηN := fun t => C.linf_le_iff.2 (hvN t)
  -- boundary layer: `N Σ_{L̃_N \ Y} w ≤ L_N(1/3, -31) Z₀(B̃)`
  have hbd : (C.P.N : ℝ) * C.Z0 (C.LNBt.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W)) ≤
      L13 C.P.N (-30) * C.Z0 C.Bt := by
    set X2 := C.LNBt.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) with hX2
    set Y2 := (C.box (C.P.W + ηN)).filter fun c => C.P.W < C.linf c + 2 * ηN with hY2
    have hX2B : X2 ⊆ C.Bt := (Finset.filter_subset _ _).trans hLsub
    have hmain := avg_upper C.polyHom C.wLap C.wLap_nonneg (C.rN : ZMod C.N) v hv _ hEnn
      (fun c t => C.wLap_shift_le (hvb t)) X2 Y2
      (fun c hc => (C.InLN_iff c).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2)
      (by
        intro c hc t
        obtain ⟨hcL, hcnot⟩ := Finset.mem_filter.1 hc
        obtain ⟨hcB, -⟩ := Finset.mem_filter.1 hcL
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
          have hci : (c i).natAbs ≤ C.P.W := C.linf_le_iff.1 (C.mem_Bt_iff.1 hcB) i
          have hvi := hvN t i
          simp only [Pi.sub_apply]
          omega
        · have h1 : C.linf c ≤ C.linf (c - v t) + C.linf (v t) := by
            have := C.linf_add_le (c - v t) (v t)
            rwa [sub_add_cancel] at this
          have h2 : C.P.W < C.linf c + ηN := by
            have h3 : (C.P.W : ℝ) < C.linf c + ηN := by
              push_neg at hcnot; linarith
            exact_mod_cast h3
          have := hlinf_v t
          omega)
    rw [← C.Z0_eq_sum_w hX2B] at hmain
    have hY2sub : Y2 ⊆ C.box (C.P.W + ηN) := Finset.filter_subset _ _
    have hbound := C.wsum_tail_final (C.P.W + ηN) hY2sub (β := 63 / 64 * C.αLap)
      (t := (C.P.W : ℝ) - 2 * ηN) (K := 143) (by linarith) (by linarith) (fun c hc => by
        have h1 := (Finset.mem_filter.1 hc).2
        have h2 : (C.P.W : ℝ) < C.linf c + 2 * ηN := by exact_mod_cast h1
        have h3 : (C.linf c : ℝ) ≤ C.l1 c := by exact_mod_cast C.linf_le_l1 c
        linarith) (by norm_num) (by linarith) hα1 hexpW
    have h143 : (143 : ℝ) ≤ exp 5 := by
      have h := Real.exp_one_gt_d9
      have : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (143 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h143n : (143 : ℝ) ^ (C.d + 1) ≤ exp ((C.d + 1 : ℕ) * 5) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h143 _
    have hA : -(63 / 64 * C.αLap) * ((C.P.W : ℝ) - 2 * ηN) =
        -(63 / 64) * C.P.Λ0 + 63 / 32 * (C.αLap * ηN) := by
      rw [← hαW]; ring
    have hαηN : C.αLap * ηN ≤ 1 / 5 := by
      nlinarith [mul_le_mul_of_nonneg_left hηN1.le hα0.le]
    have hexp : exp (-(63 / 64 * C.αLap) * ((C.P.W : ℝ) - 2 * ηN)) * 143 ^ (C.d + 1) ≤
        L13 C.P.N (-31) := by
      rw [hA]
      calc exp (-(63 / 64) * C.P.Λ0 + 63 / 32 * (C.αLap * ηN)) * 143 ^ (C.d + 1)
          ≤ exp (-(63 / 64) * C.P.Λ0 + 63 / 32 * (C.αLap * ηN)) * exp ((C.d + 1 : ℕ) * 5) :=
            mul_le_mul_of_nonneg_left h143n (exp_pos _).le
        _ = exp (-(63 / 64) * C.P.Λ0 + 63 / 32 * (C.αLap * ηN) + (C.d + 1 : ℕ) * 5) :=
            (exp_add _ _).symm
        _ ≤ L13 C.P.N (-31) := by
            unfold L13
            apply exp_le_exp.2
            push_cast
            nlinarith
    have h31 : L13 C.P.N (-31) ≤ L13 C.P.N (-30) / 8 := L13_le_frac hl10 (by norm_num)
    have hL30 : 0 ≤ L13 C.P.N (-30) := (L13_pos _ _).le
    have hZB := C.Z0_Bt_pos
    have hexp' : exp (-(63 / 64 * C.αLap) * ((C.P.W : ℝ) - 2 * ηN)) * 143 ^ (C.d + 1) * C.Z0 C.Bt ≤
        L13 C.P.N (-30) / 8 * C.Z0 C.Bt :=
      mul_le_mul_of_nonneg_right (hexp.trans h31) hZB.le
    have hE' : (C.P.N : ℝ) * C.Z0 X2 ≤ 6 / 5 * (L13 C.P.N (-30) / 8 * C.Z0 C.Bt) := by
      calc (C.P.N : ℝ) * C.Z0 X2 ≤ exp (C.αLap * (((C.d : ℝ) + 1) * C.P.etaR)) *
            ∑ y ∈ Y2, C.wLap y := hmain
        _ ≤ 6 / 5 * ∑ y ∈ Y2, C.wLap y :=
            mul_le_mul_of_nonneg_right hE6 (Finset.sum_nonneg fun y _ => C.wLap_nonneg y)
        _ ≤ 6 / 5 * (L13 C.P.N (-30) / 8 * C.Z0 C.Bt) :=
            mul_le_mul_of_nonneg_left (hbound.trans hexp') (by norm_num)
    have : 0 ≤ L13 C.P.N (-30) * C.Z0 C.Bt := mul_nonneg hL30 hZB.le
    nlinarith
  -- the good part: shifts stay inside `B̃`
  refine ⟨?_, ?_⟩
  · set X := C.LNBt.filter fun c => C.P.W < 4 * C.l1 c with hX
    set X1 := X.filter fun c => (C.linf c : ℝ) + C.P.etaR ≤ C.P.W with hX1
    set Xb := X.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) with hXb
    set Y1 := C.Bt.filter fun c => 24 * C.P.W < 100 * C.l1 c with hY1
    have hXB : X ⊆ C.Bt := (Finset.filter_subset _ _).trans hLsub
    have hX1B : X1 ⊆ C.Bt := (Finset.filter_subset _ _).trans hXB
    have hY1B : Y1 ⊆ C.Bt := Finset.filter_subset _ _
    have hmain := avg_upper C.polyHom C.wLap C.wLap_nonneg (C.rN : ZMod C.N) v hv _ hEnn
      (fun c t => C.wLap_shift_le (hvb t)) X1 Y1
      (fun c hc => (C.InLN_iff c).1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1).2)
      (by
        intro c hc t
        obtain ⟨hcX, hcW⟩ := Finset.mem_filter.1 hc
        obtain ⟨hcL, hc4⟩ := Finset.mem_filter.1 hcX
        obtain ⟨hcB, -⟩ := Finset.mem_filter.1 hcL
        refine Finset.mem_filter.2 ⟨hshift_mem c t hcB hcW, ?_⟩
        have h1 := C.l1_add_le' (c - v t) (v t)
        rw [sub_add_cancel] at h1
        have h1' : (C.l1 c : ℝ) ≤ C.l1 (c - v t) + C.l1 (v t) := by exact_mod_cast h1
        have h2 := C.l1_le_of_bound (hvb t)
        have h4 : (C.P.W : ℝ) < 4 * C.l1 c := by exact_mod_cast hc4
        have : (24 : ℝ) * C.P.W < 100 * (C.l1 (c - v t) : ℝ) := by
          linarith
        exact_mod_cast this)
    rw [← C.Z0_eq_sum_w hX1B, ← C.Z0_eq_sum_w hY1B] at hmain
    have hsplit : C.Z0 X = C.Z0 X1 + C.Z0 Xb :=
      (Finset.sum_filter_add_sum_filter_not X (fun c => (C.linf c : ℝ) + C.P.etaR ≤ C.P.W)
        C.GLap).symm
    have hXbsub : Xb ⊆ C.LNBt.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) := by
      intro c hc
      obtain ⟨hcX, hcn⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hcX).1, hcn⟩
    have hZ1 : 0 ≤ C.Z0 Y1 := C.Z0_nonneg _
    have hZb := C.Z0_mono hXbsub
    have hE' : (C.P.N : ℝ) * C.Z0 X1 ≤ 6 / 5 * C.Z0 Y1 :=
      hmain.trans (mul_le_mul_of_nonneg_right hE6 hZ1)
    rw [hsplit, mul_add]
    linarith [mul_le_mul_of_nonneg_left hZb hNr.le]
  · set X := C.LNBt.filter fun c => 8 * C.linf c > 5 * C.P.W with hX
    set X1 := X.filter fun c => (C.linf c : ℝ) + C.P.etaR ≤ C.P.W with hX1
    set Xb := X.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) with hXb
    set Y1 := C.Bt.filter fun c => C.P.W < 2 * C.linf c with hY1
    have hXB : X ⊆ C.Bt := (Finset.filter_subset _ _).trans hLsub
    have hX1B : X1 ⊆ C.Bt := (Finset.filter_subset _ _).trans hXB
    have hY1B : Y1 ⊆ C.Bt := Finset.filter_subset _ _
    have hmain := avg_upper C.polyHom C.wLap C.wLap_nonneg (C.rN : ZMod C.N) v hv _ hEnn
      (fun c t => C.wLap_shift_le (hvb t)) X1 Y1
      (fun c hc => (C.InLN_iff c).1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1).2)
      (by
        intro c hc t
        obtain ⟨hcX, hcW⟩ := Finset.mem_filter.1 hc
        obtain ⟨hcL, hc8⟩ := Finset.mem_filter.1 hcX
        obtain ⟨hcB, -⟩ := Finset.mem_filter.1 hcL
        refine Finset.mem_filter.2 ⟨hshift_mem c t hcB hcW, ?_⟩
        have h1 : C.linf c ≤ C.linf (c - v t) + C.linf (v t) := by
          have := C.linf_add_le (c - v t) (v t)
          rwa [sub_add_cancel] at this
        have h2 := hlinf_v t
        have hWbig : (8 : ℝ) * C.P.etaR + 8 ≤ C.P.W := by
          have : (1000 : ℝ) ≤ C.P.W := by linarith
          linarith
        have h3 : (C.linf c : ℝ) ≤ C.linf (c - v t) + ηN := by
          have : (C.linf c : ℝ) ≤ (C.linf (c - v t) : ℝ) + (C.linf (v t) : ℝ) := by
            exact_mod_cast h1
          have h4 : (C.linf (v t) : ℝ) ≤ ηN := by exact_mod_cast h2
          linarith
        have h8 : (5 : ℝ) * C.P.W < 8 * C.linf c := by exact_mod_cast hc8
        have : (C.P.W : ℝ) < 2 * (C.linf (c - v t) : ℝ) := by linarith
        exact_mod_cast this)
    rw [← C.Z0_eq_sum_w hX1B, ← C.Z0_eq_sum_w hY1B] at hmain
    have hsplit : C.Z0 X = C.Z0 X1 + C.Z0 Xb :=
      (Finset.sum_filter_add_sum_filter_not X (fun c => (C.linf c : ℝ) + C.P.etaR ≤ C.P.W)
        C.GLap).symm
    have hXbsub : Xb ⊆ C.LNBt.filter fun c => ¬ ((C.linf c : ℝ) + C.P.etaR ≤ C.P.W) := by
      intro c hc
      obtain ⟨hcX, hcn⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hcX).1, hcn⟩
    have hZ1 : 0 ≤ C.Z0 Y1 := C.Z0_nonneg _
    have hZb := C.Z0_mono hXbsub
    have hE' : (C.P.N : ℝ) * C.Z0 X1 ≤ 6 / 5 * C.Z0 Y1 :=
      hmain.trans (mul_le_mul_of_nonneg_right hE6 hZ1)
    rw [hsplit, mul_add]
    linarith [mul_le_mul_of_nonneg_left hZb hNr.le]

/-- Tile comparison for the `ℓ¹`-tail set (`paper.txt:2441–2446`). -/
theorem LN_tail_l1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    P.N * C.Z0 (C.LNBt.filter fun c => P.W < 4 * C.l1 c) ≤
      2 * C.Z0 (C.Bt.filter fun c => 24 * P.W < 100 * C.l1 c) + L13 P.N (-30) * C.Z0 C.Bt :=
  LN_tails_all.mono fun _ _ h C hCP hH => (h C hCP hH).1

/-- Tile comparison for the `ℓ^∞`-tail set (`paper.txt:2446–2447`). -/
theorem LN_tail_linf : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    P.N * C.Z0 (C.LNBt.filter fun c => 8 * C.linf c > 5 * P.W) ≤
      2 * C.Z0 (C.Bt.filter fun c => P.W < 2 * C.linf c) + L13 P.N (-30) * C.Z0 C.Bt :=
  LN_tails_all.mono fun _ _ h C hCP hH => (h C hCP hH).2

/-! #### L4.2(2): analytic steps (sorried) -/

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
