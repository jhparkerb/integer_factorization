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

/-- **L4.2(1)** algebraic and Archimedean properties of `f_{c̃}`. -/
theorem lemma_4_2_1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c ∈ C.LNBt,
      (C.N : ℤ) ∣ C.f c C.g₀ C.g₁ ∧
      (C.fX c).map (Int.castRingHom (ZMod 3)) = C.h0 ∧
      Irreducible ((C.fX c).map (Int.castRingHom ℚ)) ∧
      (∀ a b : ℤ, Int.gcd a b = 1 → ¬ (3 : ℤ) ∣ C.f c a b) ∧
      (P.M : ℤ) + 1 ≤ C.coeff c (Fin.last _) ∧
      (C.coeff c (Fin.last _) : ℝ) ≤ P.M * (1 + 2 / P.Kξ) ∧
      C.coeff c (Fin.last _) % 3 = 1 ∧
      ∀ q : ℕ, P.B < q → q ≤ P.Q0 → ∀ w ∈ P.Bq q,
        P.M * (w.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ) ≤ C.f c w.1 w.2 ∧
        (C.f c w.1 w.2 : ℝ) ≤ P.M * (w.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) := by
  sorry

/-- **L4.2(2)**, global tails of `P₀` and `P_Lap`. -/
theorem lemma_4_2_2_tails : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    C.P0 C.Bt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt \ C.Bcore) ≤ L13 P.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt.filter fun c => 8 * C.linf c > 5 * P.W) ≤ L13 P.N (-5) := by
  sorry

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
  sorry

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

end IntegerFactorization
