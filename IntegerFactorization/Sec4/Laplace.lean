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

open Classical in
/-- **L4.2(4)** multiplicative Laplace sub-averaging. The random shift `δ` has law `μ`
(finitely supported, nonnegative, total mass `1`) on `L ∩ [−Δ, Δ]^{d+1}`. -/
theorem lemma_4_2_4 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (cstar : C.Vec) (L : AddSubgroup C.Vec) (εtail : ℝ) (Δ : ℕ) (μ : C.Vec →₀ ℝ),
      let U := C.Bt.filter fun c => c - cstar ∈ L
      C.Z0 (U.filter fun c => 8 * C.linf c > 5 * P.W) ≤ εtail * C.Z0 U →
      (∀ δ ∈ μ.support, δ ∈ L ∧ C.linf δ ≤ Δ) → (∀ δ, 0 ≤ μ δ) → μ.sum (fun _ m => m) = 1 →
      1 ≤ Δ → 8 * Δ ≤ P.W →
      let εlip : ℝ := (P.d + 1) * P.Λ0 * Δ / P.W
      εlip ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc 0 1) →
        exp (-εlip) * C.E0 U Φ - εtail ≤ μ.sum (fun δ m => m * C.E0 U (fun c => Φ (c + δ))) ∧
        μ.sum (fun δ m => m * C.E0 U (fun c => Φ (c + δ))) ≤ exp εlip * C.E0 U Φ + εtail := by
  sorry

end IntegerFactorization
