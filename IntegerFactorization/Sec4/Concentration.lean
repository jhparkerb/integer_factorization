import IntegerFactorization.Sec4.Level0

/-!
# Lemma 4.4 — local second-moment concentration across all descent levels
(`paper.txt:2855–3128`) — items L4.4(1), L4.4(2)

Notation: the paper's sides `ι` (the side carrying the special prime `q`) and `ι' = 3 − ι` are
written `S` ("special") and `O` ("other"). The statement is symmetric in `ι`, so the index is not
kept.
-/

namespace IntegerFactorization

open Real

/-- A descent node (Lemma 4.4(1)): bucket `j`, special prime `q`, residue `r_q`, ancestors
`a*_t ∈ B_{p_t}` with `p_t ∈ I_{j_t}`, and ancestor values `y*_{t,S}`, `y*_{t,O}`. -/
structure NodeData where
  j : ℕ
  q : ℕ
  rq : ℕ
  r : ℕ
  astar : Fin r → ℤ × ℤ
  yS : Fin r → ℕ
  yO : Fin r → ℕ
  p : Fin r → ℕ
  jj : Fin r → ℕ

namespace NodeData

variable (D : NodeData)

/-- The `AncestorData` of Lemma 3.6(4), with `y*_t = y*_{t,1} y*_{t,2}`. -/
def anc : AncestorData := ⟨D.q, D.rq, D.r, D.astar, fun t => D.yS t * D.yO t⟩

end NodeData

namespace PolyCtx

variable (C : PolyCtx)

/-- Hypotheses on a node in Lemma 4.4(1). -/
def NodeHyp (D : NodeData) : Prop :=
  D.j < C.P.J ∧ D.q.Prime ∧ C.P.InBucket D.j D.q ∧ D.q ∉ C.P.Qexc ∧ D.rq < D.q ∧
    C.P.NonSkewed D.q D.rq ∧ D.r ≤ (C.P.J + 1) / 2 ∧
    (∀ t, D.jj t < C.P.J ∧ C.P.InBucket (D.jj t) (D.p t) ∧ D.astar t ∈ C.P.Bq (D.p t) ∧
      Int.gcd (D.astar t).1 (D.astar t).2 = 1 ∧
      Int.gcd ((D.astar t).1 * C.g₁ - (D.astar t).2 * C.g₀) C.N = 1 ∧
      1 ≤ D.yS t ∧ D.yS t ≤ C.N ∧ 1 ≤ D.yO t ∧ D.yO t ≤ C.N ∧ ¬ D.q ∣ D.yO t) ∧
    (∀ t₁ t₂ : Fin D.r, (t₂ : ℕ) = t₁ + 1 → D.jj t₁ + 2 ≤ D.jj t₂) ∧
    (∀ t : Fin D.r, (t : ℕ) + 1 = D.r → D.jj t + 2 ≤ D.j) ∧
    ¬ D.q ∣ D.anc.Ranc

open Classical in
/-- `U_S = {c̃ ∈ B̃ : f_{c̃}(a*_t) = y*_{t,S} ∀ t, f_{c̃}(r_q, 1) ≡ 0 (mod q)}`. -/
noncomputable def sliceS (D : NodeData) : Finset C.Vec :=
  C.Bt.filter fun c => (∀ t, C.f c (D.astar t).1 (D.astar t).2 = D.yS t) ∧ (D.q : ℤ) ∣ C.f c D.rq 1

open Classical in
/-- `U_O = {c̃ ∈ B̃ : f_{c̃}(a*_t) = y*_{t,O} ∀ t}`. -/
noncomputable def sliceO (D : NodeData) : Finset C.Vec :=
  C.Bt.filter fun c => ∀ t, C.f c (D.astar t).1 (D.astar t).2 = D.yO t

/-- Tuned parameters `(u_{1,a}, y_{1,a})` for `(M a^d / q, y(j))`. -/
noncomputable def tuned1 (D : NodeData) (w : ℤ × ℤ) : ℕ × ℕ :=
  C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.d / D.q) (min (D.j + 2) C.P.J)

/-- Tuned parameters `(u_{2,a}, y_{2,a})` for `(M a^d, y(j))`. -/
noncomputable def tuned2 (D : NodeData) (w : ℤ × ℤ) : ℕ × ℕ :=
  C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.d) (min (D.j + 2) C.P.J)

noncomputable def ν1 (D : NodeData) (w : ℤ × ℤ) : ℝ :=
  nu ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.d / D.q) (C.tuned1 D w).2 (C.tuned1 D w).1
noncomputable def ν2 (D : NodeData) (w : ℤ × ℤ) : ℝ :=
  nu ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.d) (C.tuned2 D w).2 (C.tuned2 D w).1

/-- `X_a(c̃_S, c̃_O) = w̃_{y_{1,a},u_{1,a}}(f_{c̃_S}(a)/q) · w̃_{y_{2,a},u_{2,a}}(f_{c̃_O}(a))`. -/
noncomputable def Xa (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec) : ℝ :=
  (wt (C.tuned1 D w).2 (C.tuned1 D w).1 (C.f cS w.1 w.2 / D.q) : ℝ) *
    (wt (C.tuned2 D w).2 (C.tuned2 D w).1 (C.f cO w.1 w.2) : ℝ)

/-- `μ_node(q) = ∑_{primitive a ∈ Λ_{q,r_q} ∩ B_q} ν₁(a) ν₂(a)`. -/
noncomputable def μnode (D : NodeData) : ℝ :=
  ∑ w ∈ C.P.latBoxPrim D.q D.rq, C.ν1 D w * C.ν2 D w

/-- `Y_forb(a) = R_anc ∏_t Δ_t(a) y*_{t,1} y*_{t,2}`. -/
def Yforb (D : NodeData) (w : ℤ × ℤ) : ℕ :=
  D.anc.Ranc * ∏ t, D.anc.Δ t w * D.yS t * D.yO t

/-- The skew event `E_sk(a)`. -/
def Esk (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec) : Prop :=
  (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2, (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
    (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨
    ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
      (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2

/-- Expectation under the product law `P₀(·|U) ⊗ P₀(·|U')`. -/
noncomputable def E2 (U U' : Finset C.Vec) (Φ : C.Vec → C.Vec → ℝ) : ℝ :=
  (∑ c ∈ U, ∑ c' ∈ U', C.GLap c * C.GLap c' * Φ c c') / (C.Z0 U * C.Z0 U')

end PolyCtx

open Classical in
/-- **L4.4(1)** local second-moment concentration at algebraic nodes, under
`P_Lap(·|U_S ∩ L̃_N) ⊗ P_Lap(·|U_O ∩ L̃_N)` (`lap = true`) and under `P₀(·|U_S) ⊗ P₀(·|U_O)`
(`lap = false`), for every set `A_clean` with the properties of Lemma 3.6(4). -/
theorem lemma_4_4_1 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    ∀ D : NodeData, C.NodeHyp D →
      (C.sliceS D ∩ C.Bcore).Nonempty → (C.sliceO D ∩ C.Bcore).Nonempty →
      ∀ Aclean, P.CleanSet C.g₀ C.g₁ D.anc Aclean →
      L13 P.N 2.04 ≤ C.μnode D ∧
      ∀ lap : Bool,
        let US := if lap then C.sliceS D ∩ C.LNBt else C.sliceS D
        let UO := if lap then C.sliceO D ∩ C.LNBt else C.sliceO D
        (∀ w ∈ Aclean, C.E2 US UO (C.Xa D w) ≤
          (1 + exp (-26 * P.llN ^ 2)) * C.ν1 D w * C.ν2 D w) ∧
        C.E2 US UO (fun cS cO =>
            if ∑ w ∈ Aclean, C.Xa D w cS cO < C.μnode D / 2 then 1 else 0) ≤
          exp (-25 * P.llN ^ 2) ∧
        C.E2 US UO (fun cS cO =>
            ∑ w ∈ Aclean, if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
          L13 P.N (-0.4) * C.μnode D := by
  sorry

namespace PolyCtx

variable (C : PolyCtx)

/-- Level-0 tuned parameters `(u_{2,a}, y_{2,a})` for `(M a^d, Y₂)`. -/
noncomputable def tuned0 (w : ℤ × ℤ) : ℕ × ℕ := C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.d) 2

/-- `X_a^{(0)}(c̃) = w̃_{y_{2,a},u_{2,a}}(f_{c̃}(a))`. -/
noncomputable def X0a (w : ℤ × ℤ) (c : C.Vec) : ℝ :=
  (wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) : ℝ)

noncomputable def ν0 (w : ℤ × ℤ) : ℝ :=
  nu ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.d) (C.tuned0 w).2 (C.tuned0 w).1

/-- `μ_root(q₀) = ∑_{a ∈ R_{q₀}(g₀,g₁)} ν(M a^d; y_{2,a}, u_{2,a})`. -/
noncomputable def μroot (q₀ : ℕ) : ℝ := ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, C.ν0 w

/-- `E_sk^{(0)}(a)`: `f_{c̃}(a)` has a prime divisor in `P_bad(a, 1; y_{2,a})`. -/
def Esk0 (w : ℤ × ℤ) (c : C.Vec) : Prop :=
  ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2

end PolyCtx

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
  sorry

end IntegerFactorization
