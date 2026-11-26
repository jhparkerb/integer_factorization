import IntegerFactorization.Sec4.Level0

/-!
# Lemma 4.4 — local second-moment concentration across all descent levels
(`paper.txt:2855–3128`) — items L4.4(1), L4.4(2)

The statement and proof skeleton of L4.4(1) are in `Sec4/Lemma441.lean`; this file has the
definitions, the algebra of the product expectation `E2`, and L4.4(2).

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

/-! ### Algebra of the product expectation `E2` -/

theorem Z0_nonneg (U : Finset C.Vec) : 0 ≤ C.Z0 U :=
  Finset.sum_nonneg fun c _ => C.GLap_nonneg c

theorem E2_mono {U U' : Finset C.Vec} {Φ Ψ : C.Vec → C.Vec → ℝ}
    (h : ∀ c ∈ U, ∀ c' ∈ U', Φ c c' ≤ Ψ c c') : C.E2 U U' Φ ≤ C.E2 U U' Ψ := by
  unfold E2
  apply div_le_div_of_nonneg_right _ (mul_nonneg (C.Z0_nonneg U) (C.Z0_nonneg U'))
  refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun c' hc' => ?_
  exact mul_le_mul_of_nonneg_left (h c hc c' hc') (mul_nonneg (C.GLap_nonneg c) (C.GLap_nonneg c'))

theorem E2_add (U U' : Finset C.Vec) (Φ Ψ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' (fun c c' => Φ c c' + Ψ c c') = C.E2 U U' Φ + C.E2 U U' Ψ := by
  unfold E2
  simp only [mul_add, Finset.sum_add_distrib, add_div]

theorem E2_const_mul (U U' : Finset C.Vec) (a : ℝ) (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' (fun c c' => a * Φ c c') = a * C.E2 U U' Φ := by
  unfold E2
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c' _ => by ring

theorem E2_sum {ι : Type} (s : Finset ι) (U U' : Finset C.Vec) (Φ : ι → C.Vec → C.Vec → ℝ) :
    C.E2 U U' (fun c c' => ∑ i ∈ s, Φ i c c') = ∑ i ∈ s, C.E2 U U' (Φ i) := by
  unfold E2
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  calc _ = ∑ c ∈ U, ∑ i ∈ s, ∑ c' ∈ U', C.GLap c * C.GLap c' * Φ i c c' :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem E2_left {U U' : Finset C.Vec} (h : C.Z0 U' ≠ 0) (φ : C.Vec → ℝ) :
    C.E2 U U' (fun c _ => φ c) = C.E0 U φ := by
  unfold E2 E0
  have : ∀ c, ∑ c' ∈ U', C.GLap c * C.GLap c' * φ c = C.GLap c * φ c * C.Z0 U' := by
    intro c
    unfold Z0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [this]
  rw [← Finset.sum_mul, mul_comm (C.Z0 U), ← div_div, mul_div_assoc, div_self h, mul_one]

theorem E2_right {U U' : Finset C.Vec} (h : C.Z0 U ≠ 0) (φ : C.Vec → ℝ) :
    C.E2 U U' (fun _ c' => φ c') = C.E0 U' φ := by
  unfold E2 E0
  have : ∑ c ∈ U, ∑ c' ∈ U', C.GLap c * C.GLap c' * φ c' =
      C.Z0 U * ∑ c' ∈ U', C.GLap c' * φ c' := by
    unfold Z0
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  rw [this, mul_div_mul_left _ _ h]

open Classical in
theorem E0_ind (U A : Finset C.Vec) :
    C.E0 U (fun c => if c ∈ A then 1 else 0) = C.P0 U A := by
  unfold E0 P0 Z0
  congr 1
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by by_cases h : c ∈ A <;> simp [h]

open Classical in
/-- `E_{P_Lap^{⊗2}}[1_A(c̃⁽¹⁾) + 1_A(c̃⁽²⁾)] = 2 P_Lap(A)`. -/
theorem E2_pair {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (A : Finset C.Vec) :
    C.E2 U U (fun c c' => (if c ∈ A then 1 else 0) + (if c' ∈ A then 1 else 0)) =
      2 * C.P0 U A := by
  rw [C.E2_add, C.E2_left h, C.E2_right h, C.E0_ind]
  ring

theorem GLap_pos {c : C.Vec} (hc : c ∈ C.Bt) : 0 < C.GLap c := by
  unfold GLap; rw [if_pos hc]; positivity

theorem LNBt_subset : C.LNBt ⊆ C.Bt := by
  classical
  intro c hc
  unfold LNBt at hc
  exact (Finset.mem_filter.1 (by convert hc)).1

end PolyCtx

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
