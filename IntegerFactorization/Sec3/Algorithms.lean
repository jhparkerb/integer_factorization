import IntegerFactorization.Sec3.LatticeBox
import IntegerFactorization.Model.Prog

/-!
# Algorithmic statements for §2–§3: Lagrange–Gauss cost (P2.3(1c)), evaluation of `w̃`
(L3.5(1), computability), non-skewness test and special-q box sampler (L3.6(2), algorithmic)
-/

namespace IntegerFactorization

open Model Real

/-- **P2.3(1c)** Lagrange–Gauss reduction (`Lattice2.lean`'s `lagrangeGauss`) as a program:
`O((ln B₀)³)` time and `O(ln B₀)` space for input bases with entries bounded by `B₀`. -/
theorem prop_2_3_1_cost : ∃ (lg : Prog) (K : ℝ), lg.Computes
    (fun x => ∃ w₁ w₂ : ℤ × ℤ, det2 w₁ w₂ ≠ 0 ∧ x = [w₁.1, w₁.2, w₂.1, w₂.2])
    (fun x =>
      let r := lagrangeGauss (x.getD 0 0, x.getD 1 0) (x.getD 2 0, x.getD 3 0)
      [r.1.1, r.1.2, r.2.1, r.2.2])
    (fun x => K * (logb 2 (2 + (x.map Int.natAbs).sum)) ^ 3 + K)
    (fun x => K * logb 2 (2 + (x.map Int.natAbs).sum) + K) := by
  sorry

/-- The integer `n = ∏ pᵢ^{eᵢ}` encoded by `[p₁, e₁, …, p_k, e_k]`. -/
def decodeFactored : List ℤ → ℕ
  | p :: e :: rest => p.toNat ^ e.toNat * decodeFactored rest
  | _ => 1

/-- **L3.5(1)** (computability) Given `y₁, u₀` and the prime factorization of `n`, the reduced
fraction `w̃_{y₁,u₀}(n)` is computable in time and space polynomial in the input length. -/
theorem lemma_3_5_1_eval : ∃ (ev : Prog) (K : ℝ), ev.Computes
    (fun x => ∃ y₁ u₀ : ℕ, ∃ fac : List ℤ, 2 ^ 100 ≤ y₁ ∧ 10 ≤ u₀ ∧ x = (y₁ : ℤ) :: u₀ :: fac ∧
      Even fac.length ∧ (∀ i, 2 * i < fac.length → (fac.getD (2 * i) 0).toNat.Prime) ∧
      1 ≤ decodeFactored fac)
    (fun x =>
      let w := wt (x.getD 0 0).toNat (x.getD 1 0).toNat (decodeFactored (x.drop 2))
      [w.num, w.den])
    (fun x => K * ((x.map fun z => (bitlen z : ℝ)).sum + (x.getD 1 0 : ℝ) + 2) ^ K)
    (fun x => K * ((x.map fun z => (bitlen z : ℝ)).sum + (x.getD 1 0 : ℝ) + 2) ^ K) := by
  sorry

open Classical in
/-- **L3.6(2)** (algorithmic) The non-skewness test runs in `O((ln N)³)` time and `O(ln N)`
space; one proposal of the exact rejection sampler for `Unif(Λ_{q,r_q} ∩ B_q)` takes
`O((ln N)²)` time and `O(ln N)` space, accepts with probability `≥ 1/825` when `(q, r_q)` is
non-skewed, and is uniform on `Λ_{q,r_q} ∩ B_q` given acceptance (output `[]` = reject). -/
theorem lemma_3_6_2_alg : ∃ (test prop : Prog) (K : ℝ), EvParams fun P =>
    let T : ℝ := K * logb 2 P.N
    (test.Computes
      (fun x => ∃ q rq : ℕ, q.Prime ∧ P.B < q ∧ q ≤ P.Q0 ∧ rq < q ∧ x = [q, rq, P.Sskew])
      (fun x => [if P.NonSkewed (x.getD 0 0).toNat (x.getD 1 0).toNat then 1 else 0])
      (fun _ => T ^ 3) (fun _ => T)) ∧
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      let x : List ℤ := [q, rq, P.Efun q]
      (∀ ω, ∃ r, prop.run x ω = some r ∧ (r.time : ℝ) ≤ T ^ 2 ∧ (r.space : ℝ) ≤ T ∧
        (r.out = [] ∨ ∃ w ∈ P.latBox q rq, r.out = [w.1, w.2])) ∧
      (1 / 825 : ENNReal) ≤ prop.prob x {o | o ≠ []} ∧
      ∀ w ∈ P.latBox q rq,
        prop.prob x {[w.1, w.2]} * (P.latBox q rq).card = prop.prob x {o | o ≠ []} := by
  sorry

end IntegerFactorization
