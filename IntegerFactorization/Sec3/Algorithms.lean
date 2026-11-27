import IntegerFactorization.Sec3.LatticeBox
import IntegerFactorization.Model.Prog
import IntegerFactorization.Sec3.LGProg
import IntegerFactorization.Sec3.WeightProg

/-!
# Algorithmic statements for §2–§3: Lagrange–Gauss cost (P2.3(1c)), evaluation of `w̃`
(L3.5(1), computability), non-skewness test and special-q box sampler (L3.6(2), algorithmic)
-/

namespace IntegerFactorization

open Model Real

theorem size_le_two_logb {n : ℕ} (hn : 2 ≤ n) : (Nat.size n : ℝ) ≤ 2 * logb 2 n := by
  have hpos : 0 < Nat.size n := Nat.size_pos.2 (by omega)
  have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
  have h2 : ((Nat.size n - 1 : ℕ) : ℝ) ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn
  have : ((Nat.size n - 1 : ℕ) : ℝ) = (Nat.size n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  linarith

/-- **P2.3(1c)**, **frame form (round 3b).** Lagrange–Gauss reduction (`Lattice2.lean`'s
`lagrangeGauss`) as a program: `O((ln B₀)³)` time and `O(ln B₀)` space for input bases with entries
bounded by `B₀`. The basis `[w₁.1, w₁.2, w₂.1, w₂.2]` is a fixed-arity input, so it stays in the
frame **scalars** (no variable-length data, hence empty arrays); the routine runs deterministically
from `runFr`. (Replaces the round-1 `Computes`/`run`-based statement.) -/
theorem prop_2_3_1_cost : ∃ (lg : Prog) (K : ℝ),
    ∀ w₁ w₂ : ℤ × ℤ, det2 w₁ w₂ ≠ 0 →
      let x : List ℤ := [w₁.1, w₁.2, w₂.1, w₂.2]
      ∀ ω, ∃ r, lg.runFr ⟨x, []⟩ ω = some r ∧
        r.out = (let rr := lagrangeGauss (x.getD 0 0, x.getD 1 0) (x.getD 2 0, x.getD 3 0)
                 [rr.1.1, rr.1.2, rr.2.1, rr.2.2]) ∧
        (r.time : ℝ) ≤ K * (logb 2 (2 + (x.map Int.natAbs).sum)) ^ 3 + K ∧
        (r.space : ℝ) ≤ K * logb 2 (2 + (x.map Int.natAbs).sum) + K := by
  refine ⟨LG.lgProg, 10 ^ 12, ?_⟩
  intro w₁ w₂ hdet x ω
  obtain ⟨r, hr, hout, ht, hs⟩ := LG.lg_runFr w₁ w₂ hdet ω
  have hsum : (x.map Int.natAbs).sum = w₁.1.natAbs + w₁.2.natAbs + w₂.1.natAbs + w₂.2.natAbs := by
    simp [x]; omega
  set n : ℕ := 2 + (w₁.1.natAbs + w₁.2.natAbs + w₂.1.natAbs + w₂.2.natAbs) with hn
  have hcast : ((2 : ℝ) + ((x.map Int.natAbs).sum : ℕ)) = (n : ℝ) := by
    rw [hsum, hn]; push_cast; ring
  have hL := size_le_two_logb (n := n) (by omega)
  have h0 : (0 : ℝ) ≤ (Nat.size n : ℝ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ logb 2 n := by linarith
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hout]; simp [x]
  · rw [hcast]
    have ht' : (r.time : ℝ) ≤ 10 ^ 11 * (Nat.size n : ℝ) ^ 3 := by exact_mod_cast ht
    have h3 := pow_le_pow_left₀ h0 hL 3
    have : (0 : ℝ) ≤ logb 2 n ^ 3 := by positivity
    nlinarith
  · rw [hcast]
    have hs' : (r.space : ℝ) ≤ 96 * (Nat.size n : ℝ) + 178 := by exact_mod_cast hs
    nlinarith

/-- **L3.5(1)** (computability), **frame form (round 3b).** Given `y₁, u₀` and the prime
factorization of `n`, the reduced fraction `w̃_{y₁,u₀}(n)` is computable in time and space
polynomial in the input length. The fixed parameters `y₁, u₀` go in the frame **scalars**; the
variable-length factorization word `fac` goes in **array `0`** (so the routine can iterate over it).
(Replaces the round-1 `Computes`/`run`-based statement.) -/
theorem lemma_3_5_1_eval : ∃ (ev : Prog) (K : ℝ),
    ∀ (y₁ u₀ : ℕ) (fac : List ℤ), 2 ^ 100 ≤ y₁ → 10 ≤ u₀ → Even fac.length →
      (∀ i, 2 * i < fac.length → (fac.getD (2 * i) 0).toNat.Prime) → 1 ≤ decodeFactored fac →
      let xlog : List ℤ := (y₁ : ℤ) :: (u₀ : ℤ) :: fac
      ∀ ω, ∃ r, ev.runFr ⟨[(y₁ : ℤ), (u₀ : ℤ)], [fac]⟩ ω = some r ∧
        r.out = (let w := wt y₁ u₀ (decodeFactored fac); [w.num, w.den]) ∧
        (r.time : ℝ) ≤ K * ((xlog.map fun z => (bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K ∧
        (r.space : ℝ) ≤ K * ((xlog.map fun z => (bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K := by
  obtain ⟨ev, K, hev⟩ := wt_prog
  refine ⟨ev, K, ?_⟩
  intro y₁ u₀ fac hy hu he hp hn xlog ω
  obtain ⟨r, hr, hout, ht, hs⟩ := hev y₁ u₀ fac hy hu he hp hn ω
  refine ⟨r, hr, ?_, ht, hs⟩
  rw [hout, weight_formula y₁ u₀ _ hy hu hn]

open Classical in
/-- **L3.6(2)** (algorithmic), **frame form (round 3b).** The non-skewness test runs in
`O((ln N)³)` time and `O(ln N)` space; one proposal of the exact rejection sampler for
`Unif(Λ_{q,r_q} ∩ B_q)` takes `O((ln N)²)` time and `O(ln N)` space, accepts with probability
`≥ 1/825` when `(q, r_q)` is non-skewed, and is uniform on `Λ_{q,r_q} ∩ B_q` given acceptance
(output `[]` = reject). Both routines take fixed-arity inputs, which stay in the frame **scalars**
(no variable-length data, empty arrays); the sampler draws its coins via `runFr`/`probFr`.
(Replaces the round-1 `Computes`/`run`-based statement.) -/
theorem lemma_3_6_2_alg : ∃ (test prop : Prog) (K : ℝ), EvParams fun P =>
    let T : ℝ := K * logb 2 P.N
    (∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q →
      ∀ ω, ∃ r, test.runFr ⟨[(q : ℤ), (rq : ℤ), (P.Sskew : ℤ)], []⟩ ω = some r ∧
        r.out = [if P.NonSkewed q rq then 1 else 0] ∧ (r.time : ℝ) ≤ T ^ 3 ∧
        (r.space : ℝ) ≤ T) ∧
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      let fr : Frame := ⟨[(q : ℤ), (rq : ℤ), (P.Efun q : ℤ)], []⟩
      (∀ ω, ∃ r, prop.runFr fr ω = some r ∧ (r.time : ℝ) ≤ T ^ 2 ∧ (r.space : ℝ) ≤ T ∧
        (r.out = [] ∨ ∃ w ∈ P.latBox q rq, r.out = [w.1, w.2])) ∧
      (1 / 825 : ENNReal) ≤ prop.probFr fr {o | o ≠ []} ∧
      ∀ w ∈ P.latBox q rq,
        prop.probFr fr {[w.1, w.2]} * (P.latBox q rq).card = prop.probFr fr {o | o ≠ []} := by
  sorry

end IntegerFactorization
