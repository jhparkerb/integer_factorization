import IntegerFactorization.Sec3.WeightDefs
import IntegerFactorization.Sec3.WeightFormula
import IntegerFactorization.Sec3.WeightProgBound
import IntegerFactorization.Model.Prog

/-!
# Evaluation of `w̃_{y₁,u₀}(n)` from the factorization of `n` (Lemma 3.5(1), PDF pp. 18–19)

Skeleton for `lemma_3_5_1_eval` (`Sec3/Algorithms.lean`). The evaluator reads the
factorization word, aggregates the exponent of each prime (the word may repeat a prime),
and returns `1/∏ e_q!` or `1/(4u₀ ∏ e_q!)` (over the primes `q ∈ P(y₁)` of `n`) or `0`:

* `weight_formula` (mathematics): `w̃ = wtFormula`, the closed form of the count of
  representations `n = m₁ p₁ ⋯ p_{4u₀−1}`;
* `wt_prog` (program): a `Prog` that outputs the reduced fraction `wtFormula` within the stated
  cost.
-/

namespace IntegerFactorization

open Model

/-- **Closed form of `w̃`** (proof of L3.5(1), PDF p. 19, made explicit): the representations
`n = m₁ p₁ ⋯ p_{4u₀−1}` are the orderings of the multiset of primes of `n` in `P(y₁)`, plus
`m₁ = ` the off-part when `m₁` is composite. Count: multinomial `(4u₀)!/∏ e_q!` resp.
`(4u₀−1)!/∏ e_q!`. -/
theorem weight_formula (y₁ u₀ n : ℕ) (hy : 2 ^ 100 ≤ y₁) (hu : 10 ≤ u₀) (hn : 1 ≤ n) :
    wt y₁ u₀ n = wtFormula y₁ u₀ n :=
  WF.weight_formula_aux (le_trans (by norm_num) hy) (by omega) hn

namespace WP

theorem bitlen_ge_two {z : ℤ} (h : 2 ≤ z.toNat) : 2 ≤ bitlen z := by
  unfold bitlen
  apply Nat.lt_size.2
  simp only [pow_one]
  omega

/-- The word has at least one bit per entry (each prime has at least two). -/
theorem len_le_bitsum : ∀ (L : List ℤ), Even L.length →
    (∀ i, 2 * i < L.length → (L.getD (2 * i) 0).toNat.Prime) →
    L.length ≤ (L.map bitlen).sum
  | [], _, _ => by simp
  | [x], h, _ => by simp at h
  | p :: e :: rest, h, hP => by
    have h' : Even rest.length := by
      simp only [List.length_cons] at h
      rcases h with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have ih := len_le_bitsum rest h' (fun i hi => by
      have := hP (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Nat.mul_add] using this)
    have hp := hP 0 (by simp)
    have h2 : 2 ≤ bitlen p := bitlen_ge_two (by simpa using hp.two_le)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem abs_lt_of_mem {L : List ℤ} {z : ℤ} (hz : z ∈ L) :
    |z| < 2 ^ (L.map bitlen).sum := by
  have h1 : bitlen z ≤ (L.map bitlen).sum := List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
  have h2 : z.natAbs < 2 ^ bitlen z := Nat.lt_size_self _
  have h3 : z.natAbs < 2 ^ (L.map bitlen).sum :=
    h2.trans_le (Nat.pow_le_pow_right (by norm_num) h1)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

end WP

/-- **The evaluator program** (variable-length word in array `0`, scalars `[y₁, u₀]`). -/
theorem wt_prog : ∃ (ev : Prog) (K : ℝ),
    ∀ (y₁ u₀ : ℕ) (fac : List ℤ), 2 ^ 100 ≤ y₁ → 10 ≤ u₀ → Even fac.length →
      (∀ i, 2 * i < fac.length → (fac.getD (2 * i) 0).toNat.Prime) → 1 ≤ decodeFactored fac →
      let xlog : List ℤ := (y₁ : ℤ) :: (u₀ : ℤ) :: fac
      ∀ ω, ∃ r, ev.runFr ⟨[(y₁ : ℤ), (u₀ : ℤ)], [fac]⟩ ω = some r ∧
        r.out = (let w := wtFormula y₁ u₀ (decodeFactored fac); [w.num, w.den]) ∧
        (r.time : ℝ) ≤ K * ((xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K ∧
        (r.space : ℝ) ≤ K * ((xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K := by
  refine ⟨WP.evProg, 48, ?_⟩
  intro y u fac hy hu hev hP hdec xlog ω
  set B : ℕ := (xlog.map Model.bitlen).sum with hB
  have hyB : y < 2 ^ B := by
    have := WP.abs_lt_of_mem (L := xlog) (z := (y : ℤ)) (by simp [xlog])
    rw [abs_of_nonneg (by positivity), ← hB] at this
    exact_mod_cast this
  have huB : u < 2 ^ B := by
    have := WP.abs_lt_of_mem (L := xlog) (z := (u : ℤ)) (by simp [xlog])
    rw [abs_of_nonneg (by positivity), ← hB] at this
    exact_mod_cast this
  have hfacB : ∀ z ∈ fac, |z| < 2 ^ B := fun z hz =>
    WP.abs_lt_of_mem (L := xlog) (z := z) (by simp [xlog, hz])
  have hlenB : fac.length ≤ B := by
    have h1 := WP.len_le_bitsum fac hev hP
    have h2 : (xlog.map Model.bitlen).sum = Model.bitlen y + (Model.bitlen u +
        (fac.map Model.bitlen).sum) := by simp [xlog]
    omega
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_two_pow) hy
  have hu1 : 1 ≤ u := by omega
  let cx : WP.Ctx := ⟨fac, y, u, B, hev, fun j hj => hP j (by omega), hyB, huB, hfacB, hlenB,
    hy1, hu1⟩
  obtain ⟨r, hr, fr', hout, hq, ht, hs⟩ := LG.spec_runFr (p := WP.evProg)
    (P := fun fr => fr = ⟨[(y : ℤ), (u : ℤ)], [fac]⟩) (WP.main_spec cx) rfl ω
  obtain ⟨ρ, A, rfl, hb, hA⟩ := hq
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hout, WP.getAr_enc, ite_eq_left rfl]
    exact hA
  · have hsum : (xlog.map fun z => (Model.bitlen z : ℝ)).sum = (B : ℝ) := by
      rw [hB, Nat.cast_list_sum, List.map_map]; rfl
    have hN : (xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u : ℝ) + 2 = (cx.N : ℝ) := by
      rw [hsum]; unfold WP.Ctx.N; push_cast; rfl
    have hN2 := cx.N_ge
    have h36 : 2 ^ 36 ≤ cx.N ^ 36 := Nat.pow_le_pow_left hN2 36
    have hTn : r.time ≤ cx.N ^ 48 := calc
      r.time ≤ WP.Ttot cx := ht
      _ ≤ 2 ^ 36 * cx.N ^ 8 := cx.Ttot_le
      _ ≤ cx.N ^ 36 * cx.N ^ 8 := Nat.mul_le_mul_right _ h36
      _ = cx.N ^ 44 := by ring
      _ ≤ cx.N ^ 48 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hN, show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (r.time : ℝ) ≤ ((cx.N ^ 48 : ℕ) : ℝ) := by exact_mod_cast hTn
      _ = (cx.N : ℝ) ^ 48 := by push_cast; ring
      _ ≤ ((48 : ℕ) : ℝ) * (cx.N : ℝ) ^ 48 := le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hsum : (xlog.map fun z => (Model.bitlen z : ℝ)).sum = (B : ℝ) := by
      rw [hB, Nat.cast_list_sum, List.map_map]; rfl
    have hN : (xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u : ℝ) + 2 = (cx.N : ℝ) := by
      rw [hsum]; unfold WP.Ctx.N; push_cast; rfl
    have hN2 := cx.N_ge
    have h8 : 2 ^ 8 ≤ cx.N ^ 8 := Nat.pow_le_pow_left hN2 8
    have hSn : r.space ≤ cx.N ^ 48 := calc
      r.space ≤ WP.Fb cx.Z cx.La := hs
      _ ≤ 256 * cx.N ^ 4 := cx.Fb_le
      _ ≤ cx.N ^ 8 * cx.N ^ 4 := Nat.mul_le_mul_right _ (by simpa using h8)
      _ = cx.N ^ 12 := by ring
      _ ≤ cx.N ^ 48 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hN, show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (r.space : ℝ) ≤ ((cx.N ^ 48 : ℕ) : ℝ) := by exact_mod_cast hSn
      _ = (cx.N : ℝ) ^ 48 := by push_cast; ring
      _ ≤ ((48 : ℕ) : ℝ) * (cx.N : ℝ) ^ 48 := le_mul_of_one_le_left (by positivity) (by norm_num)

end IntegerFactorization
