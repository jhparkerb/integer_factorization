import IntegerFactorization.ClassicalInputs

/-!
# Lemma 3.3 — truncated Brun sieve on short intervals (`paper.txt:1237–1333`) — item L3.3

Proof outline (PDF p. 17). Write `P` (resp. `Q`) for the primes of `m′` that are `≤ z` (resp.
`> z`), `k := 2ℓ₀`, and `e_s := ∏_{p ∈ s} p` for `s ⊆ P`.
* `Q`-removal: at most `#Q (len/z + 1)` integers of `J₀` have a prime factor in `Q`.
* Truncated inclusion–exclusion (`Brun.brun_pointwise`, `Brun.sieve_approx`):
  `|1_{(n, P) = 1} − ∑_{s ⊆ P_n, #s < k} (−1)^{#s}| ≤ #{s ⊆ P_n : #s = k}`.
* At most `z^k` sets `s ⊆ P` with `#s ≤ k` (`Brun.card_small_subsets`).
* Tail `∑_{s ⊆ P, #s ≥ k} 1/e_s ≤ e^{−ℓ₀}` (`Brun.tail_exp`). Instead of the paper's
  `m! ≥ (m/e)^m` we use Rankin's trick with `t = 4` and the elementary bound
  `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1` (`Brun.sum_inv_primes_le`, Chebyshev's `(2m)#/m# ≤ 4^m` on
  dyadic blocks) — the same input as the paper's `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1`.
-/

namespace IntegerFactorization

open Real

/-- The integers in `J₀ = [α, β]` (`closed = true`) or `J₀ = (α, β]` (`closed = false`). -/
noncomputable def intsIn (closed : Bool) (α β : ℝ) : Finset ℤ :=
  if closed then Finset.Icc ⌈α⌉ ⌊β⌋ else Finset.Ioc ⌊α⌋ ⌊β⌋

/-- `ω(m)`, the number of distinct prime factors. -/
abbrev omega (m : ℕ) : ℕ := m.primeFactors.card

theorem mem_intsIn (closed : Bool) (α β : ℝ) (z : ℤ) :
    z ∈ intsIn closed α β ↔
      (if closed then α ≤ (z : ℝ) else α < (z : ℝ)) ∧ (z : ℝ) ≤ β := by
  cases closed
  · simp [intsIn, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  · simp [intsIn, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

namespace Brun

open Finset

/-- `e_s = ∏_{p ∈ s} p`. -/
def sqP (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- "`n` has no prime factor in `A`". -/
def CopA (A : Finset ℕ) (n : ℤ) : Prop := ∀ p ∈ A, ¬ (p : ℤ) ∣ n

instance (A : Finset ℕ) (n : ℤ) : Decidable (CopA A n) := by unfold CopA; infer_instance

/-! ### Counting integers in `J₀` -/

/-- `J₀ ∩ ℤ` has `len(J₀) ± 1` elements. -/
theorem card_intsIn (closed : Bool) (α β : ℝ) (h : α ≤ β) :
    |((intsIn closed α β).card : ℝ) - (β - α)| ≤ 1 := by
  sorry

/-- The multiples of `d` in `J₀` are `d · ((d⁻¹ J₀) ∩ ℤ)`. -/
theorem intsIn_filter_dvd (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d) :
    (intsIn closed α β).filter (fun n => (d : ℤ) ∣ n) =
      (intsIn closed (α / d) (β / d)).map
        ⟨fun m => (d : ℤ) * m, mul_right_injective₀ (by exact_mod_cast hd.ne')⟩ := by
  sorry

/-- `|#{n ∈ J₀ : d ∣ n} − len(J₀)/d| ≤ 1` (`paper.txt:1306`). -/
theorem card_mult (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d) (h : α ≤ β) :
    |(((intsIn closed α β).filter (fun n => (d : ℤ) ∣ n)).card : ℝ) - (β - α) / d| ≤ 1 := by
  sorry

/-! ### Truncated inclusion–exclusion -/

/-- Brun's pointwise inequality (PDF p. 17), via `∑_{j<k} (−1)^j C(b, j) = (−1)^{k−1} C(b−1, k−1)`. -/
theorem brun_pointwise (B : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    |(if B = ∅ then (1 : ℝ) else 0) - ∑ s ∈ B.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card|
      ≤ ((B.powersetCard k).card : ℝ) := by
  sorry

/-- For a set `s` of primes, `e_s ∣ n` iff every `p ∈ s` divides `n`. -/
theorem sqP_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℤ) :
    ((sqP s : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ s, (p : ℤ) ∣ n := by
  sorry

/-- The truncated sieve applied to a weight `f` with `‖f‖ ≤ 1`. -/
theorem sieve_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Finset ℤ) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (f : ℤ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ N.filter (CopA A), f n -
        ∑ s ∈ A.powerset.filter (fun s => s.card < k),
          ((-1 : ℝ) ^ s.card) • ∑ n ∈ N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n), f n‖ ≤
      ∑ s ∈ A.powersetCard k, ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) := by
  sorry

/-- At most `z^K` sets `s ⊆ A` with `#s ≤ K` when all primes of `A` are `≤ z` (their products
are distinct integers in `[1, z^K]`). -/
theorem card_small_subsets (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z)
    (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (K : ℕ) :
    ((A.powerset.filter (fun s => s.card ≤ K)).card : ℝ) ≤ z ^ K := by
  sorry

/-! ### The tail `∑_{#s ≥ k} 1/e_s` -/

/-- Rankin's trick: `∑_{s ⊆ A, #s ≥ k} 1/e_s ≤ t^{−k} ∏_{p ∈ A} (1 + t/p)` for `t ≥ 1`. -/
theorem tail_le_rankin (A : Finset ℕ) (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s ≤
      (∏ p ∈ A, (1 + t / p)) / t ^ k := by
  sorry

/-- Chebyshev on a dyadic block: `∑_{m < p ≤ 2m} 1/p ≤ 2/N` for `m = 2^N`, `N ≥ 1`
(from `∏_{m < p ≤ 2m} p ∣ C(2m, m) ≤ 4^m`). -/
theorem block_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Ico (2 ^ N + 1) (2 ^ N + 2 ^ N + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 / N := by
  sorry

/-- `∑_{p ≤ 2^N} 1/p ≤ −2.3 + 2 H_{N−1}` for `N ≥ 4` (the primes `≤ 16` give `≤ 1.344`). -/
theorem sum_inv_primes_pow_two (N : ℕ) (hN : 4 ≤ N) :
    ∑ p ∈ (Finset.range (2 ^ N + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      -2.3 + 2 * (harmonic (N - 1) : ℝ) := by
  sorry

/-- `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1` for `z ≥ 16` (cf. `paper.txt:1296`). -/
theorem sum_inv_primes_le (z : ℝ) (hz : 16 ≤ z) :
    ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * log (log z) + 1 := by
  sorry

/-- The tail bound used twice in Lemma 3.3 (PDF p. 17, "summing over all `m ≥ 2ℓ₀`"). -/
theorem tail_exp (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 16 ≤ z)
    (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (ℓ₀ : ℕ) (hℓ : 8 * log (log z) ≤ ℓ₀) :
    ∑ s ∈ A.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s ≤ exp (-(ℓ₀ : ℝ)) := by
  sorry

/-- Euler product as a full Möbius sum: `∏_{p ∈ A} (1 − 1/p) = ∑_{s ⊆ A} (−1)^{#s}/e_s`. -/
theorem euler_prod_eq (A : Finset ℕ) :
    ∏ p ∈ A, (1 - (1 : ℝ) / p) = ∑ s ∈ A.powerset, (-1 : ℝ) ^ s.card / sqP s := by
  sorry

/-! ### Removing the large primes `Q` and the totient -/

/-- `φ(m)/m = ∏_{p ∣ m} (1 − 1/p)`. -/
theorem totient_div_eq (m : ℕ) (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / p) := by
  sorry

/-- `|∏_P (1 − 1/p) − ∏_{P ∪ Q} (1 − 1/p)| ≤ #Q/z` when all `q ∈ Q` exceed `z > 0`. -/
theorem euler_prod_sub_le (P Q : Finset ℕ) (hPQ : Disjoint P Q) (z : ℝ) (hz : 0 < z)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : ∀ q ∈ Q, z < q) :
    |∏ p ∈ P, (1 - (1 : ℝ) / p) - ∏ p ∈ P ∪ Q, (1 - (1 : ℝ) / p)| ≤ Q.card / z := by
  sorry

/-- At most `#Q (len/z + 1)` integers of `J₀` have a prime factor in `Q` (`paper.txt:1256`). -/
theorem card_not_copA_le (closed : Bool) (α β : ℝ) (h : α ≤ β) (Q : Finset ℕ) (z : ℝ)
    (hz : 0 < z) (hQ : ∀ q ∈ Q, z < q) :
    (((intsIn closed α β).filter (fun n => ¬ CopA Q n)).card : ℝ) ≤
      Q.card * ((β - α) / z + 1) := by
  sorry

/-- Removing the condition "coprime to `Q`" changes a weighted sum by at most the number of
integers having a prime factor in `Q`. -/
theorem removal {E : Type*} [NormedAddCommGroup E] (N : Finset ℤ) (P Q : Finset ℕ)
    (f : ℤ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ N.filter (CopA (P ∪ Q)), f n - ∑ n ∈ N.filter (CopA P), f n‖ ≤
      ((N.filter (fun n => ¬ CopA Q n)).card : ℝ) := by
  sorry

/-- `gcd(n, m′) = 1` iff no prime of `m′` divides `n`. -/
theorem gcd_eq_one_iff (m : ℕ) (n : ℤ) : Int.gcd n m = 1 ↔ CopA m.primeFactors n := by
  sorry

/-! ### The character sums -/

/-- Pólya–Vinogradov on `(d⁻¹ J₀) ∩ ℤ`: `‖∑_{n ∈ J₀, d ∣ n} χ(n)‖ ≤ √r ln r`. -/
theorem char_sum_mult_le (hPV : PolyaVinogradov) (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d)
    (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) :
    ‖∑ n ∈ (intsIn closed α β).filter (fun n => (d : ℤ) ∣ n), χ (n : ZMod r)‖ ≤
      sqrt r * log r := by
  sorry

/-- `χ(n) ≠ 0` forces `n` to be coprime to every prime of `r`. -/
theorem copA_of_char_ne_zero (r : ℕ) (χ : DirichletCharacter ℂ r) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ r) (n : ℤ) (h : χ (n : ZMod r) ≠ 0) : CopA R n := by
  sorry

/-! ### Assembly helpers -/

/-- `ln ln z > 1` for `z ≥ 16` (as `ln 16 > e`). -/
theorem loglog_gt_one (z : ℝ) (hz : 16 ≤ z) : 1 < log (log z) := by
  sorry

theorem one_le_two_mul_of_loglog (z : ℝ) (hz : 16 ≤ z) (ℓ₀ : ℕ) (hℓ : 8 * log (log z) ≤ ℓ₀) :
    1 ≤ 2 * ℓ₀ := by
  have := loglog_gt_one z hz
  have h : (1 : ℝ) ≤ ℓ₀ := by linarith
  have : 1 ≤ ℓ₀ := by exact_mod_cast h
  omega

/-- Split the primes of `m` into `P` (`≤ z`) and `Q` (`> z`). -/
theorem split_primes (m : ℕ) (z : ℝ) : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, (p : ℝ) ≤ z) ∧ (∀ q ∈ Q, z < q) ∧ P ∪ Q = m.primeFactors ∧ Disjoint P Q ∧
    (Q.card : ℝ) ≤ omega m := by
  classical
  refine ⟨m.primeFactors.filter (fun p => (p : ℝ) ≤ z),
    m.primeFactors.filter (fun p => ¬ (p : ℝ) ≤ z),
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1,
    fun p hp => (Finset.mem_filter.1 hp).2, fun p hp => not_le.1 (Finset.mem_filter.1 hp).2,
    Finset.filter_union_filter_not_eq _ _, Finset.disjoint_filter_filter_not _ _ _, ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

theorem sqP_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < sqP s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

/-- The truncation error: `∑_{s ⊆ A, #s = k} #{n ∈ J₀ : e_s ∣ n} ≤ len · T_A + z^k`. -/
theorem sieve_err_le (closed : Bool) (α β : ℝ) (h : α ≤ β) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z) (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (k : ℕ) :
    ∑ s ∈ A.powersetCard k,
        (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
      (β - α) * ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s + z ^ k := by
  classical
  have hsub : A.powersetCard k ⊆ A.powerset.filter (fun s => k ≤ s.card) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs.1, hs.2.ge⟩
  have hsub' : A.powersetCard k ⊆ A.powerset.filter (fun s => s.card ≤ k) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs.1, hs.2.le⟩
  have hprime : ∀ s ∈ A.powersetCard k, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    hA p ((Finset.mem_powersetCard.1 hs).1 hp)
  have hL : 0 ≤ β - α := sub_nonneg.2 h
  calc ∑ s ∈ A.powersetCard k,
        (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
      ≤ ∑ s ∈ A.powersetCard k, ((β - α) * (1 / sqP s) + 1) := by
        apply Finset.sum_le_sum
        intro s hs
        have := card_mult closed α β (sqP s) (sqP_pos s (hprime s hs)) h
        rw [abs_le] at this
        rw [mul_one_div]; linarith [this.2]
    _ = (β - α) * ∑ s ∈ A.powersetCard k, (1 : ℝ) / sqP s + (A.powersetCard k).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (β - α) * ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s + z ^ k := by
        gcongr ?_ + ?_
        · exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hL
        · exact (Nat.cast_le.2 (Finset.card_le_card hsub')).trans
            (card_small_subsets A hA z hz hAz k)

/-- Main term of (1): `|∑_{#s<k} (−1)^{#s} #{n ∈ J₀ : e_s ∣ n} − len ∑_{#s<k} (−1)^{#s}/e_s| ≤ z^k`. -/
theorem main_count_approx (closed : Bool) (α β : ℝ) (h : α ≤ β) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z) (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (k : ℕ) :
    |∑ s ∈ A.powerset.filter (fun s => s.card < k),
        (-1 : ℝ) ^ s.card * (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
      - (β - α) * ∑ s ∈ A.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card / sqP s| ≤
      z ^ k := by
  classical
  have hsub' : A.powerset.filter (fun s => s.card < k) ⊆ A.powerset.filter (fun s => s.card ≤ k) :=
    fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.le⟩
  have hprime : ∀ s ∈ A.powerset.filter (fun s => s.card < k), ∀ p ∈ s, p.Prime :=
    fun s hs p hp => hA p ((Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hp)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ s ∈ A.powerset.filter (fun s => s.card < k), (1 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
        have := card_mult closed α β (sqP s) (sqP_pos s (hprime s hs)) h
        rw [show (-1 : ℝ) ^ s.card *
              (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) -
              (β - α) * ((-1 : ℝ) ^ s.card / sqP s) = (-1 : ℝ) ^ s.card *
              ((((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) -
                (β - α) / sqP s) by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact this
    _ ≤ z ^ k := by
        rw [Finset.sum_const, nsmul_one]
        exact (Nat.cast_le.2 (Finset.card_le_card hsub')).trans (card_small_subsets A hA z hz hAz k)

/-- Completing the truncated Möbius sum: `|∑_{#s<k} (−1)^{#s}/e_s − ∏_A (1 − 1/p)| ≤ T_A`. -/
theorem trunc_euler (A : Finset ℕ) (k : ℕ) :
    |∑ s ∈ A.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card / sqP s -
        ∏ p ∈ A, (1 - (1 : ℝ) / p)| ≤
      ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s := by
  classical
  rw [euler_prod_eq, ← Finset.sum_filter_add_sum_filter_not A.powerset (fun s => s.card < k)]
  rw [sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr (by ext s; simp) fun s _ => ?_
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]

end Brun

open Brun

/-- **L3.3(1)** coprime count. -/
theorem lemma_3_3_1 (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (hα : 0 ≤ α) (hαβ : α ≤ β) :
    |(((intsIn closed α β).filter (fun n => Int.gcd n m' = 1)).card : ℝ) -
        (Nat.totient m' : ℝ) / m' * (β - α)| ≤
      (2 * omega m' / z + 2 * exp (-(ℓ₀ : ℝ))) * (β - α) + 2 * z ^ (2 * ℓ₀) + omega m' := by
  classical
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  have hk : 1 ≤ 2 * ℓ₀ := one_le_two_mul_of_loglog z hz ℓ₀ hℓ
  obtain ⟨P, Q, hPp, hPz, hQz, hPQ, hdisj, hQω⟩ := split_primes m' z
  have hfilt : (intsIn closed α β).filter (fun n => Int.gcd n m' = 1) =
      (intsIn closed α β).filter (CopA (P ∪ Q)) := by
    rw [hPQ]; exact Finset.filter_congr (fun n _ => gcd_eq_one_iff m' n)
  rw [hfilt]
  set N := intsIn closed α β with hN
  set T := ∑ s ∈ P.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s with hTdef
  have hT : T ≤ exp (-(ℓ₀ : ℝ)) := tail_exp P hPp z hz hPz ℓ₀ hℓ
  -- removal of the primes `> z`
  have h1 : |((N.filter (CopA (P ∪ Q))).card : ℝ) - (N.filter (CopA P)).card| ≤
      Q.card * ((β - α) / z + 1) := by
    have := removal (E := ℝ) N P Q (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.norm_eq_abs] at this
    exact this.trans (card_not_copA_le closed α β hαβ Q z hz0 hQz)
  -- truncated sieve
  have h2 : |((N.filter (CopA P)).card : ℝ) -
      ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀),
        (-1 : ℝ) ^ s.card * ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)| ≤
      (β - α) * T + z ^ (2 * ℓ₀) := by
    have := sieve_approx (E := ℝ) N P hPp _ hk (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.norm_eq_abs, smul_eq_mul] at this
    exact this.trans (sieve_err_le closed α β hαβ P hPp z hz1 hPz _)
  have h3 := main_count_approx closed α β hαβ P hPp z hz1 hPz (2 * ℓ₀)
  rw [← hN] at h3
  have h4 := trunc_euler P (2 * ℓ₀)
  rw [← hTdef] at h4
  have h5 := euler_prod_sub_le P Q hdisj z hz0 (fun p hp => (hPp p hp).one_lt.le) hQz
  rw [hPQ, ← totient_div_eq m' hm] at h5
  set S := ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀), (-1 : ℝ) ^ s.card / sqP s
  have h4' : |(β - α) * S - (β - α) * ∏ p ∈ P, (1 - (1 : ℝ) / p)| ≤ (β - α) * T := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left h4 hL
  have h5' : |(β - α) * ∏ p ∈ P, (1 - (1 : ℝ) / p) - (β - α) * ((Nat.totient m' : ℝ) / m')| ≤
      (β - α) * (Q.card / z) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left h5 hL
  have e1 : (β - α) * T ≤ (β - α) * exp (-(ℓ₀ : ℝ)) := mul_le_mul_of_nonneg_left hT hL
  have e2 : (Q.card : ℝ) * ((β - α) / z) ≤ (omega m') * ((β - α) / z) :=
    mul_le_mul_of_nonneg_right hQω (div_nonneg hL hz0.le)
  have e3 : (β - α) * ((Q.card : ℝ) / z) ≤ (β - α) * ((omega m' : ℝ) / z) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQω hz0.le) hL
  set M := ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀),
        (-1 : ℝ) ^ s.card * ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
  have e4 : (Q.card : ℝ) * ((β - α) / z + 1) ≤ (omega m') * ((β - α) / z) + omega m' := by
    rw [mul_add, mul_one]; linarith
  have e5 : (β - α) * ((omega m' : ℝ) / z) = (omega m') * ((β - α) / z) := by ring
  have e6 : (2 * omega m' / z + 2 * exp (-(ℓ₀ : ℝ))) * (β - α) =
      2 * ((omega m') * ((β - α) / z)) + 2 * ((β - α) * exp (-(ℓ₀ : ℝ))) := by ring
  have e7 : (Nat.totient m' : ℝ) / m' * (β - α) = (β - α) * ((Nat.totient m' : ℝ) / m') := by ring
  rw [e6, e7]
  rw [abs_le] at h1 h2 h3 h4' h5' ⊢
  constructor <;> linarith

/-- **L3.3(2)** character twist (uses Pólya–Vinogradov). -/
theorem lemma_3_3_2 (hPV : PolyaVinogradov) (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (hα : 0 ≤ α) (hαβ : α ≤ β)
    (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) (hrm : r ∣ m') :
    ‖∑ n ∈ (intsIn closed α β).filter (fun n => Int.gcd n m' = 1), χ (n : ZMod r)‖ ≤
      (omega m' / z + exp (-(ℓ₀ : ℝ))) * (β - α) + z ^ (2 * ℓ₀) * sqrt r * log r +
        z ^ (2 * ℓ₀) + omega m' := by
  classical
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  have hk : 1 ≤ 2 * ℓ₀ := one_le_two_mul_of_loglog z hz ℓ₀ hℓ
  obtain ⟨P, Q, hPp, hPz, hQz, hPQ, hdisj, hQω⟩ := split_primes m' z
  set P' := P.filter (fun p => ¬ p ∣ r) with hP'
  have hPp' : ∀ p ∈ P', p.Prime := fun p hp => hPp p (Finset.mem_filter.1 hp).1
  have hPz' : ∀ p ∈ P', (p : ℝ) ≤ z := fun p hp => hPz p (Finset.mem_filter.1 hp).1
  have hf : ∀ n : ℤ, ‖χ (n : ZMod r)‖ ≤ 1 := fun n => DirichletCharacter.norm_le_one χ _
  set N := intsIn closed α β with hN
  set f : ℤ → ℂ := fun n => χ (n : ZMod r) with hfdef
  -- drop the primes of `r` from the sieving set
  have hsum : ∑ n ∈ N.filter (fun n => Int.gcd n m' = 1), f n =
      ∑ n ∈ N.filter (CopA (P' ∪ Q)), f n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : f n = 0
    · simp [h0]
    have hR := copA_of_char_ne_zero r χ (P.filter (fun p => p ∣ r))
      (fun p hp => ⟨hPp p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩) n h0
    have : Int.gcd n m' = 1 ↔ CopA (P' ∪ Q) n := by
      rw [gcd_eq_one_iff, ← hPQ]
      constructor
      · intro h p hp
        exact h p (Finset.union_subset_union (Finset.filter_subset _ P) le_rfl hp)
      · intro h p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · by_cases hpr : p ∣ r
          · exact hR p (Finset.mem_filter.2 ⟨hp, hpr⟩)
          · exact h p (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hpr⟩))
        · exact h p (Finset.mem_union_right _ hp)
    simp only [this]
  rw [hsum]
  set T := ∑ s ∈ P'.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s with hTdef
  have hT : T ≤ exp (-(ℓ₀ : ℝ)) := tail_exp P' hPp' z hz hPz' ℓ₀ hℓ
  have h1 : ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n‖ ≤
      Q.card * ((β - α) / z + 1) :=
    (removal N P' Q f hf).trans (card_not_copA_le closed α β hαβ Q z hz0 hQz)
  set M := ∑ s ∈ P'.powerset.filter (fun s => s.card < 2 * ℓ₀),
    ((-1 : ℝ) ^ s.card) • ∑ n ∈ N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n), f n with hM
  have h2 : ‖∑ n ∈ N.filter (CopA P'), f n - M‖ ≤ (β - α) * T + z ^ (2 * ℓ₀) :=
    (sieve_approx N P' hPp' _ hk f hf).trans (sieve_err_le closed α β hαβ P' hPp' z hz1 hPz' _)
  have h3 : ‖M‖ ≤ z ^ (2 * ℓ₀) * (sqrt r * log r) := by
    have hsub' : P'.powerset.filter (fun s => s.card < 2 * ℓ₀) ⊆
        P'.powerset.filter (fun s => s.card ≤ 2 * ℓ₀) :=
      fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.le⟩
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ s ∈ P'.powerset.filter (fun s => s.card < 2 * ℓ₀), sqrt r * log r := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact char_sum_mult_le hPV closed α β (sqP s) (sqP_pos s fun p hp =>
            hPp' p ((Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hp)) r χ hr hχ
      _ ≤ z ^ (2 * ℓ₀) * (sqrt r * log r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : 0 ≤ sqrt r * log r :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hr.le))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_le_card hsub')).trans
            (card_small_subsets P' hPp' z hz1 hPz' _)) hpos
  have e1 : (β - α) * T ≤ (β - α) * exp (-(ℓ₀ : ℝ)) := mul_le_mul_of_nonneg_left hT hL
  have e4 : (Q.card : ℝ) * ((β - α) / z + 1) ≤ (omega m') * ((β - α) / z) + omega m' := by
    have : (Q.card : ℝ) * ((β - α) / z) ≤ (omega m') * ((β - α) / z) :=
      mul_le_mul_of_nonneg_right hQω (div_nonneg hL hz0.le)
    rw [mul_add, mul_one]; linarith
  have htri : ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n‖ ≤
      ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n‖ +
        ‖∑ n ∈ N.filter (CopA P'), f n - M‖ + ‖M‖ := by
    have := norm_add₃_le (a := ∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n)
      (b := ∑ n ∈ N.filter (CopA P'), f n - M) (c := M)
    simpa using this
  have e6 : (omega m' / z + exp (-(ℓ₀ : ℝ))) * (β - α) =
      (omega m') * ((β - α) / z) + (β - α) * exp (-(ℓ₀ : ℝ)) := by ring
  rw [e6]
  nlinarith [htri, h1, h2, h3, e1, e4]

end IntegerFactorization
