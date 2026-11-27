import Mathlib.Data.Nat.Factors
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The zero-error `Factor` driver (Definition 6.1, `Factor(N)`; §6 Step 1)

`Factor` uses an arbitrary (untrusted) splitting routine `split` — in the paper this is
`SingleSplit`, i.e. the whole number-field-sieve machinery. Every proposed divisor is verified
(`1 < d < n`, `d ∣ n`) before use, and a deterministic fallback (smallest prime factor) is used
otherwise. We prove that, **whatever `split` does**, the output is exactly the prime
factorization: this is the "zero-error" half of Theorem 1.1(1).
-/

namespace IntegerFactorization

/-- `Factor` with an untrusted splitting oracle. -/
def factorWith (split : ℕ → ℕ) (n : ℕ) : List ℕ :=
  if _h2 : n < 2 then []
  else if n.Prime then [n]
  else
    if h : 1 < split n ∧ split n < n ∧ split n ∣ n then
      factorWith split (split n) ++ factorWith split (n / split n)
    else
      n.minFac :: factorWith split (n / n.minFac)
termination_by n
decreasing_by
  · exact h.2.1
  · exact Nat.div_lt_self (by omega) h.1
  · exact Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))

theorem factorWith_spec (split : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (factorWith split n).prod = n ∧ ∀ p ∈ factorWith split n, p.Prime := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [factorWith]
  by_cases h2 : n < 2
  · simp only [h2, dite_true, List.prod_nil, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    omega
  simp only [h2, dite_false]
  by_cases hp : n.Prime
  · simp [hp]
  simp only [hp, ite_false]
  split_ifs with h
  · obtain ⟨h1, hlt, hd⟩ := h
    have hq : 0 < n / split n := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
    obtain ⟨ih1, ih1'⟩ := ih (split n) hlt (by omega)
    obtain ⟨ih2, ih2'⟩ := ih (n / split n) (Nat.div_lt_self hn h1) hq
    refine ⟨by rw [List.prod_append, ih1, ih2, Nat.mul_div_cancel' hd], ?_⟩
    intro p hp'
    rcases List.mem_append.1 hp' with h | h
    · exact ih1' p h
    · exact ih2' p h
  · have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨ih1, ih1'⟩ := ih (n / n.minFac) (Nat.div_lt_self hn hmp.one_lt)
      (Nat.div_pos (Nat.minFac_le hn) hmp.pos)
    refine ⟨by rw [List.prod_cons, ih1, Nat.mul_div_cancel' (Nat.minFac_dvd n)], ?_⟩
    intro p hp'
    rcases List.mem_cons.1 hp' with rfl | h
    · exact hmp
    · exact ih1' p h

/-- Zero error: for *any* splitting routine, sorting the output of `factorWith` gives exactly
the prime factorization of `n` (with multiplicity). -/
theorem factorWith_correct (split : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (factorWith split n).mergeSort (· ≤ ·) = n.primeFactorsList := by
  obtain ⟨hprod, hprime⟩ := factorWith_spec split n hn
  have hperm : (factorWith split n).Perm n.primeFactorsList := by
    have := Nat.primeFactorsList_unique hprod hprime
    exact this
  exact ((List.mergeSort_perm _ _).trans hperm).eq_of_sortedLE List.sortedLE_mergeSort
    (Nat.primeFactorsList_sorted n)

end IntegerFactorization
