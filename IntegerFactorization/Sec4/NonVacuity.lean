import IntegerFactorization.Sec4.Level0
import IntegerFactorization.IrredCount
import IntegerFactorization.Params

/-!
# Non-vacuity of the §4 standing hypotheses

`PolyCtx.Hyp` together with `(g₀, g₁) ∈ G_box` is the standing hypothesis of Lemmas 4.2–4.6.
Here we show it is satisfiable for every large `N` without prime factors `≤ B`, so these lemmas
are not vacuous. The witness uses only small primes, so coprimality to `N` is automatic:
`g₀ = 2^a`, `g₁ = 5^b t` (`t ≤ 28` coprime to `6`), and `h₀` any monic irreducible of degree `d`
over `𝔽₃`.
-/

namespace IntegerFactorization

open Real Polynomial

/-- A power of two in `[G, 2G]`. -/
theorem exists_two_pow_mem {G : ℕ} (hG : 2 ≤ G) : ∃ a : ℕ, G ≤ 2 ^ a ∧ 2 ^ a ≤ 2 * G := by
  refine ⟨Nat.clog 2 G, Nat.le_pow_clog (by norm_num) G, ?_⟩
  have h1 : 2 ^ (Nat.clog 2 G).pred < G := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2 : 0 < Nat.clog 2 G := Nat.clog_pos (by norm_num) (by omega)
  calc 2 ^ Nat.clog 2 G = 2 * 2 ^ (Nat.clog 2 G).pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    _ ≤ 2 * G := by omega

theorem coprime_six_iff (n : ℕ) : Nat.Coprime n 6 ↔ Nat.Coprime (n % 6) 6 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm n 6, Nat.gcd_rec 6 n, Nat.gcd_comm]

/-- One of four consecutive integers is coprime to `6`. -/
theorem exists_coprime_six (s : ℕ) : ∃ k ≤ 3, Nat.Coprime (s + k) 6 := by
  have h := Nat.mod_lt s (by norm_num : 0 < 6)
  have key : ∀ k, Nat.Coprime (s + k) 6 ↔ Nat.Coprime ((s % 6 + k) % 6) 6 := by
    intro k; rw [coprime_six_iff, Nat.add_mod]
    conv_rhs => rw [Nat.add_mod]
    simp
  interval_cases hs : s % 6
  · exact ⟨1, by norm_num, (key 1).2 (by decide)⟩
  · exact ⟨0, by norm_num, (key 0).2 (by decide)⟩
  · exact ⟨3, by norm_num, (key 3).2 (by decide)⟩
  · exact ⟨2, by norm_num, (key 2).2 (by decide)⟩
  · exact ⟨1, by norm_num, (key 1).2 (by decide)⟩
  · exact ⟨0, by norm_num, (key 0).2 (by decide)⟩

/-- An integer in `[G, 2G]`, coprime to `6`, all of whose prime factors are `≤ 28`. -/
theorem exists_smooth_coprime_six {G : ℕ} (hG : 25 ≤ G) :
    ∃ g : ℕ, G ≤ g ∧ g ≤ 2 * G ∧ Nat.Coprime g 6 ∧ ∀ p, p.Prime → p ∣ g → p ≤ 28 := by
  set L := Nat.log 5 G
  have hL1 : 2 ≤ L := by
    have : 5 ^ 2 ≤ G := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  set m := 5 ^ (L - 1)
  have hm0 : 0 < m := by positivity
  have hlo : 5 * m ≤ G := by
    have := Nat.pow_log_le_self 5 (by omega : G ≠ 0)
    calc 5 * m = 5 ^ L := by rw [← pow_succ']; congr 1; omega
      _ ≤ G := this
  have hhi : G < 25 * m := by
    have := Nat.lt_pow_succ_log_self (b := 5) (by norm_num) G
    calc G < 5 ^ (L + 1) := this
      _ = 25 * m := by
        rw [show L + 1 = (L - 1) + 2 by omega, pow_add]; ring
  set s := (G + m - 1) / m
  have hs1 : G ≤ m * s := by
    have := Nat.div_add_mod (G + m - 1) m
    have := Nat.mod_lt (G + m - 1) hm0
    have : m * s + (G + m - 1) % m = G + m - 1 := by simpa [s] using Nat.div_add_mod (G + m - 1) m
    omega
  have hs2 : m * s ≤ G + m := by
    have : m * s ≤ G + m - 1 := by
      have := Nat.div_mul_le_self (G + m - 1) m
      simpa [s, mul_comm] using this
    omega
  have hs3 : s ≤ 25 := by
    by_contra h; push Not at h
    have : m * 26 ≤ m * s := Nat.mul_le_mul_left m h
    omega
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, mul_zero] at hs1; omega
    · exact h
  obtain ⟨k, hk, hcop⟩ := exists_coprime_six s
  refine ⟨m * (s + k), ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · apply Nat.Coprime.mul_left _ hcop
    exact Nat.Coprime.pow_left _ (by norm_num)
  · intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1
        (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega

/-- Both entries of the witness base pair are coprime to `N` once all small primes are below
`B` and `N` has no prime factor `≤ B`. -/
theorem coprime_of_smooth {g N B : ℕ} (hg : ∀ p, p.Prime → p ∣ g → p ≤ 28) (hB : 28 < B)
    (hN : ∀ p, p.Prime → p ∣ N → B < p) : Nat.Coprime g N :=
  Nat.coprime_of_dvd fun p hp h1 h2 => by have := hg p hp h1; have := hN p hp h2; omega

theorem coprime_two_pow_of_smooth {a N B : ℕ} (hB : 28 < B)
    (hN : ∀ p, p.Prime → p ∣ N → B < p) : Nat.Coprime (2 ^ a) N :=
  coprime_of_smooth (fun p hp h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h); omega) hB hN

end IntegerFactorization
