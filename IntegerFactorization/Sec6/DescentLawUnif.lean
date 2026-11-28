import IntegerFactorization.Sec6.DescentLawFor

/-!
# The law of the sampler `unif` (program-semantics work, Sec. 6)

`FP.unifS` from the frame `⟨[K, cap], []⟩` (`1 ≤ K`) realizes the capped uniform draw: the
output array is `[x]` with `x` uniform on `[0, K)` after at most `cap` attempts of
`nb = size (K - 1)` coins each, `[]` otherwise (`unifOut`). The proof: the loop computing `nb`
is deterministic (`lawEx_nbLoop`); the attempt loop is `lawEx_while_fin` on the finite state
space `US`, whose bounded iterate is computed against `unifGo` (`iter_us`).
-/

namespace IntegerFactorization.Model

open scoped ENNReal
open IntegerFactorization

theorem size_div_two (t : ℕ) : Nat.size (t / 2) = Nat.size t - 1 := by
  have key : ∀ n, Nat.size (t / 2) ≤ n ↔ Nat.size t ≤ n + 1 := fun n => by
    rw [Nat.size_le, Nat.size_le, Nat.div_lt_iff_lt_mul (by norm_num), pow_succ]
  apply le_antisymm
  · have := (key (Nat.size t - 1)).2
    by_cases h : Nat.size t = 0
    · simp [h]
    · exact this (by omega)
  · have := (key (Nat.size (t / 2))).1 le_rfl
    omega

/-! ### The loop computing `nb = size (K - 1)` -/

def nbRepr (K cap : ℤ) (a : ℕ × ℕ) : Frame := ⟨[K, cap, (a.2 : ℤ), (a.1 : ℤ)], []⟩

noncomputable def nbStep (a : ℕ × ℕ) : Dist (ℕ × ℕ) := Dist.pure (a.1 / 2, a.2 + 1)

theorem nbGuard_ne (K cap : ℤ) (a : ℕ × ℕ) :
    evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0 ↔ 0 < a.1 := by
  simp [evalE, nbRepr, Frame.getSc]

theorem iter_nbStep (K cap : ℤ) : ∀ (k : ℕ) (a : ℕ × ℕ), Nat.size a.1 ≤ k →
    Dist.iter nbStep (fun a => evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0) k a =
      Dist.pure (0, a.2 + Nat.size a.1) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨t, n⟩ h
    have : t = 0 := Nat.size_eq_zero.1 (by simpa using h)
    subst this
    simp [Dist.iter]
  | succ k ih =>
    rintro ⟨t, n⟩ h
    by_cases ht : 0 < t
    · have hc := (nbGuard_ne K cap (t, n)).2 ht
      rw [Dist.iter_succ_of_cont hc, nbStep, Dist.pure_bind_eq]
      have h2 : Nat.size (t / 2) = Nat.size t - 1 := size_div_two t
      have h3 : 0 < Nat.size t := Nat.size_pos.2 ht
      rw [ih (t / 2, n + 1) (by simp only at h ⊢; omega)]
      have : n + 1 + (Nat.size t - 1) = n + Nat.size t := by omega
      simp only [h2, this]
    · have ht0 : t = 0 := by omega
      subst ht0
      have hc : ¬ evalE (nbRepr K cap (0, n)) (.lt (.const 0) (.var 3)) ≠ 0 :=
        fun h' => by simpa using (nbGuard_ne K cap (0, n)).1 h'
      rw [Dist.iter_of_not_cont hc]
      simp

end IntegerFactorization.Model
