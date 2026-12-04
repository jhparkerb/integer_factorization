module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Proposition 2.2(1): the mod-`N` polynomial lattice and its dual

`Λₙ = {h ∈ ℤⁿ : ∑ hₛ m^s ≡ 0 (mod N)}` where `g₁ m ≡ g₀ (mod N)`.

* `polyForm_surjective`: the defining map `ℤⁿ → ℤ/Nℤ` is surjective (its kernel is `Λₙ`,
  `InLambda`), so `ℤⁿ/Λₙ ≅ ℤ/Nℤ`.
* `dual_char`: every `y ∈ Λₙ*` is `z + (u/N)(1, m, …, m^{n-1})` with `z ∈ ℤⁿ`, `u ∈ ℤ`.
* `dual_core`: the integer heart of the dual bound — if `tₛ ≡ u m^s (mod N)` and
  `4G|tₛ| < N` for all `s < n`, with `g₁^{n-1} > N/2`, then all `tₛ = 0`.
* `dual_sup_norm_ge`: every nonzero `y ∈ Λₙ*` has `‖y‖_∞ ≥ 1/(4G)`.
-/

namespace IntegerFactorization

open Finset

variable {n : ℕ}

/-- The defining linear form `h ↦ ∑ hₛ m^s mod N`. -/
def polyForm (N m : ℤ) (h : Fin n → ℤ) : ZMod N.toNat :=
  ∑ s : Fin n, ((h s * m ^ (s : ℕ) : ℤ) : ZMod N.toNat)

/-- `Λₙ` as a predicate. -/
def InLambda (N m : ℤ) (h : Fin n → ℤ) : Prop := (N : ℤ) ∣ ∑ s : Fin n, h s * m ^ (s : ℕ)

/-- The form is surjective (so `[ℤⁿ : Λₙ] = N`): `(a, 0, …, 0) ↦ a`. -/
theorem polyForm_surjective (N m : ℤ) (hn : 0 < n) :
    Function.Surjective (polyForm (n := n) N m) := by
  intro x
  refine ⟨fun s => if (s : ℕ) = 0 then (ZMod.cast x : ℤ) else 0, ?_⟩
  simp only [polyForm]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-! ### The dual lattice -/

/-- `y ∈ Λₙ*`: `⟨y, h⟩ ∈ ℤ` for all `h ∈ Λₙ`. -/
def InDual (N m : ℤ) (y : Fin n → ℝ) : Prop :=
  ∀ h : Fin n → ℤ, InLambda N m h → ∃ k : ℤ, ∑ s, y s * h s = k

theorem dual_char (N m : ℤ) (hN : 0 < N) (hn : 0 < n) (y : Fin n → ℝ) (hy : InDual N m y) :
    ∃ u : ℤ, ∀ s : Fin n, ∃ z : ℤ, y s = z + (u : ℝ) / N * (m : ℝ) ^ (s : ℕ) := by
  let s0 : Fin n := ⟨0, hn⟩
  -- `N y₀ ∈ ℤ`
  obtain ⟨u, hu⟩ := hy (fun s => if s = s0 then N else 0) (by
    simp only [InLambda]
    rw [Finset.sum_eq_single s0 (by intro b _ hb; simp [hb]) (by simp)]
    simp [s0])
  have hu' : y s0 * N = u := by
    rw [Finset.sum_eq_single s0 (by intro b _ hb; simp [hb]) (by simp)] at hu
    simpa using hu
  refine ⟨u, fun s => ?_⟩
  by_cases hs : s = s0
  · subst hs
    refine ⟨0, ?_⟩
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [s0, pow_zero, mul_one, Int.cast_zero, zero_add]
    rw [← hu']; field_simp; rfl
  · -- `eₛ - m^s e₀ ∈ Λₙ`
    have key : ∀ (f : Fin n → ℤ) (c : Fin n → ℝ),
        ∑ t, c t * ((((if t = s then 1 else 0) - (if t = s0 then m ^ (s : ℕ) else 0) : ℤ)) : ℝ)
          = c s - c s0 * m ^ (s : ℕ) := by
      intro _ c
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨z, hz⟩ := hy (fun t => (if t = s then 1 else 0) - (if t = s0 then m ^ (s : ℕ) else 0))
      (by
        simp only [InLambda, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp [s0])
    refine ⟨z, ?_⟩
    rw [key (fun _ => 0) y] at hz
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hy0 : y s0 = u / N := by rw [← hu']; field_simp
    rw [hy0] at hz
    linarith

/-- The integer core of the dual bound in Prop. 2.2(1). -/
theorem dual_core (N G g₀ g₁ m u : ℤ) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1))
    (t : ℕ → ℤ) (ht : ∀ s < n, N ∣ t s - u * m ^ s) (hsmall : ∀ s < n, 4 * G * |t s| < N) :
    ∀ s < n, t s = 0 := by
  have hN : 0 < N := by
    have := hsmall 0 (by omega); have := abs_nonneg (t 0); nlinarith
  -- Step 1: `g₁ t_{s+1} = g₀ t_s`.
  have hrec : ∀ s, s + 1 < n → g₁ * t (s + 1) = g₀ * t s := by
    intro s hs
    have hd : N ∣ g₁ * t (s + 1) - g₀ * t s := by
      have e : g₁ * t (s + 1) - g₀ * t s =
          g₁ * (t (s + 1) - u * m ^ (s + 1)) - g₀ * (t s - u * m ^ s) +
            u * m ^ s * (g₁ * m - g₀) := by ring
      rw [e]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (ht _ hs) _)
        (dvd_mul_of_dvd_right (ht _ (by omega)) _)) (dvd_mul_of_dvd_right hm _)
    have hb : |g₁ * t (s + 1) - g₀ * t s| < N := by
      have h1 := hsmall (s + 1) hs
      have h2 := hsmall s (by omega)
      calc |g₁ * t (s + 1) - g₀ * t s| ≤ |g₁ * t (s + 1)| + |g₀ * t s| := abs_sub _ _
        _ = g₁ * |t (s + 1)| + g₀ * |t s| := by
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < g₁ by linarith),
            abs_of_pos (show 0 < g₀ by linarith)]
        _ ≤ 2 * G * |t (s + 1)| + 2 * G * |t s| := by
          gcongr <;> [exact hg₁.2; exact hg₀.2]
        _ < N := by linarith
    obtain ⟨k, hk⟩ := hd
    have : k = 0 := by
      rw [hk, abs_mul, abs_of_pos hN] at hb
      have : |k| < 1 := by
        by_contra h; push Not at h; nlinarith
      exact Int.abs_lt_one_iff.1 this
    rw [this, mul_zero] at hk; linarith
  -- Step 2: `g₁^s t_s = g₀^s t_0`.
  have hpow : ∀ s < n, g₁ ^ s * t s = g₀ ^ s * t 0 := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have := ih (by omega)
      calc g₁ ^ (s + 1) * t (s + 1) = g₁ ^ s * (g₁ * t (s + 1)) := by ring
        _ = g₁ ^ s * (g₀ * t s) := by rw [hrec s hs]
        _ = g₀ * (g₁ ^ s * t s) := by ring
        _ = g₀ ^ (s + 1) * t 0 := by rw [this]; ring
  -- Step 3: `g₁^{n-1} ∣ t₀` and `|t₀| < N/2 < g₁^{n-1}`, so `t₀ = 0`.
  have hdvd : g₁ ^ (n - 1) ∣ t 0 := by
    have h := hpow (n - 1) (by omega)
    have : g₁ ^ (n - 1) ∣ g₀ ^ (n - 1) * t 0 := ⟨t (n - 1), by rw [← h]⟩
    exact (hcop.symm.pow).dvd_of_dvd_mul_left this
  have ht0 : t 0 = 0 := by
    have h0 := hsmall 0 (by omega)
    have hlt : |t 0| < g₁ ^ (n - 1) := by
      have : 4 * |t 0| ≤ 4 * G * |t 0| := by nlinarith [abs_nonneg (t 0)]
      linarith
    exact Int.eq_zero_of_abs_lt_dvd hdvd hlt
  intro s hs
  have h := hpow s hs
  rw [ht0, mul_zero] at h
  have : g₁ ^ s ≠ 0 := pow_ne_zero _ (by linarith)
  exact (mul_eq_zero.1 h).resolve_left this

/-- **Prop. 2.2(1), dual bound.** Every nonzero `y ∈ Λₙ*` has `‖y‖_∞ ≥ 1/(4G)`. -/
theorem dual_sup_norm_ge (N G g₀ g₁ m : ℤ) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (y : Fin n → ℝ) (hy : InDual N m y) (hy0 : y ≠ 0) :
    ∃ s, 1 / (4 * (G : ℝ)) ≤ |y s| := by
  by_contra hcon
  push Not at hcon
  have hGr : (0 : ℝ) < G := by exact_mod_cast (by linarith : (0 : ℤ) < G)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨u, hu⟩ := dual_char N m hN (by omega) y hy
  -- `tₛ := N yₛ ∈ ℤ`, `tₛ ≡ u m^s`.
  choose z hz using hu
  let t : ℕ → ℤ := fun s => if h : s < n then N * z ⟨s, h⟩ + u * m ^ s else 0
  have ht_eq : ∀ s (h : s < n), (t s : ℝ) = N * y ⟨s, h⟩ := by
    intro s h
    simp only [t, h, dite_true]
    rw [hz ⟨s, h⟩]; push_cast; field_simp
  have hcong : ∀ s < n, N ∣ t s - u * m ^ s := by
    intro s h; simp only [t, h, dite_true]; exact ⟨z ⟨s, h⟩, by ring⟩
  have hsm : ∀ s < n, 4 * G * |t s| < N := by
    intro s h
    have h1 := hcon ⟨s, h⟩
    have : ((4 * G * |t s| : ℤ) : ℝ) < N := by
      push_cast
      rw [ht_eq s h, abs_mul, abs_of_pos hNr]
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith
    exact_mod_cast this
  have hzero := dual_core N G g₀ g₁ m u hn hG hg₀ hg₁ hcop hm hbig t hcong hsm
  apply hy0
  funext s
  have := ht_eq s s.2
  rw [hzero s s.2] at this
  simp only [Int.cast_zero, Pi.zero_apply] at this ⊢
  have := this.symm
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hNr.ne'
  · simpa using h

end IntegerFactorization
