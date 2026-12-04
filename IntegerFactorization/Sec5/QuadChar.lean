module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Adleman's quadratic character at a degree-one prime (L5.1(3), PDF p. 42)

For a prime `𝔏` of `𝓞_K` with residue field `𝔽_ℓ` in which `ℓ` is a uniformizer, the character
`χ̄_𝔏(x) = ((x ℓ^{−ord_𝔏 x} mod 𝔏)/ℓ)`. We define it (`qchar`) by the paper's recipe
`x ℓ^{−k} = a/b`, `a, b ∉ 𝔏`, value `1` iff `ab` is a square mod `𝔏`, and prove from the data of
`QuadData` that it is well defined, `±1`-valued, multiplicative on `K^×`, and trivial on squares.
-/

namespace IntegerFactorization

open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- `χ̄_𝔏(x)`: writing `x ℓ^{−k} = a/b` with `a, b ∉ 𝔏`, the value is `1` if `ab` is a square mod
`𝔏` and `−1` otherwise (`0` if there is no such representation, e.g. `x = 0`). -/
noncomputable def qchar (ℓ : ℕ) (𝔏 : Ideal (𝓞 K)) (x : K) : ℤ :=
  if h : ∃ k : ℤ, ∃ a b : 𝓞 K, a ∉ 𝔏 ∧ b ∉ 𝔏 ∧ x * (ℓ : K) ^ (-k) = (a : K) / (b : K) then
    if ∃ z : 𝓞 K, z ^ 2 - h.choose_spec.choose * h.choose_spec.choose_spec.choose ∈ 𝔏 then 1
    else -1
  else 0

/-- Dedekind–Kummer data at a degree-one prime `𝔏 ∋ ℓ`: the residue map `π : 𝓞_K → 𝔽_ℓ` with
kernel `𝔏`, and `ℓ` a uniformizer at `𝔏` (every `x ∈ K^×` is `ℓ^k a/b` with `a, b ∉ 𝔏`). -/
structure QuadData (K : Type) [Field K] [NumberField K] (ℓ : ℕ) where
  𝔏 : Ideal (𝓞 K)
  π : 𝓞 K →+* ZMod ℓ
  surj : Function.Surjective π
  ker : RingHom.ker π = 𝔏
  rep : ∀ x : K, x ≠ 0 → ∃ k : ℤ, ∃ a b : 𝓞 K, a ∉ 𝔏 ∧ b ∉ 𝔏 ∧
    x * (ℓ : K) ^ (-k) = (a : K) / (b : K)

namespace QuadData

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (Q : QuadData K ℓ)

theorem mem_iff (a : 𝓞 K) : a ∈ Q.𝔏 ↔ Q.π a = 0 := by
  rw [← Q.ker]; exact RingHom.mem_ker

theorem π_ne {a : 𝓞 K} (h : a ∉ Q.𝔏) : Q.π a ≠ 0 := fun h0 => h ((Q.mem_iff a).2 h0)

theorem ne_zero_of_not_mem {a : 𝓞 K} (h : a ∉ Q.𝔏) : a ≠ 0 := by
  rintro rfl; exact h (Q.𝔏.zero_mem)

theorem ℓ_mem : (ℓ : 𝓞 K) ∈ Q.𝔏 := by
  rw [Q.mem_iff]; simp

/-- A representation `x ℓ^{−k} = a/b`, `a, b ∉ 𝔏`. -/
def Rep (x : K) (k : ℤ) (a b : 𝓞 K) : Prop :=
  a ∉ Q.𝔏 ∧ b ∉ Q.𝔏 ∧ x * (ℓ : K) ^ (-k) = (a : K) / (b : K)

theorem Rep.exp_le {Q : QuadData K ℓ} {x : K} {k k' : ℤ} {a b a' b' : 𝓞 K} (h : Q.Rep x k a b)
    (h' : Q.Rep x k' a' b') : k ≤ k' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ha, hb, hx⟩ := h
  obtain ⟨ha', hb', hx'⟩ := h'
  have hb0 : (b : K) ≠ 0 := by exact_mod_cast Q.ne_zero_of_not_mem hb
  have hb0' : (b' : K) ≠ 0 := by exact_mod_cast Q.ne_zero_of_not_mem hb'
  have hl : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  have e1 : (a' : K) / b' = (a / b) * (ℓ : K) ^ (k - k') := by
    rw [← hx', ← hx, mul_assoc, ← zpow_add₀ hl]
    congr 2; ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - k' = (m : ℤ) := ⟨(k - k').toNat, by omega⟩
  have hm0 : m ≠ 0 := by omega
  rw [hm, zpow_natCast] at e1
  have e2 : (a' : K) * b = a * b' * (ℓ : K) ^ m := by
    field_simp at e1; linear_combination e1
  have e3 : a' * b = a * b' * (ℓ : 𝓞 K) ^ m := by exact_mod_cast e2
  have e4 : Q.π a' * Q.π b = 0 := by
    have := congrArg Q.π e3
    simp only [map_mul, map_pow, map_natCast, ZMod.natCast_self] at this
    rw [this, zero_pow hm0, mul_zero]
  rcases mul_eq_zero.1 e4 with h1 | h1
  · exact Q.π_ne ha' h1
  · exact Q.π_ne hb h1

theorem Rep.exp_eq {Q : QuadData K ℓ} {x : K} {k k' : ℤ} {a b a' b' : 𝓞 K} (h : Q.Rep x k a b)
    (h' : Q.Rep x k' a' b') : k = k' := le_antisymm (h.exp_le h') (h'.exp_le h)

open Classical in
theorem qc_cond {x : K} {k : ℤ} {a b : 𝓞 K} (h : Q.Rep x k a b) :
    (if ∃ z : 𝓞 K, z ^ 2 - a * b ∈ Q.𝔏 then (1 : ℤ) else -1) =
      quadraticChar (ZMod ℓ) (Q.π a * Q.π b) := by
  have hne : Q.π a * Q.π b ≠ 0 := mul_ne_zero (Q.π_ne h.1) (Q.π_ne h.2.1)
  have hiff : (∃ z : 𝓞 K, z ^ 2 - a * b ∈ Q.𝔏) ↔ IsSquare (Q.π a * Q.π b) := by
    constructor
    · rintro ⟨z, hz⟩
      rw [Q.mem_iff] at hz
      simp only [map_sub, map_pow, map_mul] at hz
      exact ⟨Q.π z, by linear_combination (-1 : ZMod ℓ) * hz⟩
    · rintro ⟨s, hs⟩
      obtain ⟨z, rfl⟩ := Q.surj s
      refine ⟨z, ?_⟩
      rw [Q.mem_iff]
      simp only [map_sub, map_pow, map_mul]
      linear_combination (-1 : ZMod ℓ) * hs
  by_cases hsq : IsSquare (Q.π a * Q.π b)
  · rw [ite_eq_left (hiff.2 hsq)]; exact ((quadraticChar_one_iff_isSquare hne).2 hsq).symm
  · rw [ite_eq_right (fun h' => hsq (hiff.1 h'))]
    exact (quadraticChar_neg_one_iff_not_isSquare.2 hsq).symm

theorem qc_inv {x : K} {k k₀ : ℤ} {a b a₀ b₀ : 𝓞 K} (h : Q.Rep x k a b) (h₀ : Q.Rep x k₀ a₀ b₀) :
    quadraticChar (ZMod ℓ) (Q.π a * Q.π b) = quadraticChar (ZMod ℓ) (Q.π a₀ * Q.π b₀) := by
  obtain rfl : k = k₀ := Rep.exp_eq h h₀
  obtain ⟨ha, hb, hx⟩ := h
  obtain ⟨ha₀, hb₀, hx₀⟩ := h₀
  have hb0 : (b : K) ≠ 0 := by exact_mod_cast Q.ne_zero_of_not_mem hb
  have hb0' : (b₀ : K) ≠ 0 := by exact_mod_cast Q.ne_zero_of_not_mem hb₀
  have e1 : (a : K) / b = a₀ / b₀ := hx.symm.trans hx₀
  have e2 : (a : K) * b₀ = a₀ * b := by field_simp at e1; linear_combination e1
  have e3 : a * b₀ = a₀ * b := by exact_mod_cast e2
  have e4 : Q.π a * Q.π b₀ = Q.π a₀ * Q.π b := by
    have := congrArg Q.π e3; simpa only [map_mul] using this
  have hu : Q.π a * Q.π b ≠ 0 := mul_ne_zero (Q.π_ne ha) (Q.π_ne hb)
  have hv : Q.π a₀ * Q.π b₀ ≠ 0 := mul_ne_zero (Q.π_ne ha₀) (Q.π_ne hb₀)
  have hw : Q.π a * Q.π b₀ ≠ 0 := mul_ne_zero (Q.π_ne ha) (Q.π_ne hb₀)
  have key : (Q.π a * Q.π b) * (Q.π a₀ * Q.π b₀) = (Q.π a * Q.π b₀) ^ 2 := by
    linear_combination (-(Q.π a * Q.π b₀)) * e4
  have h1 : quadraticChar (ZMod ℓ) (Q.π a * Q.π b) * quadraticChar (ZMod ℓ) (Q.π a₀ * Q.π b₀)
      = 1 := by
    rw [← map_mul, key]; exact quadraticChar_sq_one' hw
  rcases quadraticChar_dichotomy hu with h2 | h2 <;>
    rcases quadraticChar_dichotomy hv with h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;> simp_all

open Classical in
theorem qchar_eq {x : K} {k : ℤ} {a b : 𝓞 K} (h : Q.Rep x k a b) :
    qchar ℓ Q.𝔏 x = quadraticChar (ZMod ℓ) (Q.π a * Q.π b) := by
  have hex : ∃ k : ℤ, ∃ a b : 𝓞 K, a ∉ Q.𝔏 ∧ b ∉ Q.𝔏 ∧
      x * (ℓ : K) ^ (-k) = (a : K) / (b : K) := ⟨k, a, b, h⟩
  have hsp := hex.choose_spec.choose_spec.choose_spec
  unfold qchar
  rw [dite_eq_left hex]
  exact (Q.qc_cond (k := hex.choose) (a := hex.choose_spec.choose)
    (b := hex.choose_spec.choose_spec.choose) hsp).trans (Q.qc_inv hsp h)

theorem exists_rep {x : K} (hx : x ≠ 0) : ∃ k a b, Q.Rep x k a b := Q.rep x hx

theorem qchar_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    qchar ℓ Q.𝔏 (x * y) = qchar ℓ Q.𝔏 x * qchar ℓ Q.𝔏 y := by
  obtain ⟨k, a, b, h⟩ := Q.exists_rep hx
  obtain ⟨k', a', b', h'⟩ := Q.exists_rep hy
  have hl : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  have hxy : Q.Rep (x * y) (k + k') (a * a') (b * b') := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Q.mem_iff, map_mul]; exact mul_ne_zero (Q.π_ne h.1) (Q.π_ne h'.1)
    · rw [Q.mem_iff, map_mul]; exact mul_ne_zero (Q.π_ne h.2.1) (Q.π_ne h'.2.1)
    · have := congrArg₂ (· * ·) h.2.2 h'.2.2
      push_cast
      rw [neg_add, zpow_add₀ hl, mul_mul_mul_comm, this]
      ring
  rw [Q.qchar_eq hxy, Q.qchar_eq h, Q.qchar_eq h', ← map_mul]
  congr 1
  simp only [map_mul]; ring

theorem qchar_pm {x : K} (hx : x ≠ 0) : qchar ℓ Q.𝔏 x = 1 ∨ qchar ℓ Q.𝔏 x = -1 := by
  obtain ⟨k, a, b, h⟩ := Q.exists_rep hx
  rw [Q.qchar_eq h]
  exact quadraticChar_dichotomy (mul_ne_zero (Q.π_ne h.1) (Q.π_ne h.2.1))

theorem qchar_one : qchar ℓ Q.𝔏 (1 : K) = 1 := by
  have h : Q.Rep (1 : K) 0 1 1 := by
    have h1 : (1 : 𝓞 K) ∉ Q.𝔏 := by rw [Q.mem_iff]; simp
    exact ⟨h1, h1, by simp⟩
  rw [Q.qchar_eq h]; simp

theorem qchar_sq {z : K} (hz : z ≠ 0) : qchar ℓ Q.𝔏 (z ^ 2) = 1 := by
  rw [pow_two, Q.qchar_mul hz hz]
  rcases Q.qchar_pm hz with h | h <;> rw [h] <;> norm_num

theorem qchar_inv {x : K} (hx : x ≠ 0) : qchar ℓ Q.𝔏 x⁻¹ = qchar ℓ Q.𝔏 x := by
  have h := Q.qchar_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, Q.qchar_one] at h
  rcases Q.qchar_pm hx with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith

theorem qchar_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    qchar ℓ Q.𝔏 (∏ i ∈ s, f i) = ∏ i ∈ s, qchar ℓ Q.𝔏 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q.qchar_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Q.qchar_mul (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.2 fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- On an element `γ ∈ 𝓞_K ∖ 𝔏` the character is the Legendre symbol of its residue. -/
theorem qchar_unit {γ : 𝓞 K} (hγ : γ ∉ Q.𝔏) :
    qchar ℓ Q.𝔏 (γ : K) = quadraticChar (ZMod ℓ) (Q.π γ) := by
  have h1 : (1 : 𝓞 K) ∉ Q.𝔏 := by rw [Q.mem_iff]; simp
  have h : Q.Rep (γ : K) 0 γ 1 := ⟨hγ, h1, by simp⟩
  rw [Q.qchar_eq h]; simp

end QuadData

end IntegerFactorization
