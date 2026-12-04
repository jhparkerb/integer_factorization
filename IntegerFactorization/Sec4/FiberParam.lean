module

public import IntegerFactorization.Sec4.EvalDef
public import IntegerFactorization.Sec4.FiberKernel

@[expose] public section

/-!
# Lattice parametrization of the slices `U_r` of Lemma 4.2(3) (PDF pp. 30-31)

For `c₀ ∈ U_r` the slice `{c̃ ∈ B̃ : f_{c̃}(v_s) = w_s (s < r)}` equals `B̃ ∩ (c₀ + T(L_q))`, where
`T = T_V : ℤⁿ → ℤ^{d+1}` is the injective linear map of `FiberKernel` onto the evaluation kernel
(`n = d + 1 - r`) and `L_q` is the lattice of the optional mod-`q` condition; the mod-`N` condition
`c̃ ∈ L̃_N` is a coset of `Λ_n` in `u`-space. `FiberPar` bundles this.
-/

namespace IntegerFactorization

open FiberKernel Finset

namespace PolyCtx

variable (C : PolyCtx)

theorem f_add_homEval (c h : C.Vec) (a b : ℤ) :
    C.f (c + h) a b = C.f c a b + 3 * homEval h (a, b) := by
  unfold f homEval coeff
  simp only [Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end PolyCtx

namespace EvalData

variable {C : PolyCtx} (V : EvalData C)

/-- The index set `{s : s < r}` of the first `r` evaluation points. -/
def pts (r : ℕ) : Finset (Fin V.R) := Finset.univ.filter fun s => (s : ℕ) < r

theorem card_pts {r : ℕ} (hr : r ≤ V.R) : (V.pts r).card = r := by
  unfold pts
  rw [Fin.card_filter_val_lt]
  omega

theorem mem_pts {r : ℕ} {s : Fin V.R} : s ∈ V.pts r ↔ (s : ℕ) < r := by
  simp [pts]

theorem E_add (c h : C.Vec) (s : Fin V.R) : V.E (c + h) s = V.E c s + 3 * homEval h (V.v s) :=
  C.f_add_homEval c h _ _

/-- The kernel parametrization `T_V` for the first `r` points. -/
noncomputable abbrev Tr (r : ℕ) : (Fin (C.d + 1 - (V.pts r).card) → ℤ) →+ C.Vec :=
  Tvec V.v (V.pts r) (C.d + 1 - (V.pts r).card) C.d

section Hyps

variable {V} (hV : V.Hyp) (r : ℕ)
include hV

theorem pts_gcd : ∀ s ∈ V.pts r, Int.gcd (V.v s).1 (V.v s).2 = 1 := fun s _ => (hV.2.2.1 s).1

theorem pts_pos : ∀ s ∈ V.pts r, 0 < (V.v s).2 := fun s _ => by
  have := (hV.2.2.1 s).2.2; omega

theorem pts_three : ∀ s ∈ V.pts r, 3 * (V.v s).2 ≤ (V.v s).1 := fun s _ => (hV.2.2.1 s).2.1

theorem pts_nc : ∀ s ∈ V.pts r, ∀ t ∈ V.pts r, s ≠ t →
    (V.v s).1 * (V.v t).2 ≠ (V.v s).2 * (V.v t).1 := fun s _ t _ hst => hV.2.1 s t hst

theorem pts_ne : ∀ s ∈ V.pts r, (V.v s).2 ≠ 0 := fun s hs => (pts_pos hV r s hs).ne'

end Hyps

/-- Lemma A: the slice conditions `f_c(v_s) = w_s` (`s < r`) say `c ∈ c₀ + T(ℤⁿ)`. -/
theorem slice_E_iff (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) (hrd : r ≤ C.d) {w : Fin V.R → ℤ}
    {c0 : C.Vec} (hc0 : ∀ s : Fin V.R, (s : ℕ) < r → V.E c0 s = w s) (c : C.Vec) :
    (∀ s : Fin V.R, (s : ℕ) < r → V.E c s = w s) ↔ ∃ u, c = c0 + V.Tr r u := by
  have hcard := V.card_pts hr
  have hd : (V.pts r).card ≤ C.d := by omega
  have key := vanish_iff_mem_range V.v (V.pts r) (pts_gcd hV r) (pts_pos hV r) (pts_nc hV r) hd
  constructor
  · intro hc
    obtain ⟨u, hu⟩ := (key (c - c0)).1 (by
      intro s hs
      have h1 := V.E_add c0 (c - c0) s
      rw [add_sub_cancel] at h1
      have := hc s ((V.mem_pts).1 hs)
      have h0 := hc0 s ((V.mem_pts).1 hs)
      unfold homEval at *
      change V.E c s = _ at h1
      linarith)
    exact ⟨u, by rw [hu]; abel⟩
  · rintro ⟨u, rfl⟩ s hs
    have := (key (V.Tr r u)).2 ⟨u, rfl⟩ s ((V.mem_pts).2 hs)
    rw [V.E_add, this, mul_zero, add_zero]
    exact hc0 s hs

theorem homEval_Tr_one (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) (hrd : r ≤ C.d) (a : ℤ)
    (u : Fin (C.d + 1 - (V.pts r).card) → ℤ) :
    homEval (V.Tr r u) (a, 1) =
      (∏ s ∈ V.pts r, ((V.v s).2 * a - (V.v s).1)) * ∑ j, u j * a ^ (j : ℕ) := by
  have hd : (V.pts r).card ≤ C.d := by rw [V.card_pts hr]; exact hrd
  rw [homEval_one]
  exact sum_Tvec V.v (V.pts r) (pts_ne hV r) hd u a

/-- Lemma B: the optional mod-`q` condition is a congruence `q₁ ∣ ∑ uⱼ ρʲ` on `u`. -/
theorem opt_iff (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) (hrd : r ≤ C.d) (hQ0 : 1 ≤ C.P.Q0)
    {c0 : C.Vec} (hc0 : V.OptCond c0) :
    ∃ (q1 : ℕ) (ρ : ℤ), 1 ≤ q1 ∧ q1 ≤ C.P.Q0 ∧ Nat.Coprime q1 C.N ∧
      ∀ u, V.OptCond (c0 + V.Tr r u) ↔ (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) := by
  cases hopt : V.opt with
  | none =>
    refine ⟨1, 0, le_rfl, hQ0, Nat.coprime_one_left _, fun u => ?_⟩
    simp [OptCond, hopt]
  | some qr =>
    obtain ⟨q, rq⟩ := qr
    obtain ⟨hqp, -, hqQ, hqN, -⟩ := hV.2.2.2.2.2 q rq hopt
    simp only [OptCond, hopt] at hc0
    have hq3 : ¬ (q : ℤ) ∣ 3 := by
      intro h
      exact hqN (dvd_mul_of_dvd_left (by exact_mod_cast h) _)
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hqp
    have hform : ∀ u, V.OptCond (c0 + V.Tr r u) ↔ (q : ℤ) ∣ 3 *
        ((∏ s ∈ V.pts r, ((V.v s).2 * (rq : ℤ) - (V.v s).1)) *
          ∑ j, u j * (rq : ℤ) ^ (j : ℕ)) := by
      intro u
      simp only [OptCond, hopt]
      rw [C.f_add_homEval, V.homEval_Tr_one hV hr hrd]
      constructor
      · intro h
        have := dvd_sub h hc0
        simpa using this
      · intro h
        exact dvd_add hc0 h
    by_cases hA : (q : ℤ) ∣ ∏ s ∈ V.pts r, ((V.v s).2 * (rq : ℤ) - (V.v s).1)
    · refine ⟨1, 0, le_rfl, by omega, Nat.coprime_one_left _, fun u => ?_⟩
      rw [hform]
      simp only [Nat.cast_one, one_dvd, iff_true]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA _) _
    · refine ⟨q, rq, hqp.one_lt.le, hqQ, ?_, fun u => ?_⟩
      · exact (Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hqN (dvd_mul_of_dvd_right h _)
      · rw [hform]
        constructor
        · intro h
          rcases hqz.dvd_or_dvd h with h3 | h3
          · exact absurd h3 hq3
          · exact (hqz.dvd_or_dvd h3).resolve_left hA
        · intro h
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _

end EvalData
namespace PolyCtx

variable (C : PolyCtx)

theorem mN_mul (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) :
    (C.g₁ : ZMod C.N) * (C.mN : ZMod C.N) = C.g₀ := by
  have : NeZero C.N := ⟨hN⟩
  unfold mN
  rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (C.g₁ : ZMod C.N) (C.g₀ : ZMod C.N), mul_assoc,
    ZMod.coe_mul_inv_eq_one _ hcop, mul_one]

theorem dvd_g1_mN_sub (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) :
    (C.N : ℤ) ∣ (C.g₁ : ℤ) * (C.mN : ℤ) - C.g₀ := by
  have := C.mN_mul hN hcop
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [this, sub_self]

theorem InLN_iff_dvd (c : C.Vec) :
    C.InLN c ↔ (C.N : ℤ) ∣ (∑ i, c i * (C.mN : ℤ) ^ (i : ℕ)) - C.rN := by
  unfold InLN
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub (C.rN : ℤ) _ C.N]
  simp only [Int.cast_natCast]
  exact eq_comm

end PolyCtx

namespace EvalData

variable {C : PolyCtx} (V : EvalData C)

/-- The factor `∏ (v_{s,2} m − v_{s,1})` is a unit mod `N`. -/
theorem isCoprime_prod_mN (hV : V.Hyp) (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) (r : ℕ) :
    IsCoprime (∏ s ∈ V.pts r, ((V.v s).2 * (C.mN : ℤ) - (V.v s).1)) (C.N : ℤ) := by
  refine IsCoprime.prod_left fun s _ => ?_
  have h1 : IsCoprime ((V.v s).1 * (C.g₁ : ℤ) - (V.v s).2 * C.g₀) (C.N : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (hV.2.2.2.2.1 s)
  obtain ⟨k, hk⟩ := C.dvd_g1_mN_sub hN hcop
  have h2 : ((V.v s).2 * (C.mN : ℤ) - (V.v s).1) * C.g₁ =
      -((V.v s).1 * (C.g₁ : ℤ) - (V.v s).2 * C.g₀) + (C.N : ℤ) * ((V.v s).2 * k) := by
    have : (C.mN : ℤ) * C.g₁ = C.g₀ + C.N * k := by linarith
    linear_combination (V.v s).2 * this
  have h3 : IsCoprime (((V.v s).2 * (C.mN : ℤ) - (V.v s).1) * C.g₁) (C.N : ℤ) := by
    rw [h2]
    exact (h1.neg_left).add_mul_left_left _
  exact h3.of_mul_left_left

/-- Lemma C: the condition `c₀ + T u ∈ L̃_N` is `N ∣ ∑ uⱼ mʲ − ρ_N`. -/
theorem LN_iff_exists (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) (hrd : r ≤ C.d) (hN : C.N ≠ 0)
    (hcop : Nat.Coprime C.g₁ C.N) (c0 : C.Vec) :
    ∃ ρN : ℤ, ∀ u, C.InLN (c0 + V.Tr r u) ↔
      (C.N : ℤ) ∣ ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ) - ρN := by
  obtain ⟨x, y, hxy⟩ := V.isCoprime_prod_mN hV hN hcop r
  set A : ℤ := ∏ s ∈ V.pts r, ((V.v s).2 * (C.mN : ℤ) - (V.v s).1) with hA
  set K : ℤ := (∑ i, c0 i * (C.mN : ℤ) ^ (i : ℕ)) - C.rN with hK
  refine ⟨-(x * K), fun u => ?_⟩
  have hd : (V.pts r).card ≤ C.d := by rw [V.card_pts hr]; exact hrd
  have hsum : ∑ i, (c0 + V.Tr r u) i * (C.mN : ℤ) ^ (i : ℕ) =
      ∑ i, c0 i * (C.mN : ℤ) ^ (i : ℕ) +
        A * ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ) := by
    rw [← sum_Tvec V.v (V.pts r) (pts_ne hV r) hd u, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [C.InLN_iff_dvd, hsum]
  set U : ℤ := ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ)
  have e : ∑ i, c0 i * (C.mN : ℤ) ^ (i : ℕ) + A * U - C.rN = K + A * U := by rw [hK]; ring
  rw [e]
  constructor
  · intro h
    have h2 : (C.N : ℤ) ∣ x * (K + A * U) := dvd_mul_of_dvd_right h _
    have e2 : U - -(x * K) = x * (K + A * U) + (C.N : ℤ) * (y * U) := by
      linear_combination (-U) * hxy
    rw [e2]
    exact dvd_add h2 (dvd_mul_right _ _)
  · intro h
    have h2 : (C.N : ℤ) ∣ A * (U - -(x * K)) := dvd_mul_of_dvd_right h _
    have e2 : K + A * U = A * (U - -(x * K)) + (C.N : ℤ) * (y * K) := by
      linear_combination (-K) * hxy
    rw [e2]
    exact dvd_add h2 (dvd_mul_right _ _)

/-- The lattice parametrization of a slice (PDF p. 31): `U_r = B̃ ∩ (c₀ + T(L_q))`,
`T` injective with the sup-norm bounds `‖T u‖∞ ≤ ‖u‖∞ ∏ (4/3) v_{s,1}` and
`‖u‖∞ ≤ ‖T u‖∞ ∏ 3/(2 v_{s,1})`, `L_q = {u : q₁ ∣ ∑ uⱼ ρʲ}` (`q₁ ∈ {1, q}`), and
`c₀ + T u ∈ L̃_N` iff `N ∣ ∑ uⱼ m_Nʲ − ρ_N`. -/
structure FiberPar (C : PolyCtx) (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (c0 : C.Vec) where
  n : ℕ
  T : (Fin n → ℤ) →+ C.Vec
  n_eq : n = C.d + 1 - r
  inj : Function.Injective T
  up : ∀ (u : Fin n → ℤ) (M : ℤ), (∀ j, |u j| ≤ M) → ∀ i,
    |(T u i : ℝ)| ≤ (∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ))) * M
  low : ∀ (u : Fin n → ℤ) (a : ℝ), (∀ i, |(T u i : ℝ)| ≤ a) → ∀ j,
    |(u j : ℝ)| ≤ a * ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ)))
  q1 : ℕ
  ρ : ℤ
  q1_pos : 1 ≤ q1
  q1_le : q1 ≤ C.P.Q0
  q1_cop : Nat.Coprime q1 C.N
  slice_iff : ∀ c, c ∈ V.slice r w ↔
    c ∈ C.Bt ∧ ∃ u, c = c0 + T u ∧ (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ)
  ρN : ℤ
  LN_iff : ∀ u, C.InLN (c0 + T u) ↔ (C.N : ℤ) ∣ ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ) - ρN

/-- Every nonempty slice has a lattice parametrization. -/
theorem fiberPar_exists (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) (hrd : r ≤ C.d) (hQ0 : 1 ≤ C.P.Q0)
    (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) {w : Fin V.R → ℤ} {c0 : C.Vec}
    (hc0 : c0 ∈ V.slice r w) : Nonempty (FiberPar C V r w c0) := by
  obtain ⟨hcB, hE, hopt⟩ := (V.mem_slice).1 hc0
  obtain ⟨q1, ρ, h1, h2, h3, hq⟩ := V.opt_iff hV hr hrd hQ0 hopt
  obtain ⟨ρN, hρN⟩ := V.LN_iff_exists hV hr hrd hN hcop c0
  have hcard := V.card_pts hr
  have hd : (V.pts r).card ≤ C.d := by omega
  refine ⟨{ n := C.d + 1 - (V.pts r).card, T := V.Tr r, n_eq := by rw [hcard]
            inj := Tvec_injective V.v (V.pts r) (pts_ne hV r) hd
            up := ?_, low := ?_, q1 := q1, ρ := ρ, q1_pos := h1, q1_le := h2, q1_cop := h3,
            slice_iff := ?_, ρN := ρN, LN_iff := hρN }⟩
  · intro u M hM i
    have h := abs_Tvec_le V.v (V.pts r) hd u M hM i
    have hM0 : (0 : ℝ) ≤ M := by
      have hn : 0 < C.d + 1 - (V.pts r).card := by omega
      exact_mod_cast (abs_nonneg _).trans (hM ⟨0, hn⟩)
    have h' : |(V.Tr r u i : ℝ)| ≤ ((∏ s ∈ V.pts r, (|(V.v s).1| + |(V.v s).2|) : ℤ) : ℝ) * M := by
      exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    push_cast
    refine Finset.prod_le_prod₀ (fun s _ => by positivity) fun s hs => ?_
    have h3 : (3 : ℝ) * (V.v s).2 ≤ (V.v s).1 := by exact_mod_cast pts_three hV r s hs
    have h0 : (0 : ℝ) < (V.v s).2 := by exact_mod_cast pts_pos hV r s hs
    rw [abs_of_pos (by linarith), abs_of_pos h0]
    linarith
  · intro u a hu j
    exact abs_le_of_Tvec_le V.v (V.pts r) (pts_pos hV r) (pts_three hV r) hd u a hu j
  · intro c
    rw [V.mem_slice]
    constructor
    · rintro ⟨hcb, hEc, hOc⟩
      obtain ⟨u, hu⟩ := (V.slice_E_iff hV hr hrd hE c).1 hEc
      refine ⟨hcb, u, hu, (hq u).1 ?_⟩
      rw [← hu]; exact hOc
    · rintro ⟨hcb, u, hu, hdv⟩
      exact ⟨hcb, (V.slice_E_iff hV hr hrd hE c).2 ⟨u, hu⟩, by rw [hu]; exact (hq u).2 hdv⟩

end EvalData

end IntegerFactorization
