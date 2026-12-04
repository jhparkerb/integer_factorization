module

public import IntegerFactorization.Sec4.Laplace
public import IntegerFactorization.Alg.GaussMod
public import IntegerFactorization.Params.Cases

@[expose] public section

/-!
# Lemma 4.2(1): algebraic and Archimedean properties of `f_{c̃}` (PDF pp. 29–30)
-/

namespace IntegerFactorization

open Real Polynomial

namespace PolyCtx

variable (C : PolyCtx)

theorem coeff_castSucc (c : C.Vec) (i : Fin C.d) :
    C.coeff c i.castSucc = C.hbar i + 3 * c i.castSucc := by
  simp [coeff, cbar, i.isLt]

theorem coeff_last (c : C.Vec) :
    C.coeff c (Fin.last C.d) = C.P.M + 3 * C.P.W + 1 + 3 * c (Fin.last C.d) := by
  simp [coeff, cbar]

theorem f_split (c : C.Vec) (a b : ℤ) :
    C.f c a b = ∑ i : Fin C.d, C.coeff c i.castSucc * a ^ (i : ℕ) * b ^ (C.d - i) +
      C.coeff c (Fin.last C.d) * a ^ C.d := by
  unfold f; rw [Fin.sum_univ_castSucc]; simp

theorem fX_split (c : C.Vec) :
    C.fX c = ∑ i : Fin C.d, Polynomial.C (C.coeff c i.castSucc) * X ^ (i : ℕ) +
      Polynomial.C (C.coeff c (Fin.last C.d)) * X ^ C.d := by
  unfold fX; rw [Fin.sum_univ_castSucc]; simp

theorem three_dvd_M : (3 : ℤ) ∣ C.P.M := ⟨C.P.Mpre, by simp [Params.M]⟩

/-- `f_{c̃}(X,1) mod 3 = h₀`. -/
theorem fX_map_three (c : C.Vec) : (C.fX c).map (Int.castRingHom (ZMod 3)) = C.h0 := by
  rw [fX_split, Polynomial.map_add, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, coeff_castSucc, coeff_last]
  obtain ⟨k, hk⟩ := C.three_dvd_M
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
  unfold h0
  rw [add_comm, Finset.sum_range (fun i => h0.C_ (C.hbar i : ZMod 3) * X ^ i)]
  congr 1
  · have hM : ((C.P.M : ℕ) : ZMod 3) = 0 := by
      simp only [Params.M, Nat.cast_mul]; rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, hM, h3]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [show ((3 : ℤ) : ZMod 3) = 0 by decide]; simp [h0.C_]

theorem fX_leadingCoeff (c : C.Vec) (h : C.coeff c (Fin.last C.d) ≠ 0) :
    (C.fX c).leadingCoeff = C.coeff c (Fin.last C.d) := by
  rw [fX_split]
  have hlow := degree_sum_fin_lt (fun i : Fin C.d => C.coeff c i.castSucc)
  have hdeg : (Polynomial.C (C.coeff c (Fin.last C.d)) * X ^ C.d).degree = (C.d : WithBot ℕ) :=
    degree_C_mul_X_pow _ h
  rw [leadingCoeff_add_of_degree_lt (by rw [hdeg]; exact hlow), leadingCoeff_C_mul_X_pow]

theorem h0_degree : C.h0.degree = (C.d : WithBot ℕ) := by
  unfold h0
  have hlow : (∑ i ∈ Finset.range C.d, h0.C_ (C.hbar i : ZMod 3) * X ^ i).degree <
      (C.d : WithBot ℕ) := by
    rw [Finset.sum_range (fun i => h0.C_ (C.hbar i : ZMod 3) * X ^ i)]
    exact degree_sum_fin_lt _
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlow), degree_X_pow]

/-- `h₀` has no root in `𝔽₃` (it is irreducible of degree `d ≥ 2`). -/
theorem h0_no_root (hC : C.Hyp) (hd : 2 ≤ C.d) (x : ZMod 3) : C.h0.eval x ≠ 0 := by
  intro hx
  have := degree_eq_one_of_irreducible_of_root hC.2.2.2 hx
  rw [C.h0_degree] at this
  have h1 : C.d = 1 := by exact_mod_cast this
  omega

theorem f_cast_three (c : C.Vec) (a b : ℤ) :
    ((C.f c a b : ℤ) : ZMod 3) =
      ∑ i : Fin C.d, (C.hbar i : ZMod 3) * (a : ZMod 3) ^ (i : ℕ) * (b : ZMod 3) ^ (C.d - i) +
        (a : ZMod 3) ^ C.d := by
  have hM : ((C.P.M : ℕ) : ZMod 3) = 0 := by
    simp only [Params.M, Nat.cast_mul]; rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
  rw [f_split]
  push_cast
  simp only [coeff_castSucc, coeff_last]
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide]
  simp [hM]

theorem h0_eval (x : ZMod 3) :
    C.h0.eval x = x ^ C.d + ∑ i : Fin C.d, (C.hbar i : ZMod 3) * x ^ (i : ℕ) := by
  unfold h0
  rw [eval_add, eval_pow, eval_X, eval_finsetSum,
    Finset.sum_range (fun i => eval x (h0.C_ (C.hbar i : ZMod 3) * X ^ i))]
  simp [h0.C_]

/-- `3 ∤ f_{c̃}(a, b)` for coprime `(a, b)`. -/
theorem not_three_dvd_f (hC : C.Hyp) (hd : 2 ≤ C.d) (c : C.Vec) {a b : ℤ}
    (hab : Int.gcd a b = 1) : ¬ (3 : ℤ) ∣ C.f c a b := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, f_cast_three]
  set A := (a : ZMod 3)
  set B := (b : ZMod 3)
  by_cases hB : B = 0
  · have hA : A ≠ 0 := by
      intro hA
      have h1 : (3 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 hA
      have h2 : (3 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hB
      have := Int.dvd_gcd h1 h2
      rw [hab] at this; norm_num at this
    have hsum : ∑ i : Fin C.d, (C.hbar i : ZMod 3) * A ^ (i : ℕ) * B ^ (C.d - i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hB, zero_pow (by omega), mul_zero]
    rw [hsum, zero_add]
    exact pow_ne_zero _ hA
  · have hkey : ∑ i : Fin C.d, (C.hbar i : ZMod 3) * A ^ (i : ℕ) * B ^ (C.d - i) + A ^ C.d =
        B ^ C.d * C.h0.eval (A * B⁻¹) := by
      rw [h0_eval, mul_add, Finset.mul_sum, add_comm]
      congr 1
      · rw [mul_pow, inv_pow, ← mul_assoc, mul_comm (B ^ C.d), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hB), mul_one]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, inv_pow, pow_sub₀ _ hB i.isLt.le]
        ring
    rw [hkey]
    exact mul_ne_zero (pow_ne_zero _ hB) (C.h0_no_root hC hd _)

theorem f_eq_f0 (c : C.Vec) (a b : ℤ) :
    C.f c a b = C.f 0 a b + 3 * ∑ i, c i * a ^ (i : ℕ) * b ^ (C.d - i) := by
  unfold f coeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, mul_zero, add_zero]; ring

/-- `N ∣ f_{c̃}(g₀, g₁)` on `L̃_N`. -/
theorem N_dvd_f (hN : 2 ≤ C.N) (h3 : Nat.Coprime 3 C.N) (hg : Nat.Coprime (C.g₀ * C.g₁) C.N)
    (c : C.Vec) (hc : C.InLN c) : (C.N : ℤ) ∣ C.f c C.g₀ C.g₁ := by
  haveI : NeZero C.N := ⟨by omega⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, f_eq_f0]
  have hg1 : Nat.Coprime C.g₁ C.N := Nat.Coprime.coprime_mul_left hg
  have hu1 : (C.g₁ : ZMod C.N) * (C.g₁ : ZMod C.N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ hg1
  have hcop : Nat.Coprime (3 * C.g₁ ^ C.d) C.N :=
      Nat.coprime_mul_iff_left.2 ⟨h3, Nat.Coprime.pow_left _ hg1⟩
  have hu3 : ((3 * C.g₁ ^ C.d : ℕ) : ZMod C.N) * ((3 * C.g₁ ^ C.d : ℕ) : ZMod C.N)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hcop
  set x : ZMod C.N := (C.g₀ : ZMod C.N) * (C.g₁ : ZMod C.N)⁻¹
  have hmN : ((C.mN : ℕ) : ZMod C.N) = x := ZMod.natCast_zmod_val x
  have hrN : ((C.rN : ℕ) : ZMod C.N) =
      (-(C.f 0 C.g₀ C.g₁) : ZMod C.N) * ((3 * C.g₁ ^ C.d : ℕ) : ZMod C.N)⁻¹ :=
    ZMod.natCast_zmod_val _
  unfold InLN at hc
  push_cast at hc
  rw [hmN, hrN] at hc
  -- `Σ cᵢ g₀ⁱ g₁^{d−i} = g₁^d Σ cᵢ xⁱ`
  have hsum : ((∑ i, c i * (C.g₀ : ℤ) ^ (i : ℕ) * (C.g₁ : ℤ) ^ (C.d - i) : ℤ) : ZMod C.N) =
      (C.g₁ : ZMod C.N) ^ C.d * ∑ i, (c i : ZMod C.N) * x ^ (i : ℕ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ C.d := Nat.lt_succ_iff.1 i.isLt
    have hpow : (C.g₁ : ZMod C.N) ^ C.d =
        (C.g₁ : ZMod C.N) ^ (C.d - i) * (C.g₁ : ZMod C.N) ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hpow]
    simp only [x, mul_pow]
    have : (C.g₁ : ZMod C.N) ^ (i : ℕ) * ((C.g₁ : ZMod C.N)⁻¹) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, hu1, one_pow]
    linear_combination (-((c i : ZMod C.N) * (C.g₀ : ZMod C.N) ^ (i : ℕ) *
      (C.g₁ : ZMod C.N) ^ (C.d - i))) * this
  push_cast at hsum ⊢
  rw [hsum, hc]
  push_cast at hu3 ⊢
  linear_combination (-(C.f 0 C.g₀ C.g₁ : ZMod C.N)) * hu3

theorem abs_le_W_of_mem_Bt {c : C.Vec} (hc : c ∈ C.Bt) (i : Fin (C.d + 1)) :
    |(c i : ℝ)| ≤ C.P.W := by
  have h1 := C.natAbs_le_linf c i
  have h2 := C.mem_Bt_iff.1 hc
  have h3 : ((c i).natAbs : ℝ) ≤ C.P.W := by exact_mod_cast h1.trans h2
  rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem geom_third_le (n : ℕ) : ∑ i : Fin n, (1 / 3 : ℝ) ^ (n - i) ≤ 1 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 3 : ℝ) ^ (n - i)),
    ← Finset.sum_range_reflect]
  have : ∀ j ∈ Finset.range n, (1 / 3 : ℝ) ^ (n - (n - 1 - j)) = 1 / 3 * (1 / 3) ^ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show n - (n - 1 - j) = j + 1 by omega, pow_succ]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 3) ^ n := by positivity
  rw [div_eq_mul_inv]
  norm_num
  nlinarith

/-- The lower-order part of `f_{c̃}(a, b)` for `0 ≤ b ≤ a/3`. -/
theorem low_part_le (hbar : ∀ i, C.hbar i < 3) {c : C.Vec} (hc : c ∈ C.Bt) {a b : ℝ}
    (hb0 : 0 ≤ b) (hba : 3 * b ≤ a) :
    |∑ i : Fin C.d, (C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i)| ≤
      (3 * C.P.W + 2) * a ^ C.d / 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hterm : ∀ i : Fin C.d, |(C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i)| ≤
      (3 * C.P.W + 2) * (a ^ C.d * (1 / 3) ^ (C.d - i)) := by
    intro i
    have hco : |(C.coeff c i.castSucc : ℝ)| ≤ 3 * C.P.W + 2 := by
      rw [coeff_castSucc]; push_cast
      have h1 := C.abs_le_W_of_mem_Bt hc i.castSucc
      have h2 : ((C.hbar i : ℕ) : ℝ) ≤ 2 := by
        have := hbar i; exact_mod_cast (show C.hbar i ≤ 2 by omega)
      calc |((C.hbar i : ℕ) : ℝ) + 3 * (c i.castSucc : ℝ)|
          ≤ |((C.hbar i : ℕ) : ℝ)| + |3 * (c i.castSucc : ℝ)| := abs_add_le _ _
        _ ≤ 2 + 3 * C.P.W := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            linarith
        _ = _ := by ring
    have hpow : a ^ (i : ℕ) * b ^ (C.d - i) ≤ a ^ C.d * (1 / 3) ^ (C.d - i) := by
      have hb3 : b ^ (C.d - i) ≤ (a / 3) ^ (C.d - i) :=
        pow_le_pow_left₀ hb0 (by linarith) _
      have : a ^ C.d = a ^ (i : ℕ) * a ^ (C.d - i) := by
        rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
      rw [this, mul_assoc, ← mul_pow, show a * (1 / 3) = a / 3 by ring]
      exact mul_le_mul_of_nonneg_left hb3 (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg (pow_nonneg hb0 _),
      mul_assoc]
    exact mul_le_mul hco hpow (by positivity) (by positivity)
  calc _ ≤ ∑ i : Fin C.d, |(C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin C.d, (3 * C.P.W + 2) * (a ^ C.d * (1 / 3) ^ (C.d - i)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (3 * C.P.W + 2) * a ^ C.d * ∑ i : Fin C.d, (1 / 3 : ℝ) ^ (C.d - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (3 * C.P.W + 2) * a ^ C.d * (1 / 2) :=
        mul_le_mul_of_nonneg_left (geom_third_le _) (by positivity)
    _ = _ := by ring

end PolyCtx

/-- **L4.2(1)** algebraic and Archimedean properties of `f_{c̃}`. -/
theorem lemma_4_2_1 : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c ∈ C.LNBt,
      (C.N : ℤ) ∣ C.f c C.g₀ C.g₁ ∧
      (C.fX c).map (Int.castRingHom (ZMod 3)) = C.h0 ∧
      Irreducible ((C.fX c).map (Int.castRingHom ℚ)) ∧
      (∀ a b : ℤ, Int.gcd a b = 1 → ¬ (3 : ℤ) ∣ C.f c a b) ∧
      (P.M : ℤ) + 1 ≤ C.coeff c (Fin.last _) ∧
      (C.coeff c (Fin.last _) : ℝ) ≤ P.M * (1 + 2 / P.Kξ) ∧
      C.coeff c (Fin.last _) % 3 = 1 ∧
      ∀ q : ℕ, P.B < q → q ≤ P.Q0 → ∀ w ∈ P.Bq q,
        P.M * (w.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ) ≤ C.f c w.1 w.2 ∧
        (C.f c w.1 w.2 : ℝ) ≤ P.M * (w.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP hC c hcL
  subst hCP
  classical
  obtain ⟨hd9, -, -, -, -⟩ := Params.d_r0_Q0_bounds_of_Ups_ge hP (le_trans
      (by norm_num) hL.U) hL.pow
  obtain ⟨hBH, -, -, -, -, -, hg⟩ := hC.1
  have hB := Params.B_ge hP hL
  have hc : c ∈ C.Bt := (Finset.mem_filter.1 hcL).1
  have hcN : C.InLN c := (Finset.mem_filter.1 hcL).2
  have hN2 : 2 ≤ C.N := le_trans (by norm_num) hP.four_le_N
  have h3 : Nat.Coprime 3 C.N := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have := hBH 3 Nat.prime_three h
    have : 2 ^ 100 < 3 := lt_of_le_of_lt hB this
    norm_num at this
  have hmap := C.fX_map_three c
  -- leading coefficient
  have hlast := C.coeff_last c
  have hcd := C.abs_le_W_of_mem_Bt hc (Fin.last C.d)
  have hcdi := abs_le.1 hcd
  have hcd1 : -(C.P.W : ℤ) ≤ c (Fin.last C.d) := by
    have : (-(C.P.W : ℝ)) ≤ (c (Fin.last C.d) : ℝ) := hcdi.1
    exact_mod_cast this
  have hcd2 : c (Fin.last C.d) ≤ C.P.W := by
    have : (c (Fin.last C.d) : ℝ) ≤ C.P.W := hcdi.2
    exact_mod_cast this
  have hM3 : (C.P.M : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd C.three_dvd_M
  have hmod : C.coeff c (Fin.last C.d) % 3 = 1 := by
    rw [hlast]; omega
  have hlc0 : C.coeff c (Fin.last C.d) ≠ 0 := by intro h; rw [h] at hmod; norm_num at hmod
  -- `W`, `M`, `K_ξ`
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; positivity)) hW
  have hK0 : 0 < C.P.Kξ := by
    rcases Nat.eq_zero_or_pos C.P.Kξ with h | h
    · exfalso
      have : C.P.W = 0 := by simp [Params.W, h]
      have : (C.P.W : ℝ) = 0 := by exact_mod_cast this
      linarith
    · exact h
  have hK0r : (0 : ℝ) < C.P.Kξ := by exact_mod_cast hK0
  have hWM : (6 * C.P.Kξ * C.P.W : ℝ) ≤ C.P.M := by
    have := Nat.div_mul_le_self C.P.M (6 * C.P.Kξ)
    have : (C.P.W * (6 * C.P.Kξ) : ℕ) ≤ C.P.M := this
    have : ((C.P.W * (6 * C.P.Kξ) : ℕ) : ℝ) ≤ C.P.M := by exact_mod_cast this
    push_cast at this; linarith
  have hMK : 6 * (C.P.W : ℝ) ≤ C.P.M / C.P.Kξ := by
    rw [le_div_iff₀ hK0r]; linarith
  refine ⟨C.N_dvd_f hN2 h3 hg c hcN, hmap, ?_, fun a b hab =>
      C.not_three_dvd_f hC (le_trans (by norm_num) hd9) c hab,
    ?_, ?_, hmod, ?_⟩
  · -- irreducibility over `ℚ`
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply irreducible_rat_of_irreducible_mod _ 3
    · rw [C.fX_leadingCoeff c hlc0]
      intro h
      have := Int.emod_emod_of_dvd (C.coeff c (Fin.last C.d)) (dvd_refl (3 : ℤ))
      omega
    · rw [hmap]; exact hC.2.2.2
  · rw [hlast]; omega
  · have : (C.coeff c (Fin.last C.d) : ℝ) ≤ C.P.M + 6 * C.P.W + 1 := by
      rw [hlast]; push_cast; linarith
    have h2 : (C.P.M : ℝ) * (1 + 2 / C.P.Kξ) = C.P.M + 2 * (C.P.M / C.P.Kξ) := by ring
    rw [h2]; linarith
  · intro q hBq hqQ w hw
    obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
    obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hqQ
    set a := (w.1 : ℝ)
    set b := (w.2 : ℝ)
    have hb0 : 0 ≤ b := by linarith
    have hba : 3 * b ≤ a := by linarith
    have ha0 : 0 ≤ a := by linarith
    have hlow := C.low_part_le hC.2.2.1 hc hb0 hba
    have hlowa := abs_le.1 hlow
    have hfr : (C.f c w.1 w.2 : ℝ) =
        ∑ i : Fin C.d, (C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i) +
          (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d := by
      rw [C.f_split]; push_cast; rfl
    have hco1 : (C.P.M : ℝ) + 1 ≤ C.coeff c (Fin.last C.d) := by
      rw [hlast]; push_cast
      have : (-(C.P.W : ℝ)) ≤ c (Fin.last C.d) := hcdi.1
      linarith
    have hco2 : (C.coeff c (Fin.last C.d) : ℝ) ≤ C.P.M + 6 * C.P.W + 1 := by
      rw [hlast]; push_cast; linarith
    have had : 0 ≤ a ^ C.d := pow_nonneg ha0 _
    have hMK' : (C.P.M : ℝ) * (1 / C.P.Kξ) = C.P.M / C.P.Kξ := by ring
    have e1 : (C.P.M : ℝ) * a ^ C.d * (1 - 1 / C.P.Kξ) =
        C.P.M * a ^ C.d - C.P.M / C.P.Kξ * a ^ C.d := by ring
    have e2 : (C.P.M : ℝ) * a ^ C.d * (1 + 2 / C.P.Kξ) =
        C.P.M * a ^ C.d + 2 * (C.P.M / C.P.Kξ) * a ^ C.d := by ring
    have hW6 : 6 * (C.P.W : ℝ) * a ^ C.d ≤ C.P.M / C.P.Kξ * a ^ C.d :=
      mul_le_mul_of_nonneg_right hMK had
    have hWa : a ^ C.d ≤ C.P.W * a ^ C.d := le_mul_of_one_le_left had hW1
    have hc1 : (C.P.M + 1) * a ^ C.d ≤ (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d :=
      mul_le_mul_of_nonneg_right hco1 had
    have hc2 : (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d ≤ (C.P.M + 6 * C.P.W + 1) * a ^ C.d :=
      mul_le_mul_of_nonneg_right hco2 had
    rw [hfr, e1, e2]
    constructor <;> nlinarith


end IntegerFactorization
