module

public import IntegerFactorization.Sec4.Lemma442.ShiftBridge

@[expose] public section

/-!
# Lemma 4.4(2), part 3: the box for the identity shift.
-/

namespace IntegerFactorization

open Real

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-! #### The box `[−W₀, W₀]^{d+1}` for the identity shift: parameters and window bounds -/

/-- For the identity shift, `‖v‖_∞ ≤ W₀` on the box. -/
theorem PolyCtx.linf_id_le (C : PolyCtx) (W₀ : ℕ) :
    ∀ v ∈ boxZ C.d W₀, C.linf (v : C.Vec) ≤ W₀ := by
  intro v hv
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  have := (Fintype.mem_piFinset.1 hv) i
  rw [Finset.mem_Icc] at this
  omega

/-- `R_n` as a real sum, for `a > 0`, `b = −β < 0`. -/
theorem cast_boxRn₀_neg (n : ℕ) {a β : ℤ} (ha : 0 < a) (hβ : 0 < β) (W₀ : ℕ) :
    ((boxRn₀ n a (-β) W₀ : ℕ) : ℝ) =
      (W₀ : ℝ) * ∑ i ∈ Finset.range (n + 1), (a : ℝ) ^ i * (β : ℝ) ^ (n - i) := by
  unfold boxRn
  rw [Nat.cast_mul, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (0 : ℤ) ≤ |a| ^ i * |-β| ^ (n - i) := by positivity
  have h1 : (((|a| ^ i * |-β| ^ (n - i)).toNat : ℕ) : ℝ) =
      ((|a| ^ i * |-β| ^ (n - i) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg h0]
  rw [h1, abs_of_pos ha, abs_neg, abs_of_pos hβ, Int.cast_mul, Int.cast_pow, Int.cast_pow]

/-- `W₀ aⁿ ≤ R_n ≤ (3/2) W₀ aⁿ` for `3β ≤ a`. -/
theorem boxRn₀_neg_bounds (n : ℕ) {a β : ℤ} (ha : 0 < a) (hβ : 0 < β) (h3 : 3 * β ≤ a)
    (W₀ : ℕ) :
    (W₀ : ℝ) * (a : ℝ) ^ n ≤ (boxRn₀ n a (-β) W₀ : ℝ) ∧
      (boxRn₀ n a (-β) W₀ : ℝ) ≤ (W₀ : ℝ) * (3 / 2 * (a : ℝ) ^ n) := by
  rw [cast_boxRn₀_neg n ha hβ W₀]
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
  have hβ0 : (0 : ℝ) ≤ β := by exact_mod_cast hβ.le
  have h3' : 3 * (β : ℝ) ≤ a := by exact_mod_cast h3
  have hW0 : (0 : ℝ) ≤ W₀ := Nat.cast_nonneg _
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hW0
    have := Finset.single_le_sum (f := fun i => (a : ℝ) ^ i * (β : ℝ) ^ (n - i))
      (fun i _ => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hβ0 _))
      (Finset.mem_range.2 (Nat.lt_succ_self n))
    simpa using this
  · exact mul_le_mul_of_nonneg_left (sum_pow_mul_pow_sub_le ha0 hβ0 h3' n) hW0

/-- Deviation of `f_{c̃}(a, b)` from `M aᵈ` on the core: `|f − M aᵈ| ≤ (5 + 6W) aᵈ` for `3b ≤ a`. -/
theorem PolyCtx.f_dev_le (C : PolyCtx) (hHyp : C.Hyp) {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a)
    {c : C.Vec} (hc : 4 * C.l1 c ≤ C.P.W) :
    |(C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤ (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h3' : 3 * (b : ℝ) ≤ a := by exact_mod_cast h3
  have hA0 : (0 : ℝ) < a := by linarith
  have hbA : (b : ℝ) ≤ a := by linarith
  have hnn : ∀ i : ℕ, 0 ≤ (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) := fun i =>
    mul_nonneg (pow_nonneg hA0.le _) (pow_nonneg hb0.le _)
  have hle : ∀ i : ℕ, i ≤ C.d → (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) ≤ (a : ℝ) ^ C.d := by
    intro i hi
    calc (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) ≤ (a : ℝ) ^ i * (a : ℝ) ^ (C.d - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hbA _) (pow_nonneg hA0.le _)
      _ = (a : ℝ) ^ C.d := by rw [← pow_add]; congr 1; omega
  have hW0 : (0 : ℝ) ≤ C.P.W := Nat.cast_nonneg _
  have hterm : ∀ i : Fin (C.d + 1),
      |(C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)| ≤
        2 + 3 * |(c i : ℝ)| + (3 * (C.P.W : ℝ) + 1) := by
    intro i
    have hc1 := le_abs_self (c i : ℝ)
    have hc2 := neg_abs_le (c i : ℝ)
    by_cases hi : (i : ℕ) < C.d
    · have hne : ¬ ((i : ℕ) = C.d) := Nat.ne_of_lt hi
      have hcf : C.coeff c i = (C.hbar i : ℤ) + 3 * c i := by
        unfold PolyCtx.coeff PolyCtx.cbar; rw [ite_eq_left hi]
      have hh : C.hbar i ≤ 2 := by have := hHyp.2.2.1 i; omega
      have hh' : ((C.hbar i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hh
      have hh0 : (0 : ℝ) ≤ ((C.hbar i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [hcf, ite_eq_right hne, sub_zero]
      push_cast
      rw [abs_le]; constructor <;> linarith
    · have heq : (i : ℕ) = C.d := by have := i.2; omega
      have hcf : C.coeff c i = (C.P.M : ℤ) + 3 * C.P.W + 1 + 3 * c i := by
        unfold PolyCtx.coeff PolyCtx.cbar; rw [ite_eq_right hi]
      rw [hcf, ite_eq_left heq]
      push_cast
      rw [abs_le]; constructor <;> linarith
  have hsum : (C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d =
      ∑ i : Fin (C.d + 1), ((C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) := by
    have h1 : (C.f c a b : ℝ) =
        ∑ i : Fin (C.d + 1), (C.coeff c i : ℝ) *
          ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) := by
      unfold PolyCtx.f
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin (C.d + 1), (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) = (C.P.M : ℝ) * (a : ℝ) ^ C.d := by
      rw [Finset.sum_eq_single (Fin.last C.d)]
      · simp
      · intro i _ hi
        have : (i : ℕ) ≠ C.d := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : ∑ i : Fin (C.d + 1), (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)) ≤
      3 / 2 * (a : ℝ) ^ C.d := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i)) (C.d + 1)]
    exact sum_pow_mul_pow_sub_le hA0.le hb0.le h3' C.d
  have hl1 : ∑ i : Fin (C.d + 1), |(c i : ℝ)| = (C.l1 c : ℝ) := by
    have e : ∀ i : Fin (C.d + 1), |(c i : ℝ)| = (((c i).natAbs : ℕ) : ℝ) := fun i => by
      rw [Nat.cast_natAbs, Int.cast_abs]
    unfold PolyCtx.l1
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => e i
  have hl1' : (C.l1 c : ℝ) ≤ C.P.W / 4 := by
    have : (4 : ℝ) * C.l1 c ≤ C.P.W := by exact_mod_cast hc
    linarith
  have hAd : 0 ≤ (a : ℝ) ^ C.d := pow_nonneg hA0.le _
  calc ∑ i : Fin (C.d + 1), |((C.coeff c i : ℝ) - (if (i : ℕ) = C.d then (C.P.M : ℝ) else 0)) *
        ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)))|
      ≤ ∑ i : Fin (C.d + 1), ((3 * (C.P.W : ℝ) + 3) *
          ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) + (3 * (a : ℝ) ^ C.d) * |(c i : ℝ)|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hnn i)]
        have h1 := mul_le_mul_of_nonneg_right (hterm i) (hnn i)
        have h2 : |(c i : ℝ)| * ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ))) ≤
            |(c i : ℝ)| * (a : ℝ) ^ C.d :=
          mul_le_mul_of_nonneg_left (hle i (Nat.lt_succ_iff.1 i.2)) (abs_nonneg _)
        nlinarith [h1, h2]
    _ = (3 * (C.P.W : ℝ) + 3) *
          ∑ i : Fin (C.d + 1), (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - (i : ℕ)) +
        (3 * (a : ℝ) ^ C.d) * ∑ i : Fin (C.d + 1), |(c i : ℝ)| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d := by
        rw [hl1]
        have h1 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 3 * C.P.W + 3 by linarith)
        have h2 := mul_le_mul_of_nonneg_left hl1' (show (0 : ℝ) ≤ 3 * (a : ℝ) ^ C.d by linarith)
        nlinarith [mul_nonneg hW0 hAd]

/-- On the core, `z₀ := f_{c̃}(a, b) ∈ ℕ` is within `e^{−29(ln ln N)²}` of `M aᵈ`. -/
theorem PolyCtx.core_z0 (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) (hHyp : C.Hyp)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) {c : C.Vec} (hc : c ∈ C.Bcore) :
    ∃ z0 : ℕ, (z0 : ℤ) = C.f c a b ∧
      |(z0 : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤
        exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) := by
  classical
  have hc4 : 4 * C.l1 c ≤ C.P.W := (Finset.mem_filter.1 hc).2
  have hdev := C.f_dev_le hHyp hb h3 hc4
  have hKg := Params.Kξ_ge_four_exp hP hL
  have hll := hL.loglog
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  have hWK : C.P.W * (6 * C.P.Kξ) ≤ C.P.M := by unfold Params.W; exact Nat.div_mul_le_self _ _
  have hWK' : (C.P.W : ℝ) * (6 * C.P.Kξ) ≤ C.P.M := by exact_mod_cast hWK
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by linarith)) (Params.W_ge hP hL)
  have hA0 : (0 : ℝ) < a := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    have h3' : 3 * (b : ℝ) ≤ a := by exact_mod_cast h3
    linarith
  obtain ⟨-, hM2, hM0⟩ := Params.M_log hP hL
  have hMpos : (0 : ℝ) < C.P.M := by linarith
  have hD : 0 < (C.P.M : ℝ) * (a : ℝ) ^ C.d := mul_pos hMpos (pow_pos hA0 _)
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
  have hε0 := exp_pos (-29 * C.P.llN ^ 2)
  have hεE : exp (-29 * C.P.llN ^ 2) * exp (29 * (log (log (C.P.N : ℝ))) ^ 2) = 1 := by
    rw [← exp_add, hllN, show -29 * (log (log (C.P.N : ℝ))) ^ 2 +
      29 * (log (log (C.P.N : ℝ))) ^ 2 = 0 by ring, exp_zero]
  -- `ε M ≥ 24 W`
  have hεM : 24 * (C.P.W : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * C.P.M := by
    have h1 : 24 * (C.P.W : ℝ) * exp (29 * (log (log (C.P.N : ℝ))) ^ 2) ≤ C.P.M := by
      nlinarith [mul_le_mul_of_nonneg_left hKg (show (0 : ℝ) ≤ 6 * C.P.W by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    have h3' : exp (-29 * C.P.llN ^ 2) * (24 * (C.P.W : ℝ) *
        exp (29 * (log (log (C.P.N : ℝ))) ^ 2)) = 24 * C.P.W := by
      calc _ = 24 * (C.P.W : ℝ) * (exp (-29 * C.P.llN ^ 2) *
            exp (29 * (log (log (C.P.N : ℝ))) ^ 2)) := by ring
        _ = 24 * C.P.W := by rw [hεE]; ring
    linarith
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ C.d := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hbound : |(C.f c a b : ℝ) - (C.P.M : ℝ) * (a : ℝ) ^ C.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) := by
    refine hdev.trans ?_
    have hAd : 0 ≤ (a : ℝ) ^ C.d := pow_nonneg hA0.le _
    have h1 : (5 + 6 * (C.P.W : ℝ)) ≤ exp (-29 * C.P.llN ^ 2) * C.P.M := by linarith
    calc (5 + 6 * (C.P.W : ℝ)) * (a : ℝ) ^ C.d
        ≤ (exp (-29 * C.P.llN ^ 2) * C.P.M) * (a : ℝ) ^ C.d :=
          mul_le_mul_of_nonneg_right h1 hAd
      _ = _ := by ring
  have hf0 : 0 ≤ C.f c a b := by
    have h1 := (abs_le.1 hbound).1
    have h2 : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) ≤
        1 / 10000 * ((C.P.M : ℝ) * (a : ℝ) ^ C.d) :=
      mul_le_mul_of_nonneg_right hε hD.le
    have : (0 : ℝ) ≤ (C.f c a b : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨(C.f c a b).toNat, Int.toNat_of_nonneg hf0, ?_⟩
  have hcast : (((C.f c a b).toNat : ℕ) : ℝ) = (C.f c a b : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hf0]
  rw [hcast]
  exact hbound


/-- **Box parameters for the identity shift** (`n = d`, `sh = id`, `m_AP = 3`;
PDF p. 37): `W₀ ≈ e^{−32(ln ln N)²} W/((d+1)Λ₀)`, `Δ = W₀`,
`R_min = ⌊e^{−32(ln ln N)²} W₀ aᵈ⌋`; `BoxGeom` holds and every `R ∈ [R_min, R_n]` has
`R ≤ e^{−29(ln ln N)²} M aᵈ/18` and `M aᵈ L_N(1/3, −1/5) ≤ 3R`. -/
theorem PolyCtx.dirId_exists (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) (hg : Int.gcd a b = 1) (ha750 : 750 ≤ a)
    (hae : (a : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4)) :
    ∃ W₀ Rmin : ℕ, C.BoxGeom C.P.d a (-b) W₀ Rmin W₀ (fun v => v) ∧
      ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.P.d a (-b) W₀ →
        (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d) / 18 ∧
        (C.P.M : ℝ) * (a : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R := by
  classical
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  have hW := Params.W_ge hP hL
  have hMW := Params.M_le_W hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hUl : Ups (C.P.N : ℝ) * log (log (C.P.N : ℝ)) = Lambda13 (C.P.N : ℝ) :=
    Ups_mul_loglog hL.one_lt_log
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  have hLm : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
  have hL52 : L13 C.P.N (-5 / 2) = exp (-5 / 2 * Lambda13 (C.P.N : ℝ)) := rfl
  have hWM : (C.P.W : ℝ) ≤ C.P.M := by
    have : C.P.W ≤ C.P.M := by unfold Params.W; exact Nat.div_le_self _ _
    exact_mod_cast this
  set m := Lambda23 (C.P.N : ℝ) with hmdef
  set l3 := Lambda13 (C.P.N : ℝ) with hl3def
  set ℓ := log (log (C.P.N : ℝ)) with hℓdef
  set U := Ups (C.P.N : ℝ) with hUdef
  -- scales
  have hl3m : 10 ^ 6 * l3 ≤ m := by
    rw [e2]; nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ l3)]
  have hsq : (10 : ℝ) ^ 4 ≤ (ℓ + 1) ^ 2 := by
    nlinarith only [mul_nonneg (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 - 100)
      (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 + 100)]
  have hl9 : (10 : ℝ) ^ 9 ≤ l3 := by linarith only [hlll, hsq]
  have hℓ1 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith only [hll]
  have hℓ2 : ℓ ^ 2 ≤ l3 / 10 ^ 5 := by linarith only [hlll, hℓ1]
  have hℓ2m : 32 * ℓ ^ 2 ≤ m := by linarith only [hℓ2, hl3m, hl9]
  have hUl3 : U ≤ l3 := by
    nlinarith only [hUl, hll, hU,
      mul_nonneg (sub_nonneg.2 hll) (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hdl : (C.P.d : ℝ) + 1 ≤ l3 := by linarith only [hd2, hUl3, hU]
  have hdm : (C.P.d : ℝ) + 1 ≤ m := by linarith only [hdl, hl3m, hl9]
  have hd1pos : 1 ≤ C.P.d := by
    have : (1 : ℝ) ≤ C.P.d := by linarith only [hd1, hU]
    exact_mod_cast this
  have hΛ0 : (C.P.Λ0 : ℝ) ≤ 34 * l3 := by
    have h1 : ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) < 32 * (C.P.Λ13h : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 32 * C.P.Λ13h by
        have : (0 : ℝ) ≤ 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
        exact_mod_cast this)
      exact_mod_cast this
    have h2 : (C.P.Λ0 : ℝ) = ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) := rfl
    rw [h2]; linarith only [h1, hΛa, hΛb, hl]
  have hΛ0pos : 1 ≤ C.P.Λ0 := by
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    have : 0 < ⌈32 * C.P.Λ13h⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
      exact_mod_cast this)
    omega
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((C.P.d : ℝ) + 1) * C.P.Λ0 := ⟨_, rfl⟩
  have hΛ0r : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0pos
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    have h1 : (1 : ℝ) ≤ (C.P.d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) C.P.d]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hΛ0r), h1, hΛ0r]
  have hTpos : 0 < T := by linarith only [hT1]
  have hTne : T ≠ 0 := hTpos.ne'
  have hTle : T ≤ 34 * exp (l3 / 20) := by
    have h1 := sq_le_exp_div_20 (show (10 : ℝ) ^ 4 ≤ l3 by linarith only [hl9])
    have h2 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ l3 * (34 * l3) :=
      mul_le_mul hdl hΛ0 (Nat.cast_nonneg _) (by linarith only [hl9])
    rw [hTdef]
    have h3 : l3 * (34 * l3) = 34 * l3 ^ 2 := by ring
    linarith only [h1, h2, h3]
  -- `V = W e^{−32ℓ²}/T`, `W₀ = ⌊V⌋`
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have he32 : exp (-32 * ℓ ^ 2) ≤ 1 / 8 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hll) (by norm_num)
  have he32pos : 0 < exp (-32 * ℓ ^ 2) := exp_pos _
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) / T := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hVdef]; exact div_nonneg (mul_nonneg hWpos.le he32pos.le) hTpos.le
  have hVT : V * T = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := (eq_div_iff hTne).1 hVdef
  have hV7 : exp (7 * m) ≤ V := by
    refine le_of_mul_le_mul_right ?_ hTpos
    rw [hVT]
    have h1 : exp (7 * m) * T ≤ exp (7 * m + 33 + l3 / 20) := by
      have h34 : 34 * exp (l3 / 20) ≤ exp 33 * exp (l3 / 20) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (33 : ℝ)]) (exp_pos _).le
      calc exp (7 * m) * T ≤ exp (7 * m) * (34 * exp (l3 / 20)) :=
            mul_le_mul_of_nonneg_left hTle (exp_pos _).le
        _ ≤ exp (7 * m) * (exp 33 * exp (l3 / 20)) :=
            mul_le_mul_of_nonneg_left h34 (exp_pos _).le
        _ = exp (7 * m + 33 + l3 / 20) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (7 * m + 33 + l3 / 20) ≤ exp (7.995 * m) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hl3m, hℓ2, hl9])
    have h3 : exp (7.995 * m) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_right hW he32pos.le
    linarith only [h1, h2, h3]
  have hexp7 : 7 * m + 1 ≤ exp (7 * m) := add_one_le_exp (7 * m)
  have hV2 : 2 ≤ V := by linarith only [hV7, hexp7, hm8]
  obtain ⟨W₀, hW₀def⟩ : ∃ W₀ : ℕ, W₀ = ⌊V⌋₊ := ⟨_, rfl⟩
  have hW₀le : (W₀ : ℝ) ≤ V := by rw [hW₀def]; exact Nat.floor_le hV0
  have hW₀gt : V < (W₀ : ℝ) + 1 := by rw [hW₀def]; exact Nat.lt_floor_add_one V
  have hW₀ge : V / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀gt, hV2]
  have hW₀7 : exp (7 * m) / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀ge, hV7]
  have hW₀pos : (0 : ℝ) < W₀ := by linarith only [hW₀ge, hV2]
  have hW₀1 : 1 ≤ W₀ := by
    have : (1 : ℝ) ≤ W₀ := by linarith only [hW₀ge, hV2]
    exact_mod_cast this
  have hW₀up : (W₀ : ℝ) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := by
    refine hW₀le.trans ?_
    rw [hVdef]
    exact div_le_self (mul_nonneg hWpos.le he32pos.le) hT1
  -- the point `a`
  have ha0 : (0 : ℝ) < a := by
    have : (0 : ℤ) < a := by omega
    exact_mod_cast this
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ C.P.d := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hAdnn : (0 : ℝ) ≤ (a : ℝ) ^ C.P.d := by linarith only [hAd1]
  have hmax : max |a| |-b| = a := by
    rw [abs_of_pos (by omega : (0 : ℤ) < a), abs_neg, abs_of_pos hb]
    exact max_eq_left (by omega)
  have hexpm : m + 1 ≤ exp m := add_one_le_exp m
  have hd_exp : (C.P.d : ℝ) + 1 ≤ exp m := by linarith only [hexpm, hdm]
  have ha_exp : (a : ℝ) ≤ exp m := hae.trans (exp_le_exp.2 (by linarith only [hm8]))
  have hda : 4 * (C.P.d : ℝ) * a ≤ V / 2 := by
    have h1 : (C.P.d : ℝ) ≤ exp m := by linarith only [hd_exp]
    have h3 : 4 * (C.P.d : ℝ) * a ≤ 4 * (exp m * exp m) := by
      have := mul_le_mul h1 ha_exp ha0.le (exp_pos _).le
      linarith only [this]
    have h4 : 4 * (exp m * exp m) * 2 ≤ exp (7 * m) := by
      have e1' : exp (7 * m) = exp m * exp m * exp (5 * m) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have e2' : 8 ≤ exp (5 * m) := by have := add_one_le_exp (5 * m); linarith only [this, hm8]
      rw [e1']
      linarith only [mul_le_mul_of_nonneg_left e2' (mul_pos (exp_pos m) (exp_pos m)).le]
    linarith only [h3, h4, hV7]
  -- bounds on `R_n`
  obtain ⟨hRn1, hRn2⟩ := boxRn₀_neg_bounds C.P.d (by omega : (0 : ℤ) < a) hb h3 W₀
  -- `x = e^{−32ℓ²} W₀ aᵈ`, `R_min = ⌊x⌋`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = exp (-32 * ℓ ^ 2) * W₀ * (a : ℝ) ^ C.P.d := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]; exact mul_nonneg (mul_nonneg he32pos.le hW₀pos.le) hAdnn
  obtain ⟨Rmin, hRmindef⟩ : ∃ Rmin : ℕ, Rmin = ⌊x⌋₊ := ⟨_, rfl⟩
  have hRle : (Rmin : ℝ) ≤ x := by rw [hRmindef]; exact Nat.floor_le hx0
  have hRgt : x < (Rmin : ℝ) + 1 := by rw [hRmindef]; exact Nat.lt_floor_add_one x
  have hxW : 2 ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) := by
    have h1 : exp (-m) * (exp (7 * m) / 2) ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) :=
      mul_le_mul (exp_le_exp.2 (by linarith only [hℓ2m])) hW₀7 (by positivity) (exp_pos _).le
    have h2 : exp (-m) * exp (7 * m) = exp (6 * m) := by
      rw [← exp_add]; congr 1; ring
    have h3 := add_one_le_exp (6 * m)
    linarith only [h1, h2, h3, hl3m, hl9]
  have hx2 : 2 ≤ x := by
    rw [hxdef]
    linarith only [mul_le_mul hxW hAd1 zero_le_one
      (by linarith only [hxW] : (0 : ℝ) ≤ exp (-32 * ℓ ^ 2) * W₀)]
  have hxle : x ≤ (W₀ : ℝ) * (a : ℝ) ^ C.P.d := by
    rw [hxdef]
    have h1 : exp (-32 * ℓ ^ 2) ≤ 1 := by linarith only [he32]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hW₀pos.le hAdnn)]
  have hRmin1 : 1 ≤ Rmin := by
    rw [hRmindef]; exact Nat.le_floor (by push_cast; linarith only [hx2])
  have hRminRn : Rmin ≤ boxRn₀ C.P.d a (-b) W₀ := by
    have : (Rmin : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := by linarith only [hRle, hxle, hRn1]
    exact_mod_cast this
  have h4da : 4 * (C.P.d : ℤ) * max |a| |-b| ≤ (W₀ : ℤ) := by
    rw [hmax]
    have : 4 * (C.P.d : ℝ) * a ≤ W₀ := by linarith only [hda, hW₀ge]
    exact_mod_cast this
  -- the errors
  have hη : boxEta C.P.d a (-b) W₀ ≤ 2 * exp (-3 * m) := by
    unfold boxEta
    rw [hmax, div_le_iff₀ hW₀pos]
    have h9 : (9 : ℝ) ≤ exp m := by linarith only [hexpm, hm8]
    have h1' : (C.P.d : ℝ) ≤ exp m := by linarith only [hd_exp]
    have hA : 9 * (C.P.d : ℝ) ≤ exp m * exp m :=
      mul_le_mul h9 h1' (Nat.cast_nonneg _) (exp_pos m).le
    have hB : 9 * (C.P.d : ℝ) * ((C.P.d : ℝ) + 1) ≤ exp m * exp m * exp m :=
      mul_le_mul hA hd_exp (by positivity) (by positivity)
    have hC : 9 * (C.P.d : ℝ) * ((C.P.d : ℝ) + 1) * a ≤ exp m * exp m * exp m * exp m :=
      mul_le_mul hB ha_exp ha0.le (by positivity)
    have hexp4 : exp m * exp m * exp m * exp m = exp (-3 * m) * exp (7 * m) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linarith only [hC, hexp4, mul_le_mul_of_nonneg_left hW₀7 (exp_pos (-3 * m)).le]
  have hρ : boxRho C.P.d a (-b) W₀ Rmin ≤ exp (-32 * ℓ ^ 2) + exp (-7 * m) := by
    unfold boxRho
    rw [hmax, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hW₀pos) (pow_pos ha0 _))]
    have h2W : exp (7 * m) ≤ 2 * (W₀ : ℝ) := by linarith only [hW₀7]
    have h1 : exp (7 * m) ≤ 2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d := by
      linarith only [h2W, mul_le_mul_of_nonneg_left hAd1
        (by linarith only [hW₀pos] : (0 : ℝ) ≤ 2 * (W₀ : ℝ))]
    have hone : 1 ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d) := by
      calc (1 : ℝ) = exp (-7 * m) * exp (7 * m) := by
            rw [← exp_add, show -7 * m + 7 * m = 0 by ring, exp_zero]
        _ ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ C.P.d) :=
            mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [hxdef] at hRle
    linarith only [hRle, hone]
  have h12 : 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
    have h1 : 12 * exp (-3 * m) ≤ exp 12 * exp (-3 * m) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (12 : ℝ)]) (exp_pos _).le
    have h2 : exp 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hℓ2, hl3m, hl9])
    linarith only [h1, h2]
  have h7m : exp (-7 * m) ≤ exp (-3 * m) := exp_le_exp.2 (by linarith only [hm8])
  have h30 : 2 * exp (-32 * ℓ ^ 2) ≤ exp (-30 * ℓ ^ 2) := by
    have e1' : exp (-30 * ℓ ^ 2) = exp (2 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have e2' : 2 ≤ exp (2 * ℓ ^ 2) := by
      have := add_one_le_exp (2 * ℓ ^ 2); nlinarith only [this, hll, hsq]
    rw [e1']
    linarith only [mul_le_mul_of_nonneg_right e2' he32pos.le]
  -- `BoxGeom`
  have hbox : C.BoxGeom C.P.d a (-b) W₀ Rmin W₀ (fun v => v) := by
    unfold PolyCtx.BoxGeom
    refine ⟨hd1pos, by omega, by omega, ?_, h4da, hRmin1, hRminRn, ?_, ?_, ?_⟩
    · rw [Int.gcd_neg]; exact hg
    · unfold PolyCtx.BoxOK
      refine ⟨C.linf_id_le W₀, hW₀1, ?_, ?_⟩
      · have : (8 : ℝ) * W₀ ≤ C.P.W := by
          linarith only [hW₀up, mul_le_mul_of_nonneg_left he32 hWpos.le]
        exact_mod_cast this
      · rw [hllN, div_le_iff₀ hWpos, ← hTdef]
        have h1 : T * (W₀ : ℝ) ≤ T * V := mul_le_mul_of_nonneg_left hW₀le hTpos.le
        have h2 : exp (-32 * ℓ ^ 2) ≤ exp (-31 * ℓ ^ 2) :=
          exp_le_exp.2 (by nlinarith only [sq_nonneg ℓ])
        have h3 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-31 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hWpos.le
        linarith only [h1, h3, hVT]
    · rw [hllN]
      linarith only [hη, hρ, h12, h7m, h30, he32pos]
    · rw [hL52]
      have h1 : 2 * exp (-3 * m) ≤ exp (1 + -3 * m) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
      have h2 : exp (1 + -3 * m) ≤ exp (-5 / 2 * l3) :=
        exp_le_exp.2 (by linarith only [hl3m, hl9])
      linarith only [h1, h2, hη]
  refine ⟨W₀, Rmin, hbox, ?_⟩
  intro R hR1 hR2
  have hRR : (R : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := by exact_mod_cast hR2
  have hRge : (Rmin : ℝ) ≤ R := by exact_mod_cast hR1
  have hMpos : (0 : ℝ) < C.P.M := by linarith only [hWM, hWpos]
  refine ⟨?_, ?_⟩
  · -- the upper bound
    rw [hllN]
    have h32 : exp (-32 * ℓ ^ 2) = exp (-29 * ℓ ^ 2) * exp (-3 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3s : exp (-3 * ℓ ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
    have hε0 := exp_pos (-29 * ℓ ^ 2)
    have hp0 : 0 ≤ exp (-29 * ℓ ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d) :=
      mul_nonneg hε0.le (mul_nonneg hMpos.le hAdnn)
    have h1 : (R : ℝ) ≤ ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) :=
      calc (R : ℝ) ≤ (boxRn₀ C.P.d a (-b) W₀ : ℝ) := hRR
        _ ≤ (W₀ : ℝ) * (3 / 2 * (a : ℝ) ^ C.P.d) := hRn2
        _ ≤ ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) :=
          mul_le_mul_of_nonneg_right (hW₀up.trans (mul_le_mul_of_nonneg_right hWM he32pos.le))
            (by linarith only [hAdnn])
    have h2 : ((C.P.M : ℝ) * exp (-32 * ℓ ^ 2)) * (3 / 2 * (a : ℝ) ^ C.P.d) =
        (3 / 2 * exp (-3 * ℓ ^ 2)) * (exp (-29 * ℓ ^ 2) * ((C.P.M : ℝ) * (a : ℝ) ^ C.P.d)) := by
      rw [h32]; ring
    have h4 : 3 / 2 * exp (-3 * ℓ ^ 2) ≤ 1 / 18 := by linarith only [h3s]
    have h5 := mul_le_mul_of_nonneg_right h4 hp0
    linarith only [h1, h2, h5]
  · -- the lower bound
    rw [hLm]
    have hLm0 : 0 ≤ exp (-1 / 5 * l3) := (exp_pos _).le
    have hexpC : 144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3) ≤ exp (-64 * ℓ ^ 2) := by
      have h4896 : (4896 : ℝ) ≤ exp 4895 := by linarith only [add_one_le_exp (4895 : ℝ)]
      have hE1 := exp_pos (30 * (ℓ + 1) ^ 2)
      have hE2 := exp_pos (l3 / 20)
      calc 144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3)
          ≤ 144 * exp (30 * (ℓ + 1) ^ 2) * (34 * exp (l3 / 20)) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle (by positivity)) hLm0
        _ = 4896 * exp (30 * (ℓ + 1) ^ 2) * exp (l3 / 20) * exp (-1 / 5 * l3) := by ring
        _ ≤ exp 4895 * exp (30 * (ℓ + 1) ^ 2) * exp (l3 / 20) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4896 hE1.le) hE2.le) hLm0
        _ = exp (4895 + 30 * (ℓ + 1) ^ 2 + l3 / 20 + -1 / 5 * l3) := by
            rw [exp_add, exp_add, exp_add]
        _ ≤ exp (-64 * ℓ ^ 2) :=
            exp_le_exp.2 (by nlinarith only [hℓ2, hl9, hll, sq_nonneg (ℓ - 1)])
    have hW2 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ 2 * T * W₀ := by
      rw [← hVT]
      linarith only [mul_le_mul_of_nonneg_right
        (show V ≤ 2 * (W₀ : ℝ) by linarith only [hW₀ge]) hTpos.le]
    have hee : exp (-32 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) = exp (-64 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have hA' : 2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)) ≤ exp (-32 * ℓ ^ 2) * W₀ := by
      refine le_of_mul_le_mul_left (a := 2 * T) ?_ (by linarith only [hTpos])
      calc 2 * T * (2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)))
          = 4 * T * (C.P.M : ℝ) * exp (-1 / 5 * l3) := by ring
        _ ≤ 4 * T * (36 * exp (30 * (ℓ + 1) ^ 2) * (C.P.W : ℝ)) * exp (-1 / 5 * l3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMW (by linarith only [hTpos])) hLm0
        _ = (C.P.W : ℝ) * (144 * exp (30 * (ℓ + 1) ^ 2) * T * exp (-1 / 5 * l3)) := by ring
        _ ≤ (C.P.W : ℝ) * exp (-64 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hexpC hWpos.le
        _ = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by rw [← hee]; ring
        _ ≤ (2 * T * W₀) * exp (-32 * ℓ ^ 2) := mul_le_mul_of_nonneg_right hW2 he32pos.le
        _ = 2 * T * (exp (-32 * ℓ ^ 2) * W₀) := by ring
    have hxA : 2 * ((C.P.M : ℝ) * exp (-1 / 5 * l3)) * (a : ℝ) ^ C.P.d ≤ x := by
      rw [hxdef]
      exact mul_le_mul_of_nonneg_right hA' hAdnn
    have hMLa : 0 ≤ (C.P.M : ℝ) * exp (-1 / 5 * l3) * (a : ℝ) ^ C.P.d :=
      mul_nonneg (mul_nonneg hMpos.le hLm0) hAdnn
    linarith only [hRge, hRgt, hx2, hxA]

end IntegerFactorization
