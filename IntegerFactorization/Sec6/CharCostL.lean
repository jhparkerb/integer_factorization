module

public import IntegerFactorization.Sec6.CharDrawCost

@[expose] public section

/-!
# Lemma 5.1(3): expected time `≤ L_N(1/3, 7)`, space `≤ L_N(1/3, 4)` (PDF pp. 41–42)

Lemma 5.1(3) (PDF p. 41): "Sampling `L_ch := 4⌈(L̂₁+1)²⌉ + 40` i.i.d. uniform elements
`(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)` (`ι ∈ {1, 2}`) takes expected bit operations `≤ L_N(1/3, 7)` and
deterministic space `≤ L_N(1/3, 4)`". The count of the proof (PDF p. 42):

* "Certify `ℓ` prime deterministically by AKS (Section 2.1) in `O((log₂ x_ch)¹¹) ≤ L_N(1/3, 6.0)`
  time and `O((log₂ x_ch)⁷) ≤ L_N(1/3, 3.8)` space (since `κ_ch = 8/15` gives
  `7κ_ch = 56/15 < 3.8`)": one proposal (`ebnd_chProp`, `prop_time_simp`, `prop_space_simp`) has
  expected time `≤ 1340 C³ (T_cz + 1) n³ Λ¹¹ ≤ L_N(1/3, 6)` (`time_real`: `11 · 8/15 = 88/15`,
  the polylogarithmic factor `≤ L_N(1/3, 2/15)`) and space `≤ 335 C² n Λ⁷ ≤ L_N(1/3, 3.8)`
  (`space_real`: `7 · 8/15 = 56/15`, the rest `≤ L_N(1/3, 1/15)`); AKS dominates, the
  `𝔽_ℓ[X]` work and Cantor–Zassenhaus are `(ln N)^{O(1)} Λ³`.
* "Each sample therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)` proposals"
  (`chDraw_props_le`: `≤ 16 d ln x_ch`; `props_real`: `≤ L_N(1/3, 0.6)`),
* "giving total expected time `≤ L_N(1/3, 7)`": `L_ch ≤ L_N(1/3, 0.4)` samples
  (`total_real`), "using deterministic workspace `≤ L_N(1/3, 4)`" (`total_space_real`).
  All in `chDraw_cost_le`.

Every integer the proposal handles has `≤ Λ = lg x_ch + lg N + 1 + d lg(2M)` bits
(`x_ch = 2^{K_ch}`, coefficients of `f̃` at most `(2M)^d` in absolute value), and
`Λ ≤ 2(K_ch + 1)`, `K_ch + 1 ≤ 4 e^{(8/15)Λ_{1/3} + 1}` for large `N`.
-/

namespace IntegerFactorization

open Real Polynomial
open scoped ENNReal

/-! ### Bit lengths -/

theorem lg_pow_le (a k : ℕ) (hk : 1 ≤ k) : lg (a ^ k) ≤ k * lg a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_pow (by omega)]; unfold lg; simp; omega
  · have h1 : (a ^ k).size ≤ k * a.size := by
      rw [Nat.size_le, pow_mul']
      exact Nat.pow_lt_pow_left (Nat.lt_size_self a) (by omega)
    have h2 : 1 ≤ a.size := Nat.size_pos.2 ha
    unfold lg
    have : max 1 a.size = a.size := max_eq_right h2
    rw [this]
    exact max_le (by nlinarith) h1

theorem lg_le_log (m : ℕ) (hm : 1 ≤ m) : (lg m : ℝ) ≤ log m / log 2 + 1 := by
  have hs : 1 ≤ m.size := Nat.size_pos.2 hm
  have hl : lg m = m.size := max_eq_right hs
  have h2 : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.1 (by omega)
  have h2' : ((m.size - 1 : ℕ) : ℝ) * log 2 ≤ log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [hl]
  have : ((m.size - 1 : ℕ) : ℝ) = (m.size : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
  rw [this] at h2'
  rw [div_add_one hlog2.ne', le_div_iff₀ hlog2]
  nlinarith

theorem one_div_log_two_le : 1 / log (2 : ℝ) ≤ 3 / 2 := by
  have := Real.log_two_gt_d9
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The coefficients of `f̃` have `≤ d lg(2M)` bits (`|cᵢ| ≤ 2M`, `1 ≤ c_d ≤ 2M`, so every
coefficient `cᵢ c_d^{d−1−i}` or the leading `1` is at most `(2M)^d`). -/
theorem ilg_ftil_le (P : Params) (F : FormField) (hF : F.Hyp) (hH : CertHyp P F) :
    ∀ a ∈ FlPoly.repZ F.ftil, ilg a ≤ P.d * lg (2 * P.M) := by
  intro a ha
  have hd : F.d = P.d := hH.1
  have hd1 : 1 ≤ P.d := by have := hF.2.2.2.1; omega
  have hdeg : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range, hdeg] at hi
  have hcd1 : 1 ≤ F.cd := hF.2.2.2.2.1
  have hcdM : F.cd.natAbs ≤ 2 * P.M := by
    have := hH.2.1 F.d (by omega); rw [Int.abs_eq_natAbs] at this; unfold FormField.cd; omega
  have h2M : 1 ≤ 2 * P.M := by unfold FormField.cd at hcd1 hcdM; omega
  have hbound : (F.ftil.coeff i).natAbs ≤ (2 * P.M) ^ P.d := by
    rw [F.ftil_coeff i]
    split_ifs with h1 h2
    · exact Nat.one_le_pow _ _ (by omega)
    · rw [Int.natAbs_mul, Int.natAbs_pow]
      have hci : (F.c i).natAbs ≤ 2 * P.M := by
        have := hH.2.1 i (by omega); rw [Int.abs_eq_natAbs] at this; omega
      calc (F.c i).natAbs * F.cd.natAbs ^ (F.d - 1 - i)
          ≤ (2 * P.M) * (2 * P.M) ^ (F.d - 1 - i) :=
            Nat.mul_le_mul hci (Nat.pow_le_pow_left hcdM _)
        _ = (2 * P.M) ^ (F.d - i) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ (2 * P.M) ^ P.d := Nat.pow_le_pow_right h2M (by omega)
    · simp
  exact (lg_mono hbound).trans (lg_pow_le _ _ hd1)

/-! ### The count of one proposal in one monomial -/

theorem le_mul_of_one_le_of_le {a b c : ℕ} (h : a ≤ b) (hc : 1 ≤ c) : a ≤ b * c :=
  h.trans (Nat.le_mul_of_pos_right _ hc)

/-- One proposal's expected time (`ebnd_chProp`) `≤ 1340 C³ (T_cz + 1) n³ Λ¹¹`. -/
theorem prop_time_simp (C Λ n Tcz : ℕ) (hΛ : 1 ≤ Λ) (hn : 1 ≤ n) :
    C * Λ ^ 11 + ((n + 7) * (C * Λ ^ 2) + (Tcz + 1) * (C * Λ +
      330 * n ^ 3 * Λ * (C * (2 * C * Λ) ^ 2))) ≤
      1340 * (C ^ 3 * (Tcz + 1) * n ^ 3 * Λ ^ 11) := by
  have hC3 : C ≤ C ^ 3 := Nat.le_self_pow (by norm_num) C
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have hn1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hΛ2 : Λ ^ 2 ≤ Λ ^ 11 := Nat.pow_le_pow_right hΛ (by norm_num)
  have hΛ1 : Λ ≤ Λ ^ 11 := Nat.le_self_pow (by norm_num) Λ
  have hΛ3 : Λ ^ 3 ≤ Λ ^ 11 := Nat.pow_le_pow_right hΛ (by norm_num)
  have hT : 1 ≤ Tcz + 1 := by omega
  set V := C ^ 3 * (Tcz + 1) * n ^ 3 * Λ ^ 11
  have a1 : C * Λ ^ 11 ≤ V :=
    Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (le_mul_of_one_le_of_le hC3 hT) hn1)
  have a2 : (n + 7) * (C * Λ ^ 2) ≤ 8 * V := by
    have : (n + 7) * (C * Λ ^ 2) ≤ (8 * n ^ 3) * (C ^ 3 * Λ ^ 11) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul hC3 hΛ2)
    have h2 : (8 * n ^ 3) * (C ^ 3 * Λ ^ 11) ≤ 8 * V := by
      have : (8 * n ^ 3) * (C ^ 3 * Λ ^ 11) * 1 ≤ (8 * n ^ 3) * (C ^ 3 * Λ ^ 11) * (Tcz + 1) :=
        Nat.mul_le_mul_left _ hT
      simp only [V]; nlinarith
    omega
  have a3 : (Tcz + 1) * (C * Λ) ≤ V := by
    have : (Tcz + 1) * (C * Λ) ≤ (Tcz + 1) * (C ^ 3 * Λ ^ 11) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hC3 hΛ1)
    have h2 : (Tcz + 1) * (C ^ 3 * Λ ^ 11) ≤ V := by
      have := Nat.mul_le_mul_left ((Tcz + 1) * (C ^ 3 * Λ ^ 11)) hn1
      simp only [V]; nlinarith
    omega
  have a4 : (Tcz + 1) * (330 * n ^ 3 * Λ * (C * (2 * C * Λ) ^ 2)) =
      1320 * (C ^ 3 * (Tcz + 1) * n ^ 3 * Λ ^ 3) := by ring
  have a5 : C ^ 3 * (Tcz + 1) * n ^ 3 * Λ ^ 3 ≤ V := Nat.mul_le_mul_left _ hΛ3
  rw [mul_add, a4]
  omega

/-- One proposal's space (`ebnd_chProp`) `≤ 335 C² n Λ⁷`. -/
theorem prop_space_simp (C Λ n : ℕ) (hn : 1 ≤ n) :
    C * Λ ^ 7 + 14 * (C * Λ) + 160 * n * (C * (2 * C * Λ)) ≤ 335 * (C ^ 2 * n * Λ ^ 7) := by
  have hC2 : C ≤ C ^ 2 := Nat.le_self_pow (by norm_num) C
  have hΛ7 : Λ ≤ Λ ^ 7 := Nat.le_self_pow (by norm_num) Λ
  set V := C ^ 2 * n * Λ ^ 7
  have a1 : C * Λ ^ 7 ≤ V :=
    Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le hC2 hn)
  have a2 : C * Λ ≤ V := (Nat.mul_le_mul_left C hΛ7).trans a1
  have a3 : 160 * n * (C * (2 * C * Λ)) = 320 * (C ^ 2 * n * Λ) := by ring
  have a4 : C ^ 2 * n * Λ ≤ V := Nat.mul_le_mul_left _ hΛ7
  rw [a3]
  omega

/-! ### The asymptotic facts -/

/-- The polylogarithmic factors of the count, for the constant `C` of §2.1. -/
theorem charCost_polylog (C : ℝ) : EvParams fun P =>
    1758080 * 8 ^ 11 * exp 11 * C * (log (P.N : ℝ) + 1) ^ 6 ≤ exp (2 / 15 * Lambda13 P.N) ∧
      64 * exp 1 * (log (P.N : ℝ) + 1) ^ 1 ≤ exp (1 / 15 * Lambda13 P.N) ∧
      120 * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (2 / 5 * Lambda13 P.N) ∧
      670 * 8 ^ 7 * exp 7 * C * (log (P.N : ℝ) + 1) ^ 1 ≤ exp (1 / 15 * Lambda13 P.N) ∧
      630 * exp 1 * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (1 * Lambda13 P.N) ∧
      100 * exp 1 * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (8 / 15 * Lambda13 P.N) :=
  EvParams.of_eventually (by
    filter_upwards [polylog_le_L13 (1758080 * 8 ^ 11 * exp 11 * C) 6 (δ := 2 / 15) (by norm_num),
      polylog_le_L13 (64 * exp 1) 1 (δ := 1 / 15) (by norm_num),
      polylog_le_L13 120 2 (δ := 2 / 5) (by norm_num),
      polylog_le_L13 (670 * 8 ^ 7 * exp 7 * C) 1 (δ := 1 / 15) (by norm_num),
      polylog_le_L13 (630 * exp 1) 2 (δ := 1) (by norm_num),
      polylog_le_L13 (100 * exp 1) 2 (δ := 8 / 15) (by norm_num)] with N h1 h2 h3 h4 h5 h6 P hPN _
    subst hPN
    exact ⟨h1, h2, h3, h4, h5, h6⟩)

/-! ### The real inequalities of the count -/

/-- One proposal's expected time: `1340 C³ (T_cz + 1) n³ Λ¹¹ ≤ L_N(1/3, 6)` (`T_cz + 1 ≤
82(L+1)³`, `n ≤ 2(L+1)`, `Λ ≤ 8 e^{(8/15)Λ_{1/3} + 1}`, and the polylogarithmic factor
`≤ e^{(2/15)Λ_{1/3}}`; `88/15 + 2/15 = 6`). -/
theorem time_real {C T n Λn L Λ : ℝ} (hC : 0 ≤ C) (hn0 : 0 ≤ n) (hΛn0 : 0 ≤ Λn)
    (hT : T ≤ 82 * (L + 1) ^ 3) (hn : n ≤ 2 * (L + 1)) (hΛn : Λn ≤ 8 * exp (8 / 15 * Λ + 1))
    (p1 : 1758080 * 8 ^ 11 * exp 11 * C * (L + 1) ^ 6 ≤ exp (2 / 15 * Λ)) :
    2 * (1340 * (C * T * n ^ 3 * Λn ^ 11)) ≤ exp (6 * Λ) := by
  have hL : 0 ≤ L + 1 := by nlinarith
  have hE : (8 * exp (8 / 15 * Λ + 1)) ^ 11 = 8 ^ 11 * exp 11 * exp (88 / 15 * Λ) := by
    rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf
  calc 2 * (1340 * (C * T * n ^ 3 * Λn ^ 11))
      ≤ 2 * (1340 * (C * (82 * (L + 1) ^ 3) * (2 * (L + 1)) ^ 3 *
          (8 * exp (8 / 15 * Λ + 1)) ^ 11)) := by
        gcongr
    _ = (1758080 * 8 ^ 11 * exp 11 * C * (L + 1) ^ 6) * exp (88 / 15 * Λ) := by rw [hE]; ring
    _ ≤ exp (2 / 15 * Λ) * exp (88 / 15 * Λ) := mul_le_mul_of_nonneg_right p1 (exp_pos _).le
    _ = exp (6 * Λ) := by rw [← exp_add]; ring_nf

/-- One proposal's space: `335 C n Λ⁷ ≤ e^{(57/15)Λ_{1/3}} = L_N(1/3, 3.8)` (`56/15 + 1/15`). -/
theorem space_real {C n Λn L Λ : ℝ} (hC : 0 ≤ C) (hn0 : 0 ≤ n) (hΛn0 : 0 ≤ Λn)
    (hn : n ≤ 2 * (L + 1)) (hΛn : Λn ≤ 8 * exp (8 / 15 * Λ + 1))
    (p4 : 670 * 8 ^ 7 * exp 7 * C * (L + 1) ≤ exp (1 / 15 * Λ)) :
    335 * (C * n * Λn ^ 7) ≤ exp (57 / 15 * Λ) := by
  have hE : (8 * exp (8 / 15 * Λ + 1)) ^ 7 = 8 ^ 7 * exp 7 * exp (56 / 15 * Λ) := by
    rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf
  calc 335 * (C * n * Λn ^ 7) ≤ 335 * (C * (2 * (L + 1)) * (8 * exp (8 / 15 * Λ + 1)) ^ 7) := by
        gcongr
        exact mul_nonneg hC (by linarith)
    _ = (670 * 8 ^ 7 * exp 7 * C * (L + 1)) * exp (56 / 15 * Λ) := by rw [hE]; ring
    _ ≤ exp (1 / 15 * Λ) * exp (56 / 15 * Λ) := mul_le_mul_of_nonneg_right p4 (exp_pos _).le
    _ = exp (57 / 15 * Λ) := by rw [← exp_add]; ring_nf

/-- The expected number of proposals: `16 d ln x_ch ≤ 64 e L e^{(8/15)Λ_{1/3}} ≤ L_N(1/3, 0.6)`. -/
theorem props_real {d L lx K Λ : ℝ} (hd0 : 0 ≤ d) (hdL : d ≤ L) (hlx0 : 0 ≤ lx) (hlx : lx ≤ K)
    (hK : K + 1 ≤ 4 * exp (8 / 15 * Λ + 1))
    (p2 : 64 * exp 1 * (L + 1) ≤ exp (1 / 15 * Λ)) :
    16 * d * lx ≤ exp (3 / 5 * Λ) := by
  calc 16 * d * lx ≤ 16 * (L + 1) * (4 * exp (8 / 15 * Λ + 1)) := by
        gcongr
        all_goals linarith
    _ = (64 * exp 1 * (L + 1)) * exp (8 / 15 * Λ) := by rw [exp_add]; ring
    _ ≤ exp (1 / 15 * Λ) * exp (8 / 15 * Λ) := mul_le_mul_of_nonneg_right p2 (exp_pos _).le
    _ = exp (3 / 5 * Λ) := by rw [← exp_add]; ring_nf

/-- The total expected time: `L_ch · L_N(1/3, 6) · L_N(1/3, 0.6) ≤ L_N(1/3, 7)`
(`L_ch ≤ 60(L+1)² ≤ e^{(2/5)Λ_{1/3}}`). -/
theorem total_real {Lc L Λ : ℝ} (hLc : Lc ≤ 60 * (L + 1) ^ 2)
    (p3 : 120 * (L + 1) ^ 2 ≤ exp (2 / 5 * Λ)) :
    2 * (Lc * (exp (6 * Λ) * exp (3 / 5 * Λ))) ≤ exp (7 * Λ) := by
  calc 2 * (Lc * (exp (6 * Λ) * exp (3 / 5 * Λ)))
      = (2 * Lc) * (exp (6 * Λ) * exp (3 / 5 * Λ)) := by ring
    _ ≤ exp (2 / 5 * Λ) * (exp (6 * Λ) * exp (3 / 5 * Λ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = exp (7 * Λ) := by rw [← exp_add, ← exp_add]; ring_nf

/-- The space of the bounds `chBoundsC` (`2(K+2) + 2 + C(K+2)` for `K = K_ch`) is `≤
e^{(57/15)Λ_{1/3}}` (`K + 1 ≤ 4E`, `C ≤ e^{Λ/15}`). -/
theorem bounds_space_real {c K Λ : ℝ} (hΛ : 10 ≤ Λ) (hc1 : 1 ≤ c) (hc : c ≤ exp (1 / 15 * Λ))
    (hK0 : 0 ≤ K) (hK : K + 1 ≤ 4 * exp (8 / 15 * Λ + 1)) :
    2 * (K + 2) + 2 + c * (K + 2) ≤ exp (57 / 15 * Λ) := by
  have hE1 : 1 ≤ exp (8 / 15 * Λ + 1) := one_le_exp (by linarith)
  have hE : exp (8 / 15 * Λ + 1) = exp 1 * exp (8 / 15 * Λ) := by rw [exp_add]; ring
  have hK2 : K + 2 ≤ 5 * exp (8 / 15 * Λ + 1) := by linarith
  have h17 : 2 * (K + 2) + 2 + c * (K + 2) ≤ 17 * (c * exp (8 / 15 * Λ + 1)) := by
    have : c * (K + 2) ≤ c * (5 * exp (8 / 15 * Λ + 1)) := by gcongr
    have hcE : exp (8 / 15 * Λ + 1) ≤ c * exp (8 / 15 * Λ + 1) :=
      le_mul_of_one_le_left (by linarith) hc1
    nlinarith
  have h1 : c * exp (8 / 15 * Λ + 1) ≤ exp (1 / 15 * Λ) * (exp 1 * exp (8 / 15 * Λ)) := by
    rw [hE]; gcongr
  have he : exp 1 < 3 := by have := exp_one_lt_d9; linarith
  have h48 : (100 : ℝ) ≤ exp (48 / 15 * Λ) := by
    have h1 := add_one_le_exp (16 / 15 * Λ)
    have h2 : exp (48 / 15 * Λ) = exp (16 / 15 * Λ) ^ 3 := by
      rw [← exp_nat_mul]; ring_nf
    have h3 : (11 : ℝ) ≤ exp (16 / 15 * Λ) := by linarith
    rw [h2]
    calc (100 : ℝ) ≤ 11 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3 3
  have hsplit : exp (57 / 15 * Λ) = exp (1 / 15 * Λ) * exp (8 / 15 * Λ) * exp (48 / 15 * Λ) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have hp : 0 < exp (1 / 15 * Λ) * exp (8 / 15 * Λ) := by positivity
  have h2 : 17 * (exp (1 / 15 * Λ) * (exp 1 * exp (8 / 15 * Λ))) ≤
      exp (1 / 15 * Λ) * exp (8 / 15 * Λ) * 100 := by
    have : exp (1 / 15 * Λ) * (exp 1 * exp (8 / 15 * Λ)) =
        exp 1 * (exp (1 / 15 * Λ) * exp (8 / 15 * Λ)) := by ring
    rw [this]; nlinarith
  calc _ ≤ 17 * (c * exp (8 / 15 * Λ + 1)) := h17
    _ ≤ 17 * (exp (1 / 15 * Λ) * (exp 1 * exp (8 / 15 * Λ))) := by linarith
    _ ≤ exp (1 / 15 * Λ) * exp (8 / 15 * Λ) * 100 := h2
    _ ≤ exp (1 / 15 * Λ) * exp (8 / 15 * Λ) * exp (48 / 15 * Λ) := by gcongr
    _ = _ := hsplit.symm

/-- The total space: the `L_ch` samples and the capped loop's state, `≤ (L_ch + 3) · 10 E`, plus
one proposal and the bounds' computation (`chBoundsC`), each `≤ e^{(57/15)Λ_{1/3}}`, together
`≤ L_N(1/3, 4)`. -/
theorem total_space_real {Lc L Λ S R Pr : ℝ} (hΛ : 10 ≤ Λ)
    (hLc : Lc ≤ 60 * (L + 1) ^ 2) (hL1 : 1 ≤ L + 1)
    (hR : R ≤ (Lc + 3) * (10 * exp (8 / 15 * Λ + 1)))
    (hS : S ≤ exp (57 / 15 * Λ)) (hPr : Pr ≤ exp (57 / 15 * Λ))
    (p5 : 630 * exp 1 * (L + 1) ^ 2 ≤ exp Λ) :
    S + R + Pr ≤ exp (4 * Λ) := by
  have h1 : Lc + 3 ≤ 63 * (L + 1) ^ 2 := by nlinarith
  have hR' : R ≤ (630 * exp 1 * (L + 1) ^ 2) * exp (8 / 15 * Λ) := by
    refine hR.trans ?_
    rw [exp_add]
    have he := exp_pos 1
    have he' := exp_pos (8 / 15 * Λ)
    calc (Lc + 3) * (10 * (exp (8 / 15 * Λ) * exp 1))
        ≤ (63 * (L + 1) ^ 2) * (10 * (exp (8 / 15 * Λ) * exp 1)) := by gcongr
      _ = _ := by ring
  have h3 : (630 * exp 1 * (L + 1) ^ 2) * exp (8 / 15 * Λ) ≤ exp (57 / 15 * Λ) := by
    calc (630 * exp 1 * (L + 1) ^ 2) * exp (8 / 15 * Λ) ≤ exp Λ * exp (8 / 15 * Λ) :=
          mul_le_mul_of_nonneg_right p5 (exp_pos _).le
      _ ≤ exp (57 / 15 * Λ) := by rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have h2 : (3 : ℝ) ≤ exp (1 / 5 * Λ) := by
    have := add_one_le_exp (1 / 5 * Λ); nlinarith
  calc S + R + Pr ≤ 3 * exp (57 / 15 * Λ) := by linarith
    _ ≤ exp (1 / 5 * Λ) * exp (57 / 15 * Λ) := by gcongr
    _ = exp (4 * Λ) := by rw [← exp_add]; ring_nf

/-- The total expected time in `ℝ≥0∞`: `2 · L_ch · L_N(1/3, 6) · (expected proposals) ≤
L_N(1/3, 7)`. -/
theorem time_final {X S : ℝ≥0∞} {lc : ℕ} {L Λ : ℝ}
    (hX : X ≤ (lc : ℝ≥0∞) * (ENNReal.ofReal (exp (6 * Λ)) * S))
    (hS : S ≤ ENNReal.ofReal (exp (3 / 5 * Λ))) (hLc : (lc : ℝ) ≤ 60 * (L + 1) ^ 2)
    (p3 : 120 * (L + 1) ^ 2 ≤ exp (2 / 5 * Λ)) :
    2 * X ≤ ENNReal.ofReal (exp (7 * Λ)) := by
  calc 2 * X ≤ 2 * ((lc : ℝ≥0∞) * (ENNReal.ofReal (exp (6 * Λ)) * S)) := by gcongr
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (lc : ℝ) * (ENNReal.ofReal (exp (6 * Λ)) *
          ENNReal.ofReal (exp (3 / 5 * Λ)))) := by
        rw [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        gcongr
    _ = ENNReal.ofReal (2 * ((lc : ℝ) * (exp (6 * Λ) * exp (3 / 5 * Λ)))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (exp_pos _).le]
    _ ≤ ENNReal.ofReal (exp (7 * Λ)) := ENNReal.ofReal_le_ofReal (total_real hLc p3)

/-! ### Lemma 5.1(3): the derived classes -/

/-- The bounds' time `(x + 1) · C (x + 1)²` is at most one proposal's `1340 C³ (T + 1) n³ Λⁿ¹¹`
(`x + 1 ≤ Λⁿ`). -/
theorem pre_nat_le (C T n Λn x : ℕ) (hx : x + 1 ≤ Λn) (hC : 1 ≤ C) (hΛ : 1 ≤ Λn) (hn : 1 ≤ n) :
    (x + 1) * (C * (x + 1) ^ 2) ≤ 1340 * (C ^ 3 * (T + 1) * n ^ 3 * Λn ^ 11) := by
  have hC3 : C ≤ C ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : Λn ^ 3 ≤ Λn ^ 11 := Nat.pow_le_pow_right hΛ (by norm_num)
  have hT : 1 ≤ (T + 1) * n ^ 3 := Nat.mul_pos (by omega) (pow_pos hn 3)
  calc (x + 1) * (C * (x + 1) ^ 2) ≤ Λn * (C * Λn ^ 2) := by gcongr
    _ = C * Λn ^ 3 := by ring
    _ ≤ C ^ 3 * Λn ^ 11 := Nat.mul_le_mul hC3 h3
    _ = (C ^ 3 * Λn ^ 11) * 1 := (mul_one _).symm
    _ ≤ (C ^ 3 * Λn ^ 11) * ((T + 1) * n ^ 3) := Nat.mul_le_mul_left _ hT
    _ = 1 * (C ^ 3 * (T + 1) * n ^ 3 * Λn ^ 11) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

/-- The `L_ch` draws' time: the bounds' time `pre ≤ ½ e^{6Λ}` plus a proposal's `½ e^{6Λ}` per
proposal, `≥ 1` proposals (`one ≤ Sp`), come to `2 · X ≤ L_N(1/3, 7)`. -/
theorem iid_time_final {X pre Sp : ℝ≥0∞} {lc : ℕ} {L Λ : ℝ}
    (hpre : pre ≤ ENNReal.ofReal (exp (6 * Λ) / 2)) (hone : 1 ≤ Sp)
    (hX : X ≤ (lc : ℝ≥0∞) * (pre + ENNReal.ofReal (exp (6 * Λ) / 2) * Sp))
    (hS : Sp ≤ ENNReal.ofReal (exp (3 / 5 * Λ))) (hLc : (lc : ℝ) ≤ 60 * (L + 1) ^ 2)
    (p3 : 120 * (L + 1) ^ 2 ≤ exp (2 / 5 * Λ)) : 2 * X ≤ ENNReal.ofReal (exp (7 * Λ)) := by
  have hmul : ENNReal.ofReal (exp (6 * Λ) / 2) ≤ ENNReal.ofReal (exp (6 * Λ) / 2) * Sp :=
    calc _ = ENNReal.ofReal (exp (6 * Λ) / 2) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  have h2e : 2 * ENNReal.ofReal (exp (6 * Λ) / 2) = ENNReal.ofReal (exp (6 * Λ)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  refine time_final (hX.trans ?_) hS hLc p3
  gcongr
  calc pre + ENNReal.ofReal (exp (6 * Λ) / 2) * Sp
      ≤ ENNReal.ofReal (exp (6 * Λ) / 2) * Sp + ENNReal.ofReal (exp (6 * Λ) / 2) * Sp :=
        add_le_add (hpre.trans hmul) le_rfl
    _ = _ := by rw [← two_mul, ← mul_assoc, h2e]

/-- `C ≤ C³ ≤ e^{Λ/15}` from the polylogarithmic bound `670 · 8⁷ e⁷ C³ (L+1) ≤ e^{Λ/15}`. -/
theorem C_le_exp {C L Λ : ℝ} (hC1 : 1 ≤ C) (hL1 : 1 ≤ L + 1)
    (p4 : 670 * 8 ^ 7 * exp 7 * C ^ 3 * (L + 1) ≤ exp (1 / 15 * Λ)) : C ≤ exp (1 / 15 * Λ) := by
  have hC13 : C ≤ C ^ 3 := le_self_pow₀ hC1 (by norm_num)
  have hbig : (1 : ℝ) ≤ 670 * 8 ^ 7 * exp 7 := by
    have := one_le_exp (show (0 : ℝ) ≤ 7 by norm_num)
    nlinarith
  have hc0 : (0 : ℝ) ≤ C ^ 3 := by positivity
  have h1 : C ^ 3 ≤ (670 * 8 ^ 7 * exp 7) * C ^ 3 := le_mul_of_one_le_left hc0 hbig
  have h2 : (670 * 8 ^ 7 * exp 7) * C ^ 3 ≤ (670 * 8 ^ 7 * exp 7) * C ^ 3 * (L + 1) :=
    le_mul_of_one_le_right (by positivity) hL1
  have : C ^ 3 ≤ 670 * 8 ^ 7 * exp 7 * C ^ 3 * (L + 1) := h1.trans h2
  linarith only [hC13, this, p4]

/-- The space of the `L_ch` draws (`ebnd_iidDraw` of `ebnd_chDraw`) is `≤ e^{4Λ} = L_N(1/3, 4)`. -/
theorem space_close {L Λ E : ℝ} (Kch lgx Lc Cn n Λn : ℕ) (hlgx : lgx = Kch + 1)
    (hΛ4 : 10 ^ 4 ≤ Λ) (hL1 : 1 ≤ L) (hLch : (Lc : ℝ) ≤ 60 * (L + 1) ^ 2)
    (hKup : (Kch : ℝ) + 1 ≤ 4 * E) (hE1 : 1 ≤ E) (hEdef : E = exp (8 / 15 * Λ + 1))
    (hSpr : ((335 * (Cn ^ 2 * n * Λn ^ 7) : ℕ) : ℝ) ≤ exp (57 / 15 * Λ))
    (hC1 : (1 : ℝ) ≤ Cn) (hCle : (Cn : ℝ) ≤ exp (1 / 15 * Λ))
    (p5 : 630 * exp 1 * (L + 1) ^ 2 ≤ exp Λ) :
    ((2 + Lc * (2 * lgx + 2) + ((2 * (lgx + 1) + 2 + Cn * (lgx + 1)) +
      (2 * lgx + 4 + 335 * (Cn ^ 2 * n * Λn ^ 7)) + (1 + (2 * lgx + 2))) : ℕ) : ℝ) ≤
      exp (4 * Λ) := by
  have hB : ((2 * lgx + 2 : ℕ) : ℝ) ≤ 10 * E := by
    rw [hlgx]; push_cast
    linarith only [hKup, hE1]
  have hR : ((2 + Lc * (2 * lgx + 2) + (2 * lgx + 4) + (1 + (2 * lgx + 2)) : ℕ) : ℝ) ≤
      ((Lc : ℝ) + 3) * (10 * E) := by
    have e1 : ((2 + Lc * (2 * lgx + 2) + (2 * lgx + 4) + (1 + (2 * lgx + 2)) : ℕ) : ℝ) =
        ((Lc : ℝ) + 2) * ((2 * lgx + 2 : ℕ) : ℝ) + 5 := by push_cast; ring
    have h7 : (5 : ℝ) ≤ 10 * E := by linarith only [hE1]
    rw [e1]
    calc ((Lc : ℝ) + 2) * ((2 * lgx + 2 : ℕ) : ℝ) + 5
        ≤ ((Lc : ℝ) + 2) * (10 * E) + 10 * E :=
          add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) h7
      _ = _ := by ring
  rw [hEdef] at hR
  have hPr := bounds_space_real (c := (Cn : ℝ)) (K := (Kch : ℝ)) (Λ := Λ)
    (by linarith only [hΛ4]) hC1 hCle (Nat.cast_nonneg _)
    (by rw [hEdef] at hKup; linarith only [hKup])
  have hS := total_space_real (Lc := (Lc : ℝ)) (L := L) (Λ := Λ)
    (S := ((335 * (Cn ^ 2 * n * Λn ^ 7) : ℕ) : ℝ))
    (R := ((2 + Lc * (2 * lgx + 2) + (2 * lgx + 4) + (1 + (2 * lgx + 2)) : ℕ) : ℝ))
    (Pr := (2 * (Kch : ℝ) + 4 + 2 + Cn * ((Kch : ℝ) + 2)))
    (by linarith only [hΛ4]) hLch (by linarith only [hL1]) hR hSpr
    (by linarith only [hPr]) p5
  refine le_trans (le_of_eq ?_) hS
  rw [hlgx]; push_cast; ring

set_option maxHeartbeats 600000 in
/-- **Lemma 5.1(3), time and space** (PDF p. 41: "Sampling `L_ch` … i.i.d. uniform elements
`(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)` takes expected bit operations `≤ L_N(1/3, 7)` and deterministic
space `≤ L_N(1/3, 4)`"), by the count of PDF p. 42, for every sufficiently large `N`:

1. one proposal (AKS "in `O((log₂ x_ch)¹¹) ≤ L_N(1/3, 6.0)` time and `O((log₂ x_ch)⁷) ≤
   L_N(1/3, 3.8)` space", the `𝔽_ℓ[X]` steps and Cantor–Zassenhaus below it) has expected time
   `≤ L_N(1/3, 6)` and space `≤ L_N(1/3, 3.8)` on every coin sequence;
2. "Each sample therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)` proposals": the expected
   number of proposals `∑_{k<T_out} rᵏ` of the capped sampler is `≤ L_N(1/3, 0.6)`;
3. "giving total expected time `≤ L_N(1/3, 7)`": the `L_ch` i.i.d. capped draws (`iidDraw`,
   Definition 6.1 Step 2, PDF p. 45) for one `ι` take expected time `≤ L_N(1/3, 7)/2` (so the
   draws for `ι ∈ {1, 2}` together `≤ L_N(1/3, 7)`) and space `≤ L_N(1/3, 4)` on every coin
   sequence. -/
theorem chDraw_cost_le_of_props_le (prim : Primitives) : EvParams fun P =>
    ∀ f : ℤ[X], f.Monic → f.natDegree = P.d →
      (∀ a ∈ FlPoly.repZ f, ilg a ≤ P.d * lg (2 * P.M)) →
      ((prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).expTime ≤
          ENNReal.ofReal (L13 P.N 6) ∧
        ∀ ω, (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).space ω ≤
          (⌊L13 P.N 3.8⌋₊ : ℕ∞)) ∧
      (∑ k ∈ Finset.range (P.Tout),
          (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).outProb (· = some none) ^ k ≤
        ENNReal.ofReal (16 * P.d * Real.log P.xch) →
        ∑ k ∈ Finset.range (P.Tout),
          (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).outProb (· = some none) ^ k ≤
          ENNReal.ofReal (L13 P.N 0.6) ∧
        2 * (Comp.iidDraw (prim.chDraw P f) (Lch P)).expTime ≤ ENNReal.ofReal (L13 P.N 7)) ∧
      ∀ ω, (Comp.iidDraw (prim.chDraw P f) (Lch P)).space ω ≤ (⌊L13 P.N 4⌋₊ : ℕ∞) := by
  refine (((charCost_polylog ((prim.C : ℝ) ^ 3)).and Params.evLargeN).and
    (xch_large 20)).mono fun P hP hall f hf hdegd hcoef => ?_
  obtain ⟨⟨⟨p1, p2, p3, p4, p5, p6⟩, hL⟩, hx20⟩ := hall
  have hx20' : 20 ≤ P.xch := by exact_mod_cast hx20
  have hd : 1 ≤ P.d := by unfold Params.d; omega
  have hdeg : 0 < f.natDegree := by omega
  simp only [pow_one, one_mul] at p2 p4 p5
  set L := log (P.N : ℝ) with hLdef
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  set E := exp (8 / 15 * Λ + 1) with hEdef
  have hL4 : 10 ^ 4 ≤ L := hL.logN
  have hL1 : 1 ≤ L := by linarith
  have hΛ4 : 10 ^ 4 ≤ Λ := hL.lam
  have hE1 : 1 ≤ E := one_le_exp (by positivity)
  have hC1 : (1 : ℝ) ≤ prim.C := by exact_mod_cast prim.one_le_C
  -- the parameters
  have hdL : (P.d : ℝ) ≤ L := by
    have h1 := (Params.d_near hP hL).2
    have h2 := Ups_le_log (x := (P.N : ℝ)) (by linarith [exp_one_lt_d9])
    linarith
  have hL1h := abs_le.1 hP.L1h_near
  have hTcz : (Primitives.Tcz P : ℝ) + 1 ≤ 82 * (L + 1) ^ 3 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 by
      positivity)
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (L + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 ≤ 20 * L * (L + 2) ^ 2 := by gcongr
    have : (Primitives.Tcz P : ℝ) < 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 + 1 := h1
    nlinarith
  have hLch : (Lch P : ℝ) ≤ 60 * (L + 1) ^ 2 := by
    unfold Lch
    have h1 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (P.L1h + 1) ^ 2 by positivity)
    have h1' : (⌈(P.L1h + 1) ^ 2⌉₊ : ℝ) < ((P.L1h : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast h1
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (L + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    push_cast
    nlinarith
  -- `K_ch` and `x_ch = 2^{K_ch}`
  have hΛh := abs_le.1 hP.Λ13h_near
  obtain ⟨hKlo', hKup'⟩ := Params.expWin_bounds hP.Kch_win
  have hKup : (P.Kch : ℝ) + 1 ≤ 4 * E := by
    have : exp (8 / 15 * (P.Λ13h : ℝ)) ≤ E := exp_le_exp.2 (by linarith)
    linarith
  have hKlo : 50 * (L + 1) ^ 2 - 1 ≤ (P.Kch : ℝ) := by
    have h1 : exp (8 / 15 * Λ - 1) ≤ exp (8 / 15 * (P.Λ13h : ℝ)) := exp_le_exp.2 (by linarith)
    have h2 : exp (8 / 15 * Λ - 1) * exp 1 = exp (8 / 15 * Λ) := by rw [← exp_add]; ring_nf
    have he := exp_pos 1
    nlinarith
  have hlgx : lg P.xch = P.Kch + 1 := lg_two_pow _
  have hxK : P.Kch + 1 ≤ P.xch := Nat.lt_two_pow_self
  -- the bits of `N`, `2M` and of the coefficients of `f̃`
  have hlg2 := one_div_log_two_le
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hN1 : 1 ≤ P.N := by
    rcases Nat.eq_zero_or_pos P.N with h | h
    · rw [hLdef, h] at hL4; simp at hL4; linarith
    · exact h
  have hlgN : (lg P.N : ℝ) ≤ 2 * L + 1 := by
    have h := lg_le_log P.N hN1
    have : log (P.N : ℝ) / log 2 ≤ 3 / 2 * L := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hlg2 (by linarith)
    linarith
  have hcd : 1 ≤ 2 * P.M := by
    have h := (Params.M_log hP hL).2.2
    have : 1 ≤ P.M := by exact_mod_cast h
    omega
  have hlgM : (lg (2 * P.M) : ℝ) ≤ 18 * (L + 1) := by
    have h := lg_le_log (2 * P.M) hcd
    obtain ⟨-, hMp⟩ := Params.expWin_bounds hP.Mpre_win
    have hΛ23 := abs_le.1 hP.Λ23h_near
    have hl23 := Lambda23_le_log (N := P.N) hL1
    have hMe : (P.Mpre : ℝ) ≤ 3 * exp (8 * L + 8) := by
      have : exp (8 * (P.Λ23h : ℝ)) ≤ exp (8 * L + 8) := exp_le_exp.2 (by linarith)
      have := one_le_exp (show 0 ≤ 8 * L + 8 by linarith)
      linarith
    have h2M : ((2 * P.M : ℕ) : ℝ) ≤ 18 * exp (8 * L + 8) := by
      unfold Params.M; push_cast; linarith
    have hpos : (0 : ℝ) < ((2 * P.M : ℕ) : ℝ) := by exact_mod_cast hcd
    have hlog : log ((2 * P.M : ℕ) : ℝ) ≤ 8 * L + 11 := by
      calc log ((2 * P.M : ℕ) : ℝ) ≤ log (18 * exp (8 * L + 8)) := Real.log_le_log hpos h2M
        _ = log 18 + (8 * L + 8) := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', log_exp]
        _ ≤ 8 * L + 11 := by
            have : log (18 : ℝ) < 3 := by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have := exp_one_gt_d9
              calc (18 : ℝ) < 2.7 ^ 3 := by norm_num
                _ ≤ exp 1 ^ 3 := by gcongr; linarith
                _ = exp 3 := by rw [← exp_nat_mul]; norm_num
            linarith
    have : log ((2 * P.M : ℕ) : ℝ) / log 2 ≤ 3 / 2 * (8 * L + 11) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul hlg2 hlog (Real.log_nonneg (by exact_mod_cast hcd)) (by norm_num)
    linarith
  -- the bit bound `Λₙ` and the length bound `n`
  obtain ⟨A, hA⟩ : ∃ x, x = P.d * lg (2 * P.M) := ⟨_, rfl⟩
  obtain ⟨Λn, hΛn⟩ : ∃ x, x = lg P.xch + lg P.N + 1 + A := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = P.d + 2 := ⟨_, rfl⟩
  have hAr : (A : ℝ) ≤ 18 * (L + 1) ^ 2 := by
    rw [hA]; push_cast
    calc (P.d : ℝ) * lg (2 * P.M) ≤ (L + 1) * (18 * (L + 1)) :=
          mul_le_mul (by linarith) hlgM (Nat.cast_nonneg _) (by linarith)
      _ = 18 * (L + 1) ^ 2 := by ring
  have hnr0 : (n : ℝ) = P.d + 2 := by rw [hn]; push_cast; ring
  have hsq : L + 1 ≤ (L + 1) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hpoly : lg P.N + 1 + A + 2 * n + 2 ≤ P.Kch := by
    have : ((lg P.N + 1 + A + 2 * n + 2 : ℕ) : ℝ) ≤ P.Kch := by
      push_cast
      linarith
    exact_mod_cast this
  have hΛnK : Λn ≤ 2 * (P.Kch + 1) := by rw [hΛn, hlgx]; omega
  have hΛnr : (Λn : ℝ) ≤ 8 * E := by
    have : (Λn : ℝ) ≤ 2 * ((P.Kch : ℝ) + 1) := by exact_mod_cast hΛnK
    linarith
  have hnr : (n : ℝ) ≤ 2 * (L + 1) := by linarith
  have hΛn1 : 1 ≤ Λn := by rw [hΛn]; omega
  have hn1 : 1 ≤ n := by omega
  -- one proposal
  have hdeg' : f.natDegree = P.d := hdegd
  have hprop := prim.ebnd_chProp P (Primitives.Tcz P) f hf (n := n) (Λ := Λn) (by omega)
    (by omega) (by omega) (by omega)
    ((lg_mono (show P.d ≤ P.xch by omega)).trans (by omega))
    (fun a ha => (hcoef a ha).trans (by omega))
  -- its expected time: `≤ L_N(1/3, 6)`
  have hEp := prop_time_simp prim.C Λn n (Primitives.Tcz P) hΛn1 hn1
  have hΛnr' : (Λn : ℝ) ≤ 8 * exp (8 / 15 * Λ + 1) := hΛnr
  have hEpr : ((1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 * Λn ^ 11) : ℕ) : ℝ) ≤
      L13 P.N 6 / 2 := by
    have h := time_real (C := (prim.C : ℝ) ^ 3) (T := (Primitives.Tcz P : ℝ) + 1)
      (n := (n : ℝ)) (Λn := (Λn : ℝ)) (L := L) (Λ := Λ) (by positivity)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hTcz hnr hΛnr' p1
    unfold L13; rw [← hΛdef]; push_cast; linarith only [h]
  -- its space: `≤ L_N(1/3, 3.8)`
  have hSp := prop_space_simp prim.C Λn n hn1
  have hSpr : ((335 * (prim.C ^ 2 * n * Λn ^ 7) : ℕ) : ℝ) ≤ exp (57 / 15 * Λ) := by
    have hC23 : (prim.C : ℝ) ^ 2 ≤ (prim.C : ℝ) ^ 3 := pow_le_pow_right₀ hC1 (by norm_num)
    have h := space_real (C := (prim.C : ℝ) ^ 3) (n := (n : ℝ)) (Λn := (Λn : ℝ)) (L := L)
      (Λ := Λ) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hnr hΛnr' p4
    push_cast
    refine le_trans ?_ h
    gcongr
  have h38 : exp (57 / 15 * Λ) = L13 P.N 3.8 := by unfold L13; rw [← hΛdef]; norm_num
  -- the expected number of proposals: `≤ 16 d ln x_ch ≤ L_N(1/3, 0.6)`
  have hlx : log (P.xch : ℝ) ≤ P.Kch := by
    unfold Params.xch; push_cast; rw [Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Real.log_two_lt_d9.le.trans (by norm_num))
  have hlx0 : 0 ≤ log (P.xch : ℝ) := Real.log_natCast_nonneg _
  have hpr : ∑ k ∈ Finset.range (P.Tout),
      (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).outProb (· = some none) ^ k ≤
      ENNReal.ofReal (16 * P.d * Real.log P.xch) → ∑ k ∈ Finset.range (P.Tout),
      (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).outProb (· = some none) ^ k ≤
      ENNReal.ofReal (L13 P.N 0.6) := fun hnum => by
    refine hnum.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := props_real (Nat.cast_nonneg _) hdL hlx0 hlx hKup p2
    unfold L13; rw [← hΛdef]; norm_num; exact h
  -- the `L_ch` draws
  have hpropH := (hprop.mono (e' := ENNReal.ofReal (L13 P.N 6 / 2))
    (s' := 335 * (prim.C ^ 2 * n * Λn ^ 7)) (by
      calc _ ≤ ((1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 * Λn ^ 11) : ℕ) :
            ℝ≥0∞) := by exact_mod_cast hEp
        _ = ENNReal.ofReal (((1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 *
              Λn ^ 11) : ℕ) : ℝ)) := (ENNReal.ofReal_natCast _).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hEpr) hSp fun _ h => h)
  have hL6 : 0 ≤ L13 P.N 6 := by unfold L13; exact (exp_pos _).le
  have hpropE := hpropH.mono (e' := ENNReal.ofReal (L13 P.N 6))
    (s' := 335 * (prim.C ^ 2 * n * Λn ^ 7))
    (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl fun _ h => h
  have hdraw := prim.ebnd_chDraw P f hf hdeg hpropH
  -- the bounds' time is at most one proposal's
  have hpre_nat : (lg P.xch + 1) * (prim.C * (lg P.xch + 1) ^ 2) ≤
      1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 * Λn ^ 11) := by
    exact pre_nat_le prim.C (Primitives.Tcz P) n Λn (lg P.xch) (by omega) prim.one_le_C hΛn1 hn1
  have hpre : (((lg P.xch + 1) * (prim.C * (lg P.xch + 1) ^ 2) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (L13 P.N 6 / 2) := by
    calc _ ≤ ((1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 * Λn ^ 11) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hpre_nat
      _ = ENNReal.ofReal (((1340 * (prim.C ^ 3 * (Primitives.Tcz P + 1) * n ^ 3 *
            Λn ^ 11) : ℕ) : ℝ)) := (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hEpr
  have hTout : 0 < P.Tout := by
    have := (Params.expWin_log hP.Tout_win (by linarith)).1
    exact_mod_cast this
  have hiid := Comp.ebnd_iidDraw hdraw (Lch P)
  refine ⟨⟨hpropE.2.1, fun ω => (hpropE.space_le ω).trans ?_⟩, fun hnum => ⟨hpr hnum, ?_⟩,
    fun ω => (hiid.space_le ω).trans ?_⟩
  · exact_mod_cast Nat.le_floor (by rw [← h38]; exact hSpr)
  · -- expected time `≤ L_ch · L_N(1/3, 6) · L_N(1/3, 0.6)`, twice that `≤ L_N(1/3, 7)`
    have h6 : L13 P.N 6 = exp (6 * Λ) := by unfold L13; rw [← hΛdef]
    have h06 : L13 P.N 0.6 = exp (3 / 5 * Λ) := by unfold L13; rw [← hΛdef]; norm_num
    have h7 : L13 P.N 7 = exp (7 * Λ) := by unfold L13; rw [← hΛdef]
    rw [h7]
    have hone : 1 ≤ ∑ k ∈ Finset.range (P.Tout),
        (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ f)).outProb (· = some none) ^ k := by
      simpa using Finset.single_le_sum (f := fun k => (prim.chPropAt P (Primitives.Tcz P)
        (FlPoly.repZ f)).outProb (· = some none) ^ k) (fun _ _ => zero_le)
        (Finset.mem_range.2 hTout)
    exact iid_time_final (pre := (((lg P.xch + 1) * (prim.C * (lg P.xch + 1) ^ 2) : ℕ) : ℝ≥0∞))
      (by rw [← h6]; exact hpre) hone (by rw [← h6]; exact hiid.2.1)
      (by rw [← h06]; exact hpr hnum) hLch p3
  · -- space `≤ L_N(1/3, 4)`
    have hCle : (prim.C : ℝ) ≤ exp (1 / 15 * Λ) := C_le_exp hC1 (by linarith only [hL1]) p4
    have hfin := space_close P.Kch (lg P.xch) (Lch P) prim.C n Λn hlgx hΛ4 hL1 hLch hKup hE1
      hEdef hSpr hC1 hCle p5
    exact_mod_cast Nat.le_floor (hfin.trans_eq (by unfold L13; rw [← hΛdef]))


/-- `chDraw_cost_le_of_props_le` on a form field (`F.Hyp`, `CertHyp`): the expected number of
proposals `≤ 16 d ln x_ch` (`chDraw_props_le`). -/
theorem chDraw_cost_le (hC : ClassicalInputs) (prim : Primitives) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      ((prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ F.ftil)).expTime ≤
          ENNReal.ofReal (L13 P.N 6) ∧
        ∀ ω, (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ F.ftil)).space ω ≤
          (⌊L13 P.N 3.8⌋₊ : ℕ∞)) ∧
      ∑ k ∈ Finset.range (P.Tout),
          (prim.chPropAt P (Primitives.Tcz P) (FlPoly.repZ F.ftil)).outProb (· = some none) ^ k ≤
        ENNReal.ofReal (L13 P.N 0.6) ∧
      2 * (Comp.iidDraw (prim.chDraw P F.ftil) (Lch P)).expTime ≤ ENNReal.ofReal (L13 P.N 7) ∧
      ∀ ω, (Comp.iidDraw (prim.chDraw P F.ftil) (Lch P)).space ω ≤ (⌊L13 P.N 4⌋₊ : ℕ∞) := by
  refine ((chDraw_cost_le_of_props_le prim).and (Primitives.chDraw_props_le hC)).mono
    fun P hP hall F hF hH => ?_
  obtain ⟨hpoly, hprops⟩ := hall
  have hdeg' : F.ftil.natDegree = P.d := by
    rw [natDegree_eq_of_degree_eq_some F.ftil_degree, hH.1]
  obtain ⟨h1, h2, h3⟩ := hpoly F.ftil F.ftil_monic hdeg' (ilg_ftil_le P F hF hH)
  obtain ⟨h21, h22⟩ := h2 (hprops F hF hH prim)
  exact ⟨h1, h21, h22, h3⟩

end IntegerFactorization
