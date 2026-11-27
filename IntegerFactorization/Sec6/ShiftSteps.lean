import IntegerFactorization.Sec6.ShiftCore
import IntegerFactorization.Sec6.Descent

/-!
# Algebra of the shifts of Lemma 4.6(2) (PDF pp. 39–40)

The vectors `vecSh i j = g₁ eᵢ − g₀ eⱼ` lie in `ker latHom` (`g₁ m_N ≡ g₀`), and
`c ↦ c + u·vecSh` moves `c_d` (`i = d`, `j = d−1`), resp. `∂f/∂X(g₀,g₁)` and `f(a,b)`
(`i = 1`, `j = 0`), linearly in `u`.
-/

namespace IntegerFactorization

open Real Polynomial

theorem term_alg {R : Type*} [CommRing R] (D i : ℕ) (hi : i < D) (g0 g1 m cd a : R)
    (hm : g1 * m = g0) :
    g1 ^ (D - 1) * (a * cd ^ (D - 1 - i) * ((i : R) * (cd * m) ^ (i - 1))) =
      cd ^ (D - 2) * ((i : R) * a * g0 ^ (i - 1) * g1 ^ (D - i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, D = k + 1 + e + 1 := ⟨D - k - 2, by omega⟩
  have e1 : k + 1 + e + 1 - 1 = k + e + 1 := by omega
  have e2 : k + 1 + e + 1 - 1 - (k + 1) = e := by omega
  have e3 : k + 1 - 1 = k := by omega
  have e4 : k + 1 + e + 1 - 2 = k + e := by omega
  have e5 : k + 1 + e + 1 - (k + 1) = e + 1 := by omega
  rw [e1, e3, e4, e5, show k + e + 1 - (k + 1) = e by omega, ← hm]
  ring

theorem deriv_alg {R : Type*} [CommRing R] (D : ℕ) (hD : 2 ≤ D) (g0 g1 m cd : R)
    (hm : g1 * m = g0) (a : Fin (D + 1) → R) (hcd : a (Fin.last D) = cd) :
    g1 ^ (D - 1) * ((D : R) * (cd * m) ^ (D - 1) +
      ∑ i : Fin (D + 1), (if (i : ℕ) <
          D then a i * cd ^ (D - 1 - i) * ((i : ℕ) * (cd * m) ^ ((i : ℕ) - 1))
        else 0)) =
      cd ^ (D - 2) * ∑ i : Fin (D + 1), ((i : ℕ) : R) * a i * g0 ^ ((i : ℕ) - 1) * g1 ^
          (D - i) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i : Fin (D + 1) =>
    ((i : ℕ) : R) * a i * g0 ^ ((i : ℕ) - 1) * g1 ^ (D - i))]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false, add_zero]
  rw [hcd]
  have hS : ∑ i : Fin D, g1 ^ (D - 1) * (a i.castSucc * cd ^ (D - 1 - (i : ℕ)) *
        (((i : ℕ) : R) * (cd * m) ^ ((i : ℕ) - 1))) =
      ∑ i : Fin D, cd ^ (D - 2) * (((i : ℕ) : R) * a i.castSucc * g0 ^ ((i : ℕ) - 1) *
        g1 ^ (D - (i : ℕ))) :=
    Finset.sum_congr rfl fun i _ => term_alg D i i.is_lt g0 g1 m cd (a i.castSucc) hm
  have hL : g1 ^ (D - 1) * ((D : R) * (cd * m) ^ (D - 1)) =
      cd ^ (D - 2) * ((D : R) * cd * g0 ^ (D - 1) * g1 ^ (D - D)) := by
    obtain ⟨e, rfl⟩ : ∃ e, D = e + 2 := ⟨D - 2, by omega⟩
    have h1 : e + 2 - 1 = e + 1 := by omega
    have h2 : e + 2 - 2 = e := by omega
    rw [h1, h2, Nat.sub_self, ← hm]
    ring
  rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, hS, hL]
  ring

namespace PolyCtx

variable (C : PolyCtx)

theorem coeff_add (c δ : C.Vec) (k : Fin (C.d + 1)) : C.coeff (c + δ) k =
    C.coeff c k + 3 * δ k := by
  unfold coeff; simp only [Pi.add_apply]; ring

theorem eval_deriv_ftil (c : C.Vec) (x : ℤ) :
    (derivative (C.ftil c)).eval x = (C.d : ℤ) * x ^ (C.d - 1) +
      ∑ i : Fin (C.d + 1), if (i : ℕ) < C.d then
        C.coeff c i * C.cd c ^ (C.d - 1 - i) * ((i : ℕ) * x ^ ((i : ℕ) - 1)) else 0 := by
  unfold ftil cd
  rw [derivative_add, derivative_X_pow]
  simp only [eval_add, eval_mul, eval_pow, eval_X]
  congr 1
  · simp
  · rw [derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [derivative_C_mul_X_pow]; simp only [eval_mul, eval_C, eval_pow, eval_X]; push_cast; ring
    · simp


/-- `∂f_{c̃}/∂X (g₀, g₁)`. -/
def Dg (c : C.Vec) : ℤ :=
  ∑ i : Fin (C.d + 1), ((i : ℕ) : ℤ) * C.coeff c i * (C.g₀ : ℤ) ^ ((i : ℕ) - 1) *
    (C.g₁ : ℤ) ^ (C.d - i)

theorem deriv_cong (p : ℕ) (hm : (C.g₁ : ZMod p) * (C.mN : ZMod p) = C.g₀) (hd : 2 ≤ C.d)
    (c : C.Vec) :
    (((C.g₁ : ℤ) ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN) : ℤ) : ZMod p) =
      ((C.cd c : ℤ) : ZMod p) ^ (C.d - 2) * ((C.Dg c : ℤ) : ZMod p) := by
  rw [eval_deriv_ftil]
  have := deriv_alg C.d hd (C.g₀ : ZMod p) (C.g₁) (C.mN) ((C.cd c : ℤ) : ZMod p) hm
    (fun i => (C.coeff c i : ZMod p)) (by simp [cd])
  push_cast [Dg]
  exact this

theorem mN_mul (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) :
    (C.g₁ : ZMod C.N) * (C.mN : ZMod C.N) = C.g₀ := by
  haveI : NeZero C.N := ⟨hN⟩
  unfold mN
  rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (C.g₁ : ZMod C.N) (C.g₀ : ZMod C.N), mul_assoc,
    ZMod.coe_mul_inv_eq_one _ hcop, mul_one]

theorem mN_mul_dvd (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) (p : ℕ) (hp : p ∣ C.N) :
    (C.g₁ : ZMod p) * (C.mN : ZMod p) = C.g₀ := by
  have := congrArg (ZMod.castHom hp (ZMod p)) (C.mN_mul hN hcop)
  simpa [map_mul, map_natCast] using this

/-- `g₁ eᵢ − g₀ eⱼ`. -/
def vecSh (i j : Fin (C.d + 1)) : C.Vec := Pi.single i (C.g₁ : ℤ) + Pi.single j (-(C.g₀ : ℤ))

theorem vecSh_apply {i j : Fin (C.d + 1)} (hij : i ≠ j) (k : Fin (C.d + 1)) :
    C.vecSh i j k = if k = i then (C.g₁ : ℤ) else if k = j then -(C.g₀ : ℤ) else 0 := by
  unfold vecSh
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases h1 : k = i
  · subst h1; simp [hij]
  · by_cases h2 : k = j
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem latHom_single (i : Fin (C.d + 1)) (a : ℤ) :
    C.latHom (Pi.single i a) = (a : ZMod C.N) * (C.mN : ZMod C.N) ^ (i : ℕ) := by
  unfold latHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem latHom_vecSh (i j : Fin (C.d + 1)) :
    C.latHom (C.vecSh i j) = (C.g₁ : ZMod C.N) * (C.mN : ZMod C.N) ^ (i : ℕ) -
      (C.g₀ : ZMod C.N) * (C.mN : ZMod C.N) ^ (j : ℕ) := by
  unfold vecSh
  rw [map_add, C.latHom_single, C.latHom_single]
  push_cast; ring

theorem linf_vecSh_le {i j : Fin (C.d + 1)} (hij : i ≠ j) (h0 : C.g₀ ≤ 2 * C.P.G)
    (h1 : C.g₁ ≤ 2 * C.P.G) : C.linf (C.vecSh i j) ≤ 2 * C.P.G := by
  rw [linf_le_iff]
  intro k
  rw [C.vecSh_apply hij]
  split_ifs <;> simp <;> omega

theorem cd_add (c δ : C.Vec) : C.cd (c + δ) = C.cd c + 3 * δ (Fin.last _) := by
  unfold cd; rw [C.coeff_add]

end PolyCtx


namespace PolyCtx

variable (C : PolyCtx)

theorem Dg_shift (hd : 2 ≤ C.d) (c : C.Vec) (u : ℤ) :
    C.Dg (c + u • C.vecSh ⟨1, by omega⟩ ⟨0, by omega⟩) = C.Dg c + 3 * u * (C.g₁ : ℤ) ^ C.d := by
  have hij : (⟨1, by omega⟩ : Fin (C.d + 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  unfold Dg
  simp only [C.coeff_add]
  have h2 : ∑ k : Fin (C.d + 1), ((k : ℕ) : ℤ) *
      (3 * (u • C.vecSh ⟨1, by omega⟩ ⟨0, by omega⟩) k) * (C.g₀ : ℤ) ^ ((k : ℕ) - 1) *
        (C.g₁ : ℤ) ^ (C.d - k) = 3 * u * (C.g₁ : ℤ) ^ C.d := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (C.d + 1))]
    · simp only [Pi.smul_apply, smul_eq_mul, C.vecSh_apply hij, if_true]
      have : (C.g₁ : ℤ) ^ C.d = (C.g₁ : ℤ) * (C.g₁ : ℤ) ^ (C.d - 1) := by
        obtain ⟨e, he⟩ : ∃ e, C.d = e + 1 := ⟨C.d - 1, by omega⟩
        rw [he, Nat.add_sub_cancel, pow_succ']
      rw [this]; simp; ring
    · intro k _ hk
      by_cases k0 : k = ⟨0, by omega⟩
      · subst k0; simp
      · simp only [Pi.smul_apply, smul_eq_mul, C.vecSh_apply hij, hk, k0, if_false]; simp
    · simp
  rw [← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem f_shift (hd : 2 ≤ C.d) (c : C.Vec) (u a b : ℤ) :
    C.f (c + u • C.vecSh ⟨1, by omega⟩ ⟨0, by omega⟩) a b =
      C.f c a b + 3 * u * (b ^ (C.d - 1) * (a * C.g₁ - b * C.g₀)) := by
  have hij : (⟨1, by omega⟩ : Fin (C.d + 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  unfold f
  simp only [C.coeff_add]
  have h2 : ∑ k : Fin (C.d + 1), 3 * (u • C.vecSh ⟨1, by omega⟩ ⟨0, by omega⟩) k * a ^ (k : ℕ) *
      b ^ (C.d - k) = 3 * u * (b ^ (C.d - 1) * (a * C.g₁ - b * C.g₀)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (C.d + 1))),
      ← Finset.add_sum_erase _ _ (show (⟨0, by omega⟩ : Fin (C.d + 1)) ∈
        Finset.univ.erase ⟨1, by omega⟩ by simp [Fin.ext_iff])]
    rw [Finset.sum_eq_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, C.vecSh_apply hij, if_true]
      simp [Fin.ext_iff]
      have : b ^ C.d = b * b ^ (C.d - 1) := by
        obtain ⟨e, he⟩ : ∃ e, C.d = e + 1 := ⟨C.d - 1, by omega⟩
        rw [he, Nat.add_sub_cancel, pow_succ']
      rw [this]; ring
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have h1 : k ≠ ⟨1, by omega⟩ := hk.2
      have h0 : k ≠ ⟨0, by omega⟩ := hk.1
      simp only [Pi.smul_apply, smul_eq_mul, C.vecSh_apply hij, h1, h0, if_false]; simp
  rw [← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end PolyCtx


/-! ### The two coefficient steps -/

theorem shift_basic : EvParams fun P => 2 ≤ P.d ∧ P.N ≠ 0 ∧ 2 ^ 100 ≤ P.B := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  refine ⟨?_, by have := hP.four_le_N; omega, Params.B_ge hP hL⟩
  have h1 := (Params.d_near hP hL).1
  have hU := hL.U
  have : (2 : ℝ) ≤ P.d := by linarith
  exact_mod_cast this

theorem not_dvd_mul_int {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := fun h =>
  ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h).elim ha hb

theorem not_dvd_pow_int {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    ¬ (p : ℤ) ∣ a ^ n := fun h => ha ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h)

theorem not_dvd_three {p B : ℕ} (hB : 2 ^ 100 ≤ B) (hp : B < p) : ¬ (p : ℤ) ∣ 3 := by
  intro h
  have : p ∣ 3 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) this
  have : (3 : ℕ) < 2 ^ 100 := by norm_num
  omega

namespace PolyCtx

variable (C : PolyCtx)

theorem g_facts (hH : C.Hyp) :
    C.P.G ≤ C.g₀ ∧ C.g₀ ≤ 2 * C.P.G ∧ C.P.G ≤ C.g₁ ∧ C.g₁ ≤ 2 * C.P.G ∧
      Nat.Coprime C.g₁ C.N := by
  obtain ⟨-, h0, h0', h1, h1', -, hc⟩ := hH.1
  exact ⟨h0, h0', h1, h1', (Nat.coprime_mul_iff_left.1 hc).2⟩

end PolyCtx

theorem shiftSteps_lead : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ p : ℕ, p.Prime → P.B < p → ¬ p ∣ C.g₀ * C.g₁ →
      C.P0 C.LNBt (C.Bt.filter fun c => (p : ℤ) ∣ C.cd c) ≤ 3 * L13 P.N (-5) := by
  refine (shift_prob.and shift_basic).mono fun P _ ⟨hsp, hd2, hN0, hB⟩ => ?_
  intro C hCP hHyp hg p hp hBp hpg
  subst hCP
  obtain ⟨-, hg0, -, hg1, hcop⟩ := C.g_facts hHyp
  have hCN : C.N ≠ 0 := hN0
  have hd2' : 2 ≤ C.d := hd2
  let i : Fin (C.d + 1) := Fin.last C.d
  let j : Fin (C.d + 1) := ⟨C.d - 1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp only [i, j, Fin.val_last] at this
    omega
  have hg1p : ¬ (p : ℤ) ∣ (C.g₁ : ℤ) := by
    intro h
    exact hpg (Dvd.dvd.mul_left (by exact_mod_cast h) _)
  have hk : ¬ (p : ℤ) ∣ 3 * (C.g₁ : ℤ) := not_dvd_mul_int hp (not_dvd_three hB hBp) hg1p
  refine hsp C rfl hHyp (C.vecSh i j) (fun c => (p : ℤ) ∣ C.cd c) p ?_
    (C.linf_vecSh_le hij (by omega) (by omega)) hBp ?_
  · rw [C.latHom_vecSh, ← C.mN_mul hCN hcop]
    obtain ⟨e, he⟩ : ∃ e, C.d = e + 1 := ⟨C.d - 1, by omega⟩
    have h1 : (i : ℕ) = e + 1 := by simp [i, he]
    have h2 : (j : ℕ) = e := by simp [j, he]
    rw [h1, h2]; ring
  · intro c
    have e : ∀ u : ℤ, C.cd (c + u • C.vecSh i j) = C.cd c + 3 * (C.g₁ : ℤ) * u := by
      intro u
      rw [C.cd_add]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [C.vecSh_apply hij]
      simp only [i, if_true]
      ring
    have hfe : ∀ u ∈ Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0,
        ((p : ℤ) ∣ C.cd (c + u • C.vecSh i j)) ↔ (p : ℤ) ∣ C.cd c + (3 * (C.g₁ : ℤ)) * u := by
      intro u _; rw [e]
    have := card_dvd_le p hp (3 * (C.g₁ : ℤ)) (C.cd c) hk C.P.shiftU0
    rw [Finset.filter_congr hfe]
    exact this

theorem shiftSteps_deriv : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ p : ℕ, p.Prime → p ∣ P.N →
      C.P0 C.LNBt (C.Bt.filter fun c => ¬ (p : ℤ) ∣ C.cd c ∧
          (p : ℤ) ∣ C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN)) ≤
        3 * L13 P.N (-5) := by
  refine (shift_prob.and shift_basic).mono fun P _ ⟨hsp, hd2, hN0, hB⟩ => ?_
  intro C hCP hHyp hg p hp hpN
  subst hCP
  obtain ⟨-, hg0, -, hg1, hcop⟩ := C.g_facts hHyp
  have hCN : C.N ≠ 0 := hN0
  have hd2' : 2 ≤ C.d := hd2
  have hBp : C.P.B < p := hHyp.1.1 p hp hpN
  have hpg : ¬ p ∣ C.g₁ := by
    intro h
    have h1 : p ∣ Nat.gcd (C.g₀ * C.g₁) (3 * C.N) :=
      Nat.dvd_gcd (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_left hpN _)
    rw [(Finset.mem_filter.1 hg).2.2.gcd_eq_one] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hg1p : ¬ (p : ℤ) ∣ (C.g₁ : ℤ) := by exact_mod_cast hpg
  have hk : ¬ (p : ℤ) ∣ 3 * (C.g₁ : ℤ) ^ C.d :=
    not_dvd_mul_int hp (not_dvd_three hB hBp) (not_dvd_pow_int hp hg1p _)
  let i1 : Fin (C.d + 1) := ⟨1, by omega⟩
  let i0 : Fin (C.d + 1) := ⟨0, by omega⟩
  have hij : i1 ≠ i0 := by simp [i1, i0, Fin.ext_iff]
  have hm := C.mN_mul_dvd hCN hcop p hpN
  have := Fact.mk hp
  refine hsp C rfl hHyp (C.vecSh i1 i0) _ p ?_
    (C.linf_vecSh_le hij (by omega) (by omega)) hBp ?_
  · rw [C.latHom_vecSh, ← C.mN_mul hCN hcop]
    simp [i1, i0]
  · intro c
    have hsub : ((Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0).filter fun u =>
          ¬ (p : ℤ) ∣ C.cd (c + u • C.vecSh i1 i0) ∧ (p : ℤ) ∣ C.g₁ ^ (C.d - 1) *
            (derivative (C.ftil (c + u • C.vecSh i1 i0))).eval
              (C.cd (c + u • C.vecSh i1 i0) * C.mN)) ⊆
        (Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0).filter fun u =>
          (p : ℤ) ∣ C.Dg c + (3 * (C.g₁ : ℤ) ^ C.d) * u := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      obtain ⟨hn, hd⟩ := hu.2
      set c' := c + u • C.vecSh i1 i0 with hc'
      have hcd : C.cd c' = C.cd c := by
        rw [hc', C.cd_add]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [C.vecSh_apply hij]
        have h1 : (Fin.last C.d) ≠ i1 := by simp [i1, Fin.ext_iff]; omega
        have h0 : (Fin.last C.d) ≠ i0 := by simp [i0, Fin.ext_iff]; omega
        simp [h1, h0]
      have hDg : C.Dg c' = C.Dg c + 3 * u * (C.g₁ : ℤ) ^ C.d := C.Dg_shift hd2 c u
      have h1 := C.deriv_cong p hm hd2 c'
      have h2 : (((C.g₁ : ℤ) ^ (C.d - 1) *
          (derivative (C.ftil c')).eval (C.cd c' * C.mN) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
      rw [h1] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exfalso
        have : ((C.cd c' : ℤ) : ZMod p) = 0 := by
          by_contra hx; exact pow_ne_zero _ hx h3
        exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this)
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h3
        rw [hDg] at this
        convert this using 1; ring
    have := card_dvd_le p hp (3 * (C.g₁ : ℤ) ^ C.d) (C.Dg c) hk C.P.shiftU0
    have h2 := Finset.card_le_card hsub
    have h3 : (((Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0).filter fun u =>
          ¬ (p : ℤ) ∣ C.cd (c + u • C.vecSh i1 i0) ∧ (p : ℤ) ∣ C.g₁ ^ (C.d - 1) *
            (derivative (C.ftil (c + u • C.vecSh i1 i0))).eval
              (C.cd (c + u • C.vecSh i1 i0) * C.mN)).card : ℝ) ≤
        ((Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0).filter fun u =>
          (p : ℤ) ∣ C.Dg c + (3 * (C.g₁ : ℤ) ^ C.d) * u).card := by exact_mod_cast h2
    exact h3.trans this

end IntegerFactorization
