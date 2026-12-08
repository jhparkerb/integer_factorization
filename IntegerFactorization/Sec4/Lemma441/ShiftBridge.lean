module

public import IntegerFactorization.Sec4.Lemma441.ApData

@[expose] public section

/-!
# Lemma 4.4(1), part 5: one-parameter shift and the box average to P0 expectations.

The tail of the file covers the close-pair and `E_sk` algebra: `E2_mem_Icc01`,
`L13_neg_five_le_hundredth`, the pure-algebra lemmas `close_prod_alg`, `close_lap_alg`,
`esk_lap_alg_add`, `close_asm_alg` (the `P₀` bound, its Lap transfer, and the mixture assembly),
and `tn_good` (tuned parameters at an algebraic node satisfy Lemma 2.8(4)).
-/

namespace IntegerFactorization

open Real

/-! #### The one-parameter shift of `exists_Z0_q_dvd_Z0c_le` (PDF pp. 36–37)

The shift is `m · v₀`, where `F_{v₀}(X, Y) = P_anc(X, Y) (−Y)^{n+1}` (`n + 1 = d − r`): it vanishes
at the ancestors, so it preserves `U_O`, and a multiple `q v₀` (or `v₀` itself when
`q ∣ P_anc(r_q, 1)`) preserves `U_S`. -/

/-- `P_anc(a, b) = ∏_t (b*_t a − a*_t b)`. -/
def NodeData.Panc (D : NodeData) (a b : ℤ) : ℤ :=
  ∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)

/-- A count of an arithmetic progression modulo a prime: `#{m ∈ [−W, W] : q ∣ z + mK} ≤ 2W/q + 1`
when `q ∤ K`. -/
theorem count_dvd_le {q : ℕ} (hq : q.Prime) {K : ℤ} (hK : ¬ (q : ℤ) ∣ K) (z : ℤ) (W : ℕ) :
    ((((Finset.Icc (-(W : ℤ)) W).filter fun m => (q : ℤ) ∣ z + m * K).card : ℕ) : ℝ) ≤
      2 * (W : ℝ) / q + 1 := by
  classical
  set S := (Finset.Icc (-(W : ℤ)) W).filter fun m => (q : ℤ) ∣ z + m * K with hS
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set m₀ := S.min' hne with hm₀def
  have hm₀ : m₀ ∈ S := S.min'_mem hne
  have hsub : S ⊆ (Finset.range (2 * W / q + 1)).image (fun k : ℕ => m₀ + (q : ℤ) * (k : ℤ)) := by
    intro m hm
    have hle : m₀ ≤ m := S.min'_le m hm
    obtain ⟨hmI, hmd⟩ := Finset.mem_filter.1 hm
    obtain ⟨hm0I, hm0d⟩ := Finset.mem_filter.1 hm₀
    have hd : (q : ℤ) ∣ (m - m₀) * K := by
      have : (m - m₀) * K = (z + m * K) - (z + m₀ * K) := by ring
      rw [this]; exact dvd_sub hmd hm0d
    have hd2 : (q : ℤ) ∣ m - m₀ := (hpq.dvd_or_dvd hd).resolve_right hK
    obtain ⟨k, hk⟩ := hd2
    have hk0 : 0 ≤ k := by
      by_contra h
      push Not at h
      nlinarith
    rw [Finset.mem_Icc] at hmI hm0I
    have hqk : (q : ℤ) * k ≤ 2 * W := by linarith [hmI.2, hm0I.1]
    refine Finset.mem_image.2 ⟨k.toNat, Finset.mem_range.2 ?_, ?_⟩
    · have h1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      have h2 : k.toNat * q ≤ 2 * W := by
        have : ((k.toNat * q : ℕ) : ℤ) ≤ ((2 * W : ℕ) : ℤ) := by
          push_cast; rw [h1]; linarith
        exact_mod_cast this
      have := (Nat.le_div_iff_mul_le hq.pos).2 h2
      omega
    · rw [Int.toNat_of_nonneg hk0]; linarith
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have h1 : ((2 * W / q : ℕ) : ℝ) ≤ ((2 * W : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
  have h2 : ((S.card : ℕ) : ℝ) ≤ ((2 * W / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at h1 h2 ⊢
  linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- The base vector `v₀`: the coefficients of `P_anc(X, 1)(−1)^{n+1}`, i.e. `boxδ` for the
"partner" `(1, 0)` and `x = e₀`. -/
noncomputable def v0 (D : NodeData) : C.Vec :=
  C.boxδ D (1, 0) (C.boxN D) (Pi.single 0 1)

theorem Fhom_smul (m : ℤ) (δ : C.Vec) (a b : ℤ) : C.Fhom (m • δ) a b = m * C.Fhom δ a b := by
  unfold Fhom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Fhom_v0 (D : NodeData) (hn : C.d = D.r + 1 + C.boxN D) (m a b : ℤ) (hb : b ≠ 0) :
    C.Fhom (m • C.v0 D) a b = m * (D.Panc a b * (-b) ^ (C.boxN D + 1)) := by
  rw [C.Fhom_smul, v0, C.Fhom_boxδ D (1, 0) (C.boxN D) hn _ a b hb]
  have key : ∑ k : Fin (C.boxN D + 1), (Pi.single 0 1 : Fin (C.boxN D + 1) → ℤ) k *
      (a ^ (k : ℕ) * (-b) ^ (C.boxN D - (k : ℕ))) = (-b) ^ C.boxN D := by
    rw [Fintype.sum_eq_single 0 (fun k hk => by rw [Pi.single_eq_of_ne hk, zero_mul])]
    simp
  rw [key]
  simp only [NodeData.Panc, zero_mul, one_mul, zero_sub]
  ring

theorem linf_smul_v0 (D : NodeData) (m : ℤ) :
    C.linf (m • C.v0 D) ≤ m.natAbs * D.GL1 (1, 0) C.d := by
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  have hx : ∀ k, |(Pi.single 0 1 : Fin (C.boxN D + 1) → ℤ) k| ≤ ((1 : ℕ) : ℤ) := by
    intro k
    rw [Pi.single_apply]
    split_ifs <;> simp
  have h := bx_GH_abs_le D (1, 0) (C.boxN D) 1 C.d (Pi.single 0 1) hx (i : ℕ)
    (Nat.lt_succ_iff.1 i.2)
  have h2 : (((C.v0 D i).natAbs : ℕ) : ℤ) ≤ ((D.GL1 (1, 0) C.d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    have : C.v0 D i = (D.Ghat (1, 0) * NodeData.Hhat (C.boxN D) (Pi.single 0 1)).coeff (i : ℕ) :=
      rfl
    rw [this]
    simpa using h
  have h3 : (C.v0 D i).natAbs ≤ D.GL1 (1, 0) C.d := by exact_mod_cast h2
  simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ h3

/-- Membership of `m v₀` in `L_s`. -/
theorem smul_v0_mem (D : NodeData) (hn : C.d = D.r + 1 + C.boxN D)
    (hanc : ∀ t, (D.astar t).2 ≠ 0) {s : Bool} (m : ℤ)
    (hS : s = true → (D.q : ℤ) ∣ m * D.Panc D.rq 1) : m • C.v0 D ∈ C.Ls D s := by
  refine (C.mem_Ls).2 ⟨fun t => ?_, fun hs => ?_⟩
  · rw [C.Fhom_v0 D hn m _ _ (hanc t)]
    have : D.Panc (D.astar t).1 (D.astar t).2 = 0 := by
      unfold NodeData.Panc
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
    rw [this]; ring
  · rw [C.Fhom_v0 D hn m _ _ one_ne_zero]
    have h := hS hs
    have : m * (D.Panc (D.rq : ℤ) 1 * (-1) ^ (C.boxN D + 1)) =
        (m * D.Panc D.rq 1) * (-1) ^ (C.boxN D + 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h _

theorem Z0c_shift_S (D : NodeData) (w : ℤ × ℤ) (c δ : C.Vec) (K : ℤ) (hq0 : (D.q : ℤ) ≠ 0)
    (hF : (D.q : ℤ) * K = 3 * C.Fhom δ w.1 w.2) (hc : (D.q : ℤ) ∣ C.f c w.1 w.2) :
    C.Z0c D w true (c + δ) = C.Z0c D w true c + K := by
  unfold Z0c
  rw [ite_eq_left rfl, ite_eq_left rfl]
  obtain ⟨z, hz⟩ := hc
  rw [C.bx_f_add, ← hF, hz, ← mul_add, Int.mul_ediv_cancel_left _ hq0,
    Int.mul_ediv_cancel_left _ hq0]

theorem Z0c_shift_O (D : NodeData) (w : ℤ × ℤ) (c δ : C.Vec) (K : ℤ)
    (hF : K = 3 * C.Fhom δ w.1 w.2) :
    C.Z0c D w false (c + δ) = C.Z0c D w false c + K := by
  unfold Z0c
  rw [ite_eq_right (by simp), ite_eq_right (by simp), C.bx_f_add, hF]

/-- `W₀′ = ⌊e^{−32(ln ln N)²} W / ((d+1) Λ₀ q (1 + ‖P_anc‖₁))⌋`. -/
noncomputable def badW0 (D : NodeData) : ℕ :=
  ⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
    (((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ)))⌋₊

theorem not_dvd_three (hP : C.P.Spec) (hL : LargeN C.P.N) {q : ℕ} (hBq : C.P.B < q) :
    ¬ q ∣ 3 := by
  intro h
  have h1 := Nat.le_of_dvd (by norm_num) h
  have h2 := Params.B_ge hP hL
  have h4 : (4 : ℕ) ≤ 2 ^ 100 := by norm_num
  omega

end PolyCtx

/-- **Arithmetic of the one-parameter shift** (PDF p. 36): `W₀′ ≥ L_N(2/3, 6.8)`, so
`1/(2W₀′+1)`, `1/q ≤ L_N(1/3,−5)/2`, `ε_lip ≤ 1/16`; and `E_q < q` (Lemma 2.8). -/
theorem badW0_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A →
      1 ≤ C.badW0 D ∧ 2 ≤ L13 P.N (-5) * (2 * (C.badW0 D : ℝ) + 1) ∧
      2 ≤ L13 P.N (-5) * (D.q : ℝ) ∧
      ((P.d : ℝ) + 1) * P.Λ0 * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) / P.W ≤ 1 / 16 ∧
      8 * (D.q * C.badW0 D * D.GL1 (1, 0) C.d) ≤ P.W ∧ (P.Efun D.q : ℤ) < D.q := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, -⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  have hW := Params.W_ge hP hL
  obtain ⟨hBl, -, hB0⟩ := Params.B_log hP hL
  have hEle := Params.E_le hP hL hBq1 hqQ
  have hΛh := abs_le.1 hP.Λ13h_near
  have hU := hL.U
  have hl := hL.lam
  have hll : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hL.lamloglog
  have hll0 : (105 : ℝ) ≤ C.P.llN := hL.loglog
  set Lb := Lambda23 (C.P.N : ℝ) with hLbdef
  set Lm := Lambda13 (C.P.N : ℝ) with hLmdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hLmLb : 10 ^ 6 * Lm ≤ Lb := by rw [e2]; nlinarith
  have hLb0 : 0 ≤ Lb := by linarith
  have hll32 : 32 * C.P.llN ^ 2 ≤ 0.001 * Lb := by
    have : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith
    nlinarith
  -- `1 + ‖P_anc‖₁`
  have hbox := (C.ev_anc_facts hP hL hNH').2.2
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hGL := D.GL1_le (1, 0) C.d (by omega)
  have h10 : (|((1, 0) : ℤ × ℤ).2| + |((1, 0) : ℤ × ℤ).1|) = 1 := by norm_num
  rw [h10, mul_one] at hGL
  have hprodZ : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) ≤
      ∏ t : Fin D.r, 2 * (D.astar t).1 :=
    Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 0) (by norm_num) (fun i => i.elim0)
    (fun i => i.elim0)
  have hheq : (∏ s : Fin (D.r + 0), 2 * (Fin.append D.astar (fun i : Fin 0 => i.elim0) s).1 : ℤ) =
      ∏ t : Fin D.r, 2 * (D.astar t).1 := by
    rw [Fin.prod_univ_add]
    simp
  rw [hheq] at hprodev
  have hGLint : ((D.GL1 (1, 0) C.d : ℕ) : ℤ) ≤ 1 + ∏ t : Fin D.r, 2 * (D.astar t).1 := by
    linarith
  have hGLr : (D.GL1 (1, 0) C.d : ℝ) ≤ 1 + L23 C.P.N 0.75 := by
    have h1 : (((D.GL1 (1, 0) C.d : ℕ) : ℤ) : ℝ) ≤
        1 + (((∏ t : Fin D.r, 2 * (D.astar t).1 : ℤ)) : ℝ) := by
      exact_mod_cast hGLint
    have h2 : (((D.GL1 (1, 0) C.d : ℕ) : ℤ) : ℝ) = ((D.GL1 (1, 0) C.d : ℕ) : ℝ) := by simp
    linarith
  have hexp1 : (1 : ℝ) ≤ exp (0.75 * Lb) := one_le_exp (by linarith)
  have hG2 : (D.GL1 (1, 0) C.d : ℝ) ≤ 2 * exp (0.75 * Lb) := by
    have : L23 C.P.N 0.75 = exp (0.75 * Lb) := rfl
    linarith
  have hG1 : (1 : ℝ) ≤ (D.GL1 (1, 0) C.d : ℝ) := by
    have : 1 ≤ D.GL1 (1, 0) C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  -- `Λ₀`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith [hΛh.1]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith
    exact_mod_cast this
  have hΛ0le : (C.P.Λ0 : ℝ) ≤ 33 * Lm := by
    have h0q : (0 : ℚ) ≤ 32 * C.P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((C.P.Λ13h : ℚ) : ℝ) := by linarith [hΛh.1]
      have h4 : (0 : ℚ) ≤ C.P.Λ13h := by exact_mod_cast h3
      linarith
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (C.P.Λ0 : ℝ) ≤ 32 * ((C.P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith [hΛh.2]
  -- `q`
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqp.one_lt.le
  have hqle : (D.q : ℝ) ≤ exp (0.3344 * Lb) := by
    have hlq : log (D.q : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
    calc (D.q : ℝ) = exp (log (D.q : ℝ)) := (exp_log hq0).symm
      _ ≤ exp (0.3344 * Lb) := exp_le_exp.2 (by linarith)
  have hBq : (C.P.B : ℝ) < D.q := by exact_mod_cast hBq1
  have hBge : exp (18 * Lm - 20) ≤ (C.P.B : ℝ) := by
    calc exp (18 * Lm - 20) ≤ exp (log (C.P.B : ℝ)) := exp_le_exp.2 hBl
      _ = _ := exp_log hB0
  -- the denominator
  set den := ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ)) with hden
  have hden0 : 0 < den := by
    rw [hden]
    exact mul_pos (mul_pos (by positivity) (by linarith)) (mul_pos hq0 (by linarith))
  have h66 : 66 * Lb ≤ exp (0.01 * Lb) := by
    have := mul_le_exp_aux (A := 6600) (t := 0.01 * Lb) (by norm_num) (by linarith)
    linarith
  have hdenle : den ≤ exp (1.1 * Lb) := by
    have h1 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 33 * Lb := by
      have e : ((C.P.d : ℝ) + 1) ≤ U := by linarith
      calc ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ U * (33 * Lm) :=
            mul_le_mul e hΛ0le (by positivity) (by linarith)
        _ = 33 * Lb := by rw [e2]; ring
    have h2 : (D.q : ℝ) * (D.GL1 (1, 0) C.d : ℝ) ≤ exp (0.3344 * Lb) * (2 * exp (0.75 * Lb)) :=
      mul_le_mul hqle hG2 (by linarith) (exp_pos _).le
    calc den ≤ (33 * Lb) * (exp (0.3344 * Lb) * (2 * exp (0.75 * Lb))) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = (66 * Lb) * (exp (0.3344 * Lb) * exp (0.75 * Lb)) := by ring
      _ ≤ exp (0.01 * Lb) * (exp (0.3344 * Lb) * exp (0.75 * Lb)) :=
          mul_le_mul_of_nonneg_right h66 (by positivity)
      _ = exp (1.0944 * Lb) := by rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ exp (1.1 * Lb) := exp_le_exp.2 (by linarith)
  have hnumge : exp (7.994 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have hs : exp (-0.001 * Lb) ≤ exp (-32 * C.P.llN ^ 2) := exp_le_exp.2 (by linarith)
    calc exp (7.994 * Lb) = exp (-0.001 * Lb) * exp (7.995 * Lb) := by
          rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hs hW (exp_pos _).le (exp_pos _).le
  have hx : exp (6.894 * Lb) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den := by
    rw [le_div_iff₀ hden0]
    calc exp (6.894 * Lb) * den ≤ exp (6.894 * Lb) * exp (1.1 * Lb) :=
          mul_le_mul_of_nonneg_left hdenle (exp_pos _).le
      _ = exp (7.994 * Lb) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := hnumge
  have hW0 : exp (6.8 * Lb) ≤ (C.badW0 D : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den)
    have h2 : exp (6.8 * Lb) + 1 ≤ exp (6.894 * Lb) := by
      have e1 : exp (6.894 * Lb) = exp (6.8 * Lb) * exp (0.094 * Lb) := by
        rw [← exp_add]; congr 1; ring
      have e2' : 2 ≤ exp (0.094 * Lb) := by
        have := add_one_le_exp (0.094 * Lb); linarith
      have e3 : 1 ≤ exp (6.8 * Lb) := one_le_exp (by linarith)
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2' (exp_pos (6.8 * Lb)).le
      linarith only [this, e3]
    have : (C.badW0 D : ℝ) = (⌊exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den⌋₊ : ℕ) := rfl
    rw [this]
    linarith
  have hfl : (C.badW0 D : ℝ) * den ≤ exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.badW0 D : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) / den :=
      Nat.floor_le (div_nonneg (by positivity) hden0.le)
    rwa [le_div_iff₀ hden0] at h1
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have h16 : exp (-32 * C.P.llN ^ 2) ≤ 1 / 16 := by
    have h1 := add_one_le_exp (32 * C.P.llN ^ 2)
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add]; simp
    have h3 : (16 : ℝ) ≤ exp (32 * C.P.llN ^ 2) := by nlinarith only [h1, hll0]
    have h4 := exp_pos (-32 * C.P.llN ^ 2)
    nlinarith only [h2, h3, h4, mul_nonneg (sub_nonneg.2 h3) h4.le]
  have hcast : ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) =
      (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) := by push_cast; ring
  have hprod : ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) =
      (C.badW0 D : ℝ) * den := by rw [hcast, hden]; ring
  have hexpLm : exp (-5 * Lm) * exp (6.8 * Lb) ≥ 1 := by
    rw [← exp_add]; exact one_le_exp (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ C.badW0 D := le_trans (one_le_exp (by linarith)) hW0
    exact_mod_cast this
  · have hL5 : L13 C.P.N (-5) = exp (-5 * Lm) := rfl
    rw [hL5]
    have := mul_le_mul_of_nonneg_left hW0 (exp_pos (-5 * Lm)).le
    nlinarith only [this, hexpLm, exp_pos (-5 * Lm)]
  · have hL5 : L13 C.P.N (-5) = exp (-5 * Lm) := rfl
    rw [hL5]
    have h1 : exp (18 * Lm - 20) ≤ (D.q : ℝ) := le_trans hBge hBq.le
    have h2 : exp (-5 * Lm) * exp (18 * Lm - 20) = exp (13 * Lm - 20) := by
      rw [← exp_add]; congr 1; ring
    have h3 : 2 ≤ exp (13 * Lm - 20) := by
      have := add_one_le_exp (13 * Lm - 20); linarith
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-5 * Lm)).le
    linarith
  · rw [hprod, div_le_iff₀ hWpos]
    nlinarith only [hfl, mul_le_mul_of_nonneg_right h16 hWpos.le]
  · have h1 : (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) ≤ (C.badW0 D : ℝ) * den := by
      have hd1' : (1 : ℝ) ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
        have h0d : (0 : ℝ) ≤ C.P.d := by positivity
        nlinarith only [hΛ0one, h0d, mul_nonneg h0d (by linarith only [hΛ0one] : (0 : ℝ) ≤ C.P.Λ0)]
      have h0 : (0 : ℝ) ≤ (D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ) := by positivity
      have : (C.badW0 D : ℝ) * den =
          ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q : ℝ) * (C.badW0 D : ℝ) * (D.GL1 (1, 0) C.d : ℝ)) := by
        rw [hden]; ring
      rw [this]
      nlinarith only [mul_le_mul_of_nonneg_right hd1' h0, h0]
    have h2 : (8 : ℝ) * ((D.q * C.badW0 D * D.GL1 (1, 0) C.d : ℕ) : ℝ) ≤ C.P.W := by
      rw [hcast]
      have : exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) ≤ 1 / 16 * C.P.W :=
        mul_le_mul_of_nonneg_right h16 hWpos.le
      linarith
    exact_mod_cast h2
  · have hL69 : (2 : ℝ) ≤ L13 C.P.N 6.9 := by
      have : L13 C.P.N 6.9 = exp (6.9 * Lm) := rfl
      rw [this]
      have := add_one_le_exp (6.9 * Lm); linarith
    have h1 : (C.P.Efun D.q : ℝ) ≤ D.q / 2 := by
      refine hEle.trans ?_
      exact div_le_div_of_nonneg_left hq0.le (by norm_num) hL69
    have h2 : (C.P.Efun D.q : ℝ) < D.q := by linarith
    exact_mod_cast h2

open Classical in
/-- **`P₀(q² ∣ f(a₁) | U_S)` and `P₀(q ∣ f(a₁) | U_O)` are small** (PDF pp. 36–37): outside a
set `E_q ⊆ A_clean` of size `≤ 1` (the `a` with `q² ∣ Δ_{t₀}(a)`), shifting `f_{c̃}` by
`3 q^{1−s} P_anc(X,Y) w₀ Y^{d−r}` (`|w₀| ≤ W₀′`, preserves `U_s`, `ε_lip ≤ 1/16`), Lemma
4.2(3)(a),(4) give `P₀(q ∣ z₀) ≤ e^{1/16}(B^{-1}·… + L_N(1/3,−5)) ≤ 3 L_N(1/3,−5)`. -/
theorem exists_Z0_q_dvd_Z0c_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A \ Eq, ∀ s : Bool,
      C.Z0 ((C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ≤
        3 * L13 P.N (-5) * C.Z0 (C.sl D s) := by
  classical
  refine (E0_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and (badW0_bounds.and
    box_shift_numeric))).mono ?_
  rintro P hP ⟨hmix, htail, hbp, hL, -, -, -, -, -⟩ C hCP D A hset
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hW1, hWL, hqL, hlipb, h8, hEq⟩ := hbp C rfl D A hset'
  have hpq : Prime (D.q : ℤ) := Nat.prime_iff_prime_int.1 hqp
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hq0' : (0 : ℤ) < D.q := by exact_mod_cast hqp.pos
  have hq3 : ¬ (D.q : ℤ) ∣ 3 := by
    intro h
    exact C.not_dvd_three hP hL hBq (by exact_mod_cast h)
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.1 ≤ C.P.Efun D.q ∧
      4 * w.2 ≤ C.P.Efun D.q ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hB : w ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 h.1).1).1
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB
    have hE1 := C.ev_Efun_pos hP hL hBq hqQ
    exact ⟨by omega, by omega, b2, b4, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  have hbq : ∀ w ∈ A, ¬ (D.q : ℤ) ∣ w.2 := by
    intro w hw h
    obtain ⟨-, hb1, -, hb4, -⟩ := hcoord w hw
    have := Int.le_of_dvd (by omega) h
    omega
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  -- `q ∣ Δ_t(a)` depends only on the lattice
  have hΔq : ∀ w ∈ A, ∀ t, ((D.q : ℤ) ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 ↔
      (D.q : ℤ) ∣ (D.astar t).2 * D.rq - (D.astar t).1) := by
    intro w hw t
    have e : (D.astar t).2 * w.1 - (D.astar t).1 * w.2 =
        (D.astar t).2 * (w.1 - (D.rq : ℤ) * w.2) + w.2 *
            ((D.astar t).2 * D.rq - (D.astar t).1) := by
      ring
    rw [e]
    constructor
    · intro h
      have h2 : (D.q : ℤ) ∣ w.2 * ((D.astar t).2 * D.rq - (D.astar t).1) := by
        have := dvd_sub h (dvd_mul_of_dvd_right (hlatw w hw) ((D.astar t).2))
        simpa using this
      exact (hpq.dvd_or_dvd h2).resolve_left (hbq w hw)
    · intro h
      exact dvd_add (dvd_mul_of_dvd_right (hlatw w hw) _) (dvd_mul_of_dvd_right h _)
  -- at most one ancestor index with `q ∣ Δ_t(a)`
  have huniq : ∀ w ∈ A, ∀ t t' : Fin D.r,
      (D.q : ℤ) ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 →
      (D.q : ℤ) ∣ (D.astar t').2 * w.1 - (D.astar t').1 * w.2 → t = t' := by
    intro w hw t t' h h'
    by_contra hne
    have hg := (hcoord w hw).2.2.2.2
    have d1 : D.q ∣ D.anc.Δ t w := Int.natCast_dvd.1 h
    have d2 : D.q ∣ D.anc.Δ t' w := Int.natCast_dvd.1 h'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnq (D.anc.dvd_Ranc_aux hg hlt hqp d1 d2)
    · exact hnq (D.anc.dvd_Ranc_aux hg hlt hqp d2 d1)
  -- the exceptional set `E_q`
  refine ⟨A.filter fun w => ∃ t : Fin D.r,
      (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2, Finset.filter_subset _ _, ?_, ?_⟩
  · refine Finset.card_le_one.2 fun w hw w' hw' => ?_
    obtain ⟨hwA, t, ht⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', t', ht'⟩ := Finset.mem_filter.1 hw'
    have hq2 : (D.q : ℤ) ∣ (D.q : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
    have h1 : (D.q : ℤ) ∣ (D.astar t).2 * w'.1 - (D.astar t).1 * w'.2 :=
      (hΔq w' hwA' t).2 ((hΔq w hwA t).1 (dvd_trans hq2 ht))
    have htt := huniq w' hwA' t t' h1 (dvd_trans hq2 ht')
    subst htt
    set X := (D.astar t).2 * w.1 - (D.astar t).1 * w.2 with hX
    set X' := (D.astar t).2 * w'.1 - (D.astar t).1 * w'.2 with hX'
    set Dd := w.1 * w'.2 - w'.1 * w.2 with hDd
    have ea : (D.astar t).1 * Dd = w'.1 * X - w.1 * X' := by rw [hX, hX', hDd]; ring
    have eb : (D.astar t).2 * Dd = w'.2 * X - w.2 * X' := by rw [hX, hX', hDd]; ring
    have da : (D.q : ℤ) ^ 2 ∣ (D.astar t).1 * Dd := by
      rw [ea]; exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right ht' _)
    have db : (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * Dd := by
      rw [eb]; exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right ht' _)
    have hcopt : IsCoprime (D.astar t).1 (D.astar t).2 :=
      Int.isCoprime_iff_gcd_eq_one.2 (hall t).2.2.2.1
    obtain ⟨u, v, huv⟩ := hcopt
    have dD : (D.q : ℤ) ^ 2 ∣ Dd := by
      have : Dd = u * ((D.astar t).1 * Dd) + v * ((D.astar t).2 * Dd) := by
        linear_combination (-Dd) * huv
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)
    obtain ⟨a1, b1, a1E, b1E, g1⟩ := hcoord w hwA
    obtain ⟨a2, b2, a2E, b2E, g2⟩ := hcoord w' hwA'
    have hE0 : (0 : ℤ) ≤ C.P.Efun D.q := by positivity
    have hEE : (C.P.Efun D.q : ℤ) * C.P.Efun D.q < (D.q : ℤ) ^ 2 := by
      have := hEq
      nlinarith only [this, hE0]
    have p1 : 4 * (w.1 * w'.2) ≤ (C.P.Efun D.q : ℤ) * C.P.Efun D.q := by
      nlinarith only [mul_nonneg (sub_nonneg.2 a1E) (by linarith only [b2] : (0 : ℤ) ≤ 4 * w'.2),
        mul_nonneg (sub_nonneg.2 b2E) hE0]
    have p2 : 4 * (w'.1 * w.2) ≤ (C.P.Efun D.q : ℤ) * C.P.Efun D.q := by
      nlinarith only [mul_nonneg (sub_nonneg.2 a2E) (by linarith only [b1] : (0 : ℤ) ≤ 4 * w.2),
        mul_nonneg (sub_nonneg.2 b1E) hE0]
    have p3 : 0 ≤ w.1 * w'.2 := mul_nonneg (by omega) (by omega)
    have p4 : 0 ≤ w'.1 * w.2 := mul_nonneg (by omega) (by omega)
    have habs : |Dd| < (D.q : ℤ) ^ 2 := by
      rw [abs_lt]; constructor <;> rw [hDd] <;> linarith only [p1, p2, p3, p4, hEE]
    have hD0 : Dd = 0 := Int.eq_zero_of_abs_lt_dvd dD habs
    have heq : w.1 * w'.2 = w'.1 * w.2 := by rw [hDd] at hD0; linarith only [hD0]
    have hc1 : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 g1
    have hc2 : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 g2
    have k1 : w.1 ∣ w'.1 := hc1.dvd_of_dvd_mul_right ⟨w'.2, by rw [← heq]⟩
    have k2 : w'.1 ∣ w.1 := hc2.dvd_of_dvd_mul_right ⟨w.2, by rw [heq]⟩
    have ha : w.1 = w'.1 := Int.dvd_antisymm (by omega) (by omega) k1 k2
    have hb : w.2 = w'.2 := by
      rw [← ha] at heq
      have : w.1 * (w'.2 - w.2) = 0 := by linarith only [heq]
      rcases mul_eq_zero.1 this with h | h
      · omega
      · linarith only [h]
    exact Prod.ext ha hb
  · intro w hw s
    obtain ⟨hwA, hwE⟩ := Finset.mem_sdiff.1 hw
    have hwE' : ∀ t, ¬ (D.q : ℤ) ^ 2 ∣ (D.astar t).2 * w.1 - (D.astar t).1 * w.2 :=
      fun t h => hwE (Finset.mem_filter.2 ⟨hwA, t, h⟩)
    have hb0 : w.2 ≠ 0 := by have := (hcoord w hwA).2.1; omega
    have hbpow : ¬ (D.q : ℤ) ∣ (-w.2) ^ (C.boxN D + 1) := by
      intro h
      exact hbq w hwA ((dvd_neg).1 (hpq.dvd_of_dvd_pow h))
    have hZnn : 0 ≤ 3 * L13 C.P.N (-5) * C.Z0 (C.sl D s) :=
      mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) (C.Z0_nonneg _)
    -- the generic one-parameter shift argument
    have core : ∀ μ K₁ : ℤ, μ.natAbs ≤ D.q → (∀ m : ℤ, (μ * m) • C.v0 D ∈ C.Ls D s) →
        ¬ (D.q : ℤ) ∣ K₁ →
        (∀ c ∈ C.sl D s, ∀ m : ℤ,
          C.Z0c D w s (c + (μ * m) • C.v0 D) = C.Z0c D w s c + m * K₁) →
        C.Z0 ((C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ≤
          3 * L13 C.P.N (-5) * C.Z0 (C.sl D s) := by
      intro μ K₁ hμ hLs hK hrel
      obtain ⟨hZpos, -, htlinf⟩ := htail C rfl D A hset' s
      have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
        cases s
        · rw [PolyCtx.sl_false]; exact hneO
        · rw [PolyCtx.sl_true]; exact hneS
      obtain ⟨cstar, hcstar⟩ := hne
      have hcsS : cstar ∈ C.sl D s := (Finset.mem_inter.1 hcstar).1
      have hsleq := C.sl_eq_filter D hqp (C.not_dvd_three hP hL hBq) s hcsS
      have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
      have htl' : C.Z0 (((C.Bt.filter fun c => c - cstar ∈ C.Ls D s)).filter
          fun c => 8 * C.linf c > 5 * C.P.W) ≤
          L13 C.P.N (-5) * C.Z0 (C.Bt.filter fun c => c - cstar ∈ C.Ls D s) := by
        rw [← hsleq]; exact htlinf
      set W' := C.badW0 D with hW'
      set G := D.GL1 (1, 0) C.d with hG
      have hG1 : 1 ≤ G := by rw [hG]; unfold NodeData.GL1; omega
      have hsupp : ∀ x ∈ boxZ 0 W',
          (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) x ∈ C.Ls D s ∧
            C.linf ((fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) x) ≤ D.q * W' * G := by
        intro x hx
        refine ⟨hLs (x 0), ?_⟩
        have hx0 : |x 0| ≤ (W' : ℤ) := abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx 0))
        have hx0' : (x 0).natAbs ≤ W' := by
          have : (((x 0).natAbs : ℕ) : ℤ) ≤ (W' : ℤ) := by rw [Int.natCast_natAbs]; exact hx0
          exact_mod_cast this
        calc C.linf ((μ * x 0) • C.v0 D) ≤ (μ * x 0).natAbs * G := C.linf_smul_v0 D _
          _ ≤ D.q * W' * G := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul hμ hx0'
      have hΔ1 : 1 ≤ D.q * W' * G := Nat.mul_pos (Nat.mul_pos hqp.pos hW1) hG1
      have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * W' * G : ℕ) : ℝ) / C.P.W ≤ 1 / 2 := by
        linarith only [hlipb]
      set S := (C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c with hSdef
      set Φ : C.Vec → ℝ := fun c => if c ∈ S then 1 else 0 with hΦdef
      have hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1 := by
        intro x
        simp only [hΦdef]
        split_ifs <;> norm_num
      have key := hmix C rfl hHyp cstar (C.Ls D s) (L13 C.P.N (-5)) (D.q * W' * G) 0 W'
        (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) hε5 htl' hsupp hΔ1 h8 hlip Φ hΦ
      rw [← hsleq] at key
      obtain ⟨hlo, -⟩ := key
      set X : ℝ := 1 / (D.q : ℝ) + 1 / (2 * (W' : ℝ) + 1) with hXdef
      have hqR : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
      have hWR : (0 : ℝ) < 2 * (W' : ℝ) + 1 := by positivity
      -- the pointwise bound on the box average
      have hpt : ∀ c ∈ C.sl D s, C.boxAvg 0 W' (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D)
          Φ c ≤ X := by
        intro c hc
        unfold PolyCtx.boxAvg
        beta_reduce
        have hp1 : (2 * (W' : ℝ) + 1) ^ (0 + 1) = 2 * (W' : ℝ) + 1 := by norm_num
        rw [hp1, div_le_iff₀ hWR]
        have h1 : ∑ x ∈ boxZ 0 W', Φ (c + (μ * x 0) • C.v0 D) ≤
            ∑ x ∈ boxZ 0 W',
              (fun m : ℤ => if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) (x 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [hΦdef]
          by_cases h1 : c + (μ * x 0) • C.v0 D ∈ S
          · have h2 : (D.q : ℤ) ∣ C.Z0c D w s c + x 0 * K₁ := by
              have := (Finset.mem_filter.1 h1).2
              rwa [hrel c hc (x 0)] at this
            rw [ite_eq_left h1, ite_eq_left h2]
          · rw [ite_eq_right h1]
            split_ifs <;> norm_num
        have h2 : ∑ x ∈ boxZ 0 W',
              (fun m : ℤ => if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) (x 0) =
            ∑ m ∈ Finset.Icc (-(W' : ℤ)) W',
              (if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) := by
          unfold boxZ LinearFormSum.box
          refine Finset.sum_nbij' (fun x => x 0) (fun m => fun _ => m) ?_ ?_ ?_ ?_ ?_
          · intro x hx
            exact Fintype.mem_piFinset.1 hx 0
          · intro m hm
            exact Fintype.mem_piFinset.2 fun _ => hm
          · intro x _
            funext k
            have hk : k = 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_zero]; omega)
            rw [hk]
          · intro m _
            rfl
          · intro x _
            rfl
        have h3 : ∑ m ∈ Finset.Icc (-(W' : ℤ)) W',
              (if (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁ then (1 : ℝ) else 0) =
            ((((Finset.Icc (-(W' : ℤ)) W').filter fun m =>
              (D.q : ℤ) ∣ C.Z0c D w s c + m * K₁).card : ℕ) : ℝ) := by
          rw [Finset.sum_boole]
        have h4 := count_dvd_le hqp hK (C.Z0c D w s c) W'
        have h5 : X * (2 * (W' : ℝ) + 1) = (2 * (W' : ℝ) + 1) / D.q + 1 := by
          rw [hXdef]; field_simp
        have h6 : 2 * (W' : ℝ) / D.q ≤ (2 * (W' : ℝ) + 1) / D.q :=
          div_le_div_of_nonneg_right (by linarith only []) hqR.le
        rw [h5]
        linarith only [h1, h2, h3, h4, h6]
      have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
      have hUB : C.E0 (C.sl D s) (C.boxAvg 0 W'
          (fun x : Fin (0 + 1) → ℤ => (μ * x 0) • C.v0 D) Φ) ≤ X := by
        have := C.E0_mono (U := C.sl D s) (ψ := fun _ => X) hpt
        rwa [C.E0_const hZ] at this
      have hEΦ : C.E0 (C.sl D s) Φ = C.Z0 S / C.Z0 (C.sl D s) := by
        rw [hΦdef, C.E0_ind]
        unfold PolyCtx.P0
        rw [Finset.inter_eq_right.2 (show S ⊆ C.sl D s from Finset.filter_subset _ _)]
      -- numerics
      set ε := ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((D.q * W' * G : ℕ) : ℝ) / C.P.W with hεdef
      have hε0 : 0 ≤ ε := by
        rw [hεdef]
        have hW0 : (0 : ℝ) ≤ C.P.W := Nat.cast_nonneg _
        positivity
      have hX : X ≤ L13 C.P.N (-5) := by
        rw [hXdef]
        have e1 : 1 / (D.q : ℝ) ≤ L13 C.P.N (-5) / 2 := by
          rw [div_le_div_iff₀ hqR (by norm_num)]; linarith only [hqL]
        have e2 : 1 / (2 * (W' : ℝ) + 1) ≤ L13 C.P.N (-5) / 2 := by
          rw [div_le_div_iff₀ hWR (by norm_num)]; linarith only [hWL]
        linarith only [e1, e2]
      have hE0 : 0 ≤ C.E0 (C.sl D s) Φ := C.E0_nonneg fun c _ => (hΦ c).1
      have hexp : exp ε ≤ 9 / 8 := by
        have := exp_le_one_add_two hε0 (by linarith only [hlip])
        linarith only [this, hlipb]
      have hlo' : exp (-ε) * C.E0 (C.sl D s) Φ ≤ 2 * L13 C.P.N (-5) := by
        linarith only [hlo, hUB, hX, hε5]
      have hEbound : C.E0 (C.sl D s) Φ ≤ 3 * L13 C.P.N (-5) := by
        have h1 : C.E0 (C.sl D s) Φ = exp ε * (exp (-ε) * C.E0 (C.sl D s) Φ) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        rw [h1]
        calc exp ε * (exp (-ε) * C.E0 (C.sl D s) Φ) ≤ 9 / 8 * (2 * L13 C.P.N (-5)) :=
              mul_le_mul hexp hlo' (mul_nonneg (exp_pos _).le hE0) (by norm_num)
          _ ≤ 3 * L13 C.P.N (-5) := by linarith only [hε5]
      rw [hEΦ, div_le_iff₀ hZpos] at hEbound
      exact hEbound
    -- the three cases
    by_cases hPa : (D.q : ℤ) ∣ D.Panc w.1 w.2
    · obtain ⟨t₀, -, ht₀⟩ := (hpq.dvd_finsetProd_iff (S := Finset.univ)
        (fun t : Fin D.r => (D.astar t).2 * w.1 - (D.astar t).1 * w.2)).1 hPa
      cases s
      · -- `U_O`: `q ∣ f(a)` is impossible
        have hempty : (C.sl D false).filter (fun c => (D.q : ℤ) ∣ C.Z0c D w false c) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun c hc hdvd => ?_
          have hdvd' : (D.q : ℤ) ∣ C.f c w.1 w.2 := by
            unfold PolyCtx.Z0c at hdvd
            rwa [ite_eq_right (by simp)] at hdvd
          have hcop : IsCoprime w.1 w.2 :=
            Int.isCoprime_iff_gcd_eq_one.2 (hcoord w hwA).2.2.2.2
          have h1 := C.f_dvd_anc c hcop hdvd' ht₀
          rw [C.sl_false] at hc
          have hyO := (Finset.mem_filter.1 hc).2 t₀
          rw [hyO] at h1
          exact (hall t₀).2.2.2.2.2.2.2.2.2 (Int.natCast_dvd_natCast.1 h1)
        have hZe : C.Z0 ∅ = 0 := by unfold PolyCtx.Z0; simp
        rw [hempty, hZe]
        exact hZnn
      · -- `U_S`, `q ∣ P_anc(a)`: shift by `v₀` itself
        have hrest : ¬ (D.q : ℤ) ∣ ∏ t ∈ Finset.univ.erase t₀,
            ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) := by
          intro h
          obtain ⟨t, ht, hdt⟩ := (hpq.dvd_finsetProd_iff (S := Finset.univ.erase t₀)
            (fun t : Fin D.r => (D.astar t).2 * w.1 - (D.astar t).1 * w.2)).1 h
          exact (Finset.ne_of_mem_erase ht) (huniq w hwA t t₀ hdt ht₀)
        have hsplit : D.Panc w.1 w.2 = ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
            ∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) := by
          unfold NodeData.Panc
          exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)).symm
        set κ := D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1) with hκ
        have hqκ : (D.q : ℤ) ∣ κ := dvd_mul_of_dvd_left hPa _
        obtain ⟨κ'', hκ''⟩ := hqκ
        have hK : ¬ (D.q : ℤ) ∣ 3 * κ'' := by
          intro h
          have h1 : (D.q : ℤ) ∣ κ'' := (hpq.dvd_or_dvd h).resolve_left hq3
          have h2 : (D.q : ℤ) ^ 2 ∣ κ := by
            rw [hκ'', pow_two]; exact mul_dvd_mul_left _ h1
          have h3 : (D.q : ℤ) ^ 2 ∣ ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
              ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                (-w.2) ^ (C.boxN D + 1)) := by
            have : κ = ((D.astar t₀).2 * w.1 - (D.astar t₀).1 * w.2) *
                ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                  (-w.2) ^ (C.boxN D + 1)) := by rw [hκ, hsplit]; ring
            rw [← this]; exact h2
          have hcopR : IsCoprime ((D.q : ℤ) ^ 2)
              ((∏ t ∈ Finset.univ.erase t₀, ((D.astar t).2 * w.1 - (D.astar t).1 * w.2)) *
                (-w.2) ^ (C.boxN D + 1)) := by
            refine IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpq).2 ?_)
            intro h
            rcases hpq.dvd_or_dvd h with h | h
            · exact hrest h
            · exact hbpow h
          exact hwE' t₀ (hcopR.dvd_of_dvd_mul_right h3)
        have hPrq : (D.q : ℤ) ∣ D.Panc D.rq 1 := by
          have h1 : (D.q : ℤ) ∣ (D.astar t₀).2 * D.rq - (D.astar t₀).1 * 1 := by
            rw [mul_one]; exact (hΔq w hwA t₀).1 ht₀
          unfold NodeData.Panc
          exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ t₀))
        have eκ : (D.q : ℤ) * κ'' = D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1) := hκ''.symm.trans hκ
        refine core 1 (3 * κ'') (by rw [Int.natAbs_one]; exact hqp.one_lt.le)
          (fun m => C.smul_v0_mem D hn hanc _ fun _ => dvd_mul_of_dvd_right hPrq _) hK ?_
        intro c hc m
        refine C.Z0c_shift_S D w c _ (m * (3 * κ'')) hq0 ?_ (C.sl_dvd D hc (hmem w hwA).1)
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        linear_combination (3 * m) * eκ
    · have hK : ¬ (D.q : ℤ) ∣ 3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)) := by
        intro h
        rcases hpq.dvd_or_dvd h with h | h
        · exact hq3 h
        · rcases hpq.dvd_or_dvd h with h | h
          · exact hPa h
          · exact hbpow h
      cases s
      · -- `U_O`, `q ∤ P_anc(a)`: shift by `v₀`
        refine core 1 (3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)))
          (by rw [Int.natAbs_one]; exact hqp.one_lt.le)
          (fun m => C.smul_v0_mem D hn hanc _ fun h => absurd h (by simp)) hK ?_
        intro c _ m
        refine C.Z0c_shift_O D w c _ _ ?_
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        ring
      · -- `U_S`, `q ∤ P_anc(a)`: shift by `q v₀`
        refine core (D.q : ℤ) (3 * (D.Panc w.1 w.2 * (-w.2) ^ (C.boxN D + 1)))
          (by simp) (fun m => C.smul_v0_mem D hn hanc _ fun _ =>
            dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hK ?_
        intro c hc m
        refine C.Z0c_shift_S D w c _ _ hq0 ?_ (C.sl_dvd D hc (hmem w hwA).1)
        rw [C.Fhom_v0 D hn _ _ _ hb0]
        ring

theorem bx_Q_alg {W Y R e x : ℝ} (hW : 0 < W) (hY : 0 < Y) (hR : R ≤ e * (W * Y))
    (h1 : 1 ≤ e * (W * Y)) (hex : 100 * e ≤ x) :
    1 / (2 * W * Y) * (2 * R + 1) ≤ x / 10 ∧ R / (W * Y) ≤ x / 10 := by
  have hT : 0 < W * Y := mul_pos hW hY
  have he : 0 ≤ e := by
    by_contra h
    push Not at h
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right hex hT.le
  constructor
  · rw [show 2 * W * Y = 2 * (W * Y) by ring, one_div_mul_eq_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ hT]
    nlinarith

open Classical in
/-- **L4.4(1) shift, legitimacy** (PDF p. 36): the box shift of `a₂` preserves the slice
`U_s`, has `‖δ(x)‖_∞ ≤ Δ`, `ε_lip ≤ e^{−32(ln ln N)²}`, and fixes `f(a₂)`. This part of
`boxAvg_gs_bounds_of_APAdmissible` does not use AP-admissibility. -/
theorem boxδ_mem_Ls_fixes_f : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ s : Bool,
      (∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
        C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ ∧
          ∀ c, C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2) ∧
      1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ P.W ∧
      ((P.d : ℝ) + 1) * P.Λ0 * C.boxΔ D w₂ / P.W ≤ exp (-32 * P.llN ^ 2) := by
  refine (box_shift_numeric.and boxW0_bounds).mono ?_
  rintro P hP ⟨⟨hL, h27, h32, -, -, h7⟩, hbp⟩ C hCP D A hset w₂ hw₂ s
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hmem : w₂ ∈ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hcl hw₂
  have hlat : (D.q : ℤ) ∣ w₂.1 - (D.rq : ℤ) * w₂.2 :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).2
  have hB2 : w₂ ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).1
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₂ hw₂ w₂ hw₂
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  obtain ⟨hD1, hD2, hD3⟩ := C.box_Delta hP hL hsmall D w₂ hW0
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hcoord2 : w₂.2 ≠ 0 := by
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB2
    omega
  refine ⟨fun x hx => ?_, hD1, hD2, hD3⟩
  obtain ⟨h1, h2, h3⟩ := C.box_legit D w₂ s (C.boxN D) (C.boxW0 D w₂) hn hanc hcoord2
    (fun _ => hlat) x hx
  exact ⟨h1, h2, h3⟩

/-- **L4.4(1) shift, one point and an AP-admissible partner** (PDF p. 36, redesigned:
the shift is by `δ(x) = 3 P_anc(X,Y)(b₂X − a₂Y) ∑ x_s X^s(−Y)^{n−s}`, `x ∼ Unif([−W₀,W₀]^{n+1})`,
and Proposition 2.4 turns the box sum into the windows of Lemma 3.5(4)(a)). The conclusion has
three parts: the shift is legitimate (`δ(x) ∈ L_s` preserves the slice, `‖δ(x)‖_∞ ≤ Δ`,
`ε_lip ≤ e^{−32(ln ln N)²}`, and `f(a₂)` is fixed); and for every `c̃ ∈ U_s ∩ B̃_mid` the box
average of `g_s(f(a₁))` is `≤ (1+2x)ν_s(a₁)`, and `≥ (1−2x)ν_s(a₁)` unless `q ∣ z₀`. -/
theorem boxAvg_gs_bounds_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      ∀ s : Bool,
      (∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
        C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ ∧
          ∀ c, C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2 = C.f c w₂.1 w₂.2) ∧
      1 ≤ C.boxΔ D w₂ ∧ 8 * C.boxΔ D w₂ ≤ P.W ∧
      ((P.d : ℝ) + 1) * P.Λ0 * C.boxΔ D w₂ / P.W ≤ exp (-32 * P.llN ^ 2) ∧
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
          (1 + 2 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c) →
          (1 - 2 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s ≤
            C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
              (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c) := by
  classical
  refine (box_shift_numeric.and (boxW0_bounds.and ((ap_hyps_of_mem_sl_Bmid hC).and
    ((abs_avgW_sub_νs_le hC).and (gU_gV_mem_Icc.and (latBoxPrim_card_ν_tn_bounds hC)))))).mono ?_
  rintro P hP ⟨⟨hL, h27, h32, -, -, h7⟩, hbp, hap, hav, hgUV, hnu⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
    hadm s
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hB : w ∈ C.P.Bq D.q := (Finset.mem_filter.1 (Finset.mem_filter.1 h.1).1).1
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints hB
    exact ⟨by omega, by omega, by omega, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hanc : ∀ t, (D.astar t).2 ≠ 0 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    omega
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hsmall : exp (-32 * C.P.llN ^ 2) ≤ 1 / 8 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  obtain ⟨hD1, hD2, hD3⟩ := C.box_Delta hP hL hsmall D w₂ hW0
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w₁ hw₁
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  refine ⟨?_, hD1, hD2, hD3, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := C.box_legit D w₂ s (C.boxN D) (C.boxW0 D w₂) hn hanc (by omega)
      (fun _ => hlatw w₂ hw₂) x hx
    exact ⟨h1, h2, h3⟩
  · intro c hc
    obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
    obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w₁ hw₁ w₂ hw₂ hadm s c hc
    have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
    have hCb1 : (1 : ℤ) ≤ max |w₁.1| |w₁.2| :=
      le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
    have hCb1r : (1 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
    set Cb : ℝ := ((max |w₁.1| |w₁.2| : ℤ) : ℝ) with hCb
    set W₀ : ℕ := C.boxW0 D w₂ with hW₀
    have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
    have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
    have hYpos : 0 < Cb ^ C.boxN D := by linarith
    have hWpos : (0 : ℝ) < W₀ := by linarith
    have hCb0 : 0 ≤ Cb := by linarith
    have hRminle : (C.boxRmin D w₁ w₂ : ℝ) ≤
        exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
      have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
        positivity)
      calc (C.boxRmin D w₁ w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
        _ = _ := by ring
    have hone : 1 ≤ exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
      have h1 : exp (32 * C.P.llN ^ 2) ≤ (W₀ : ℝ) * Cb ^ C.boxN D := by
        calc exp (32 * C.P.llN ^ 2) ≤ W₀ := hpar1
          _ = (W₀ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (W₀ : ℝ) * Cb ^ C.boxN D := mul_le_mul_of_nonneg_left hCbn hWpos.le
      have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
        rw [← exp_add, show (-32 * C.P.llN ^ 2 + 32 * C.P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
      calc (1 : ℝ) = exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    obtain ⟨hQ, hs⟩ := bx_Q_alg (x :=
        exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone (by linarith only [h32])
    have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w₁ s := by
      have := (hnu C rfl D A hset').2.1 w₁ (hmem w₁ hw₁).1
      cases s
      · exact this.2
      · exact this.1
    have hεP : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * Cb / W₀ ≤
        exp (-27 * C.P.llN ^ 2) * C.νs D w₁ s / 40 := by
      have h1 := hpar3
      have h2 := mul_le_mul_of_nonneg_left hν97 (exp_pos (-27 * C.P.llN ^ 2)).le
      linarith
    have hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1 := by
      have hgg := hgUV C rfl D A hset' w₁ hw₁
      intro m
      cases s
      · exact hgg.2 m
      · exact hgg.1 m
    have hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2 := by
      intro hs'
      subst hs'
      exact C.sl_dvd D hcS (hmem w₁ hw₁).1
    have hql : (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
      unfold PolyCtx.lam
      refine dvd_mul_of_dvd_right ?_ _
      have h1 := hlatw w₁ hw₁
      have h2 := hlatw w₂ hw₂
      have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
          w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    exact C.bx_pt D w₁ w₂ s c (Rn := C.boxRn D w₁ w₂) (Rmin := C.boxRmin D w₁ w₂)
      (x := exp (-27 * C.P.llN ^ 2)) (ν := C.νs D w₁ s) (Cb := Cb)
      hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb hq0 hqf hql hg
      rfl (exp_pos _).le h27 hZpos hzero
      (fun hnb R hR => hav C rfl D A hset' w₁ hw₁ s _ R _ (hAP hnb R hR) hclose) hQ hs hεP

/-! ### From the box average to the `P₀` expectations -/

/-- Assembly of the upper bound with an additive error (`E ≤ (1+4x)a + 3ε`). -/
theorem bx_asm_up_add_error {E M a x ε el : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (ha0 : 0 ≤ a)
    (hε0 : 0 ≤ ε) (hel0 : 0 ≤ el) (hel : el ≤ x / 100) (hE0 : 0 ≤ E)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ (1 + 2 * x) * a + ε) :
    E ≤ (1 + 4 * x) * a + 3 * ε := by
  have h1 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
  have hR : (1 - el) * E ≤ (1 + 2 * x) * a + 2 * ε := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hE0]
  have hel' : el ≤ 1 / 2 := by linarith
  have hR0 : 0 ≤ (1 + 2 * x) * a + 2 * ε := by positivity
  have hE : E ≤ ((1 + 2 * x) * a + 2 * ε) * (1 + 2 * el) := by
    have h2 : 0 < 1 - el := by linarith
    have : E ≤ ((1 + 2 * x) * a + 2 * ε) / (1 - el) := by
      rw [le_div_iff₀ h2]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ h2]
    nlinarith [mul_nonneg hR0 (mul_nonneg hel0 (sub_nonneg.2 hel'))]
  have hxa : 0 ≤ x * a := mul_nonneg hx0 ha0
  nlinarith [mul_le_mul_of_nonneg_right hel ha0, mul_le_mul_of_nonneg_right hel hxa,
    mul_le_mul_of_nonneg_right hel hε0, mul_le_mul_of_nonneg_right hx hxa,
    mul_le_mul_of_nonneg_right hx hε0, mul_nonneg hx0 hxa]

theorem exp_neg_loglog_le {P : Params} (h32 : 100 * exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2)) :
    exp (-32 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) / 100 := by linarith

namespace PolyCtx

variable (C : PolyCtx)

theorem Z0_union_le (A B : Finset C.Vec) : C.Z0 (A ∪ B) ≤ C.Z0 A + C.Z0 B := by
  classical
  unfold PolyCtx.Z0
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := C.GLap)
  have h2 : 0 ≤ ∑ c ∈ A ∩ B, C.GLap c := Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  linarith

theorem boxAvg_mem (n W₀ : ℕ) (δ : (Fin (n + 1) → ℤ) → C.Vec) {Φ : C.Vec → ℝ}
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (c : C.Vec) :
    C.boxAvg n W₀ δ Φ c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold PolyCtx.boxAvg
  have hpos : (0 : ℝ) < (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hΦ _).1) hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc ∑ x ∈ boxZ n W₀, Φ (c + δ x) ≤ ∑ _x ∈ boxZ n W₀, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (hΦ _).2
    _ = (2 * (W₀ : ℝ) + 1) ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_boxZ_real]

/-- `Z₀(U) ≠ 0`-type facts and the elementary subset estimates for the exceptional sets. -/
theorem P0_sub_le {U : Finset C.Vec} (hZ : 0 < C.Z0 U) {G S : Finset C.Vec} {ε : ℝ}
    (hS : C.Z0 S ≤ ε * C.Z0 U) (hsub : U ∩ (C.Bt \ G) ⊆ S) : C.P0 U (C.Bt \ G) ≤ ε := by
  unfold PolyCtx.P0
  rw [div_le_iff₀ hZ]
  exact (C.Z0_mono hsub).trans hS

end PolyCtx

open Classical in
/-- **The box mixture on the slice** (Lemma 4.2(4) with the tail of Lemma 4.2(3)(a)): for every
`[0,1]`-valued `Φ`, `E_{U_s}[box average of Φ]` is within `e^{±ε_lip}` and the additive error
`L_N(1/3,−5)` of `E_{U_s}[Φ]`, `ε_lip ≤ e^{−32(ln ln N)²}`. -/
theorem exists_E0_sl_boxAvg_bounds : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ s : Bool,
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        ∃ el : ℝ, 0 ≤ el ∧ el ≤ exp (-32 * P.llN ^ 2) ∧
          exp (-el) * C.E0 (C.sl D s) Φ - L13 P.N (-5) ≤
            C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) Φ) ∧
          C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) Φ) ≤
            exp el * C.E0 (C.sl D s) Φ + L13 P.N (-5) := by
  refine (boxδ_mem_Ls_fixes_f.and (E0_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and
    box_shift_numeric))).mono ?_
  rintro P hP ⟨hsh, hmix, htail, hL, h27, h32, -, -, -⟩ C hCP D A hset w₂ hw₂ s Φ hΦ
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hleg, hD1, hD2, hD3⟩ := hsh C rfl D A hset' w₂ hw₂ s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  obtain ⟨cstar, hcstar⟩ := hne
  have hcsS : cstar ∈ C.sl D s := (Finset.mem_inter.1 hcstar).1
  have hsleq := C.sl_eq_filter D hqp (C.not_dvd_three hP hL hBq) s hcsS
  have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have htl' : C.Z0 (((C.Bt.filter fun c => c - cstar ∈ C.Ls D s)).filter
      fun c => 8 * C.linf c > 5 * C.P.W) ≤
      L13 C.P.N (-5) * C.Z0 (C.Bt.filter fun c => c - cstar ∈ C.Ls D s) := by
    rw [← hsleq]; exact htlinf
  have hsupp : ∀ x ∈ boxZ (C.boxN D) (C.boxW0 D w₂),
      C.boxδ D w₂ (C.boxN D) x ∈ C.Ls D s ∧ C.linf (C.boxδ D w₂ (C.boxN D) x) ≤ C.boxΔ D w₂ :=
    fun x hx => ⟨(hleg x hx).1, (hleg x hx).2.1⟩
  have hlip : ((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W ≤ 1 / 2 := by
    have h1 := hD3
    have h2 : exp (-32 * C.P.llN ^ 2) ≤ 1 / 100 := by
      have := exp_pos (-32 * C.P.llN ^ 2)
      linarith
    linarith
  have key := hmix C rfl hHyp cstar (C.Ls D s) (L13 C.P.N (-5)) (C.boxΔ D w₂) (C.boxN D)
    (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hε5 htl' hsupp hD1 hD2 hlip Φ hΦ
  rw [← hsleq] at key
  exact ⟨((C.P.d : ℝ) + 1) * C.P.Λ0 * C.boxΔ D w₂ / C.P.W, by positivity, hD3, key.1, key.2⟩

open Classical in
/-- One-sided first moment: upper bound for every `a ∈ A_clean`, lower bound outside `E_q`. -/
theorem exists_E0_gs_bounds (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A, ∀ s : Bool,
      C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.νs D w s ∧
      (w ∉ Eq → (1 - 3 * exp (-27 * P.llN ^ 2)) * C.νs D w s ≤
        C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2))) := by
  refine ((boxAvg_gs_bounds_of_APAdmissible hC).and (exists_E0_sl_boxAvg_bounds.and
      (Z0_sl_pos_and_tails_le.and
    (exists_Z0_q_dvd_Z0c_le.and (box_shift_numeric.and (gU_gV_mem_Icc.and
      (latBoxPrim_card_ν_tn_bounds hC))))))).mono ?_
  rintro P hP ⟨hsh, hsm, htail, hbad, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV, hnu⟩ C hCP D A hset
  subst hCP
  obtain ⟨Eq, hEqA, hEqc, hbd⟩ := hbad C rfl D A hset
  refine ⟨Eq, hEqA, hEqc, fun w hw s => ?_⟩
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  obtain ⟨w₂, hw₂, hadm⟩ := hcl.2.2.2.1 w hw
  obtain ⟨-, -, -, -, hpt⟩ := hsh C rfl D A hset' w hw w₂ hw₂ hadm s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg := hgUV C rfl D A hset' w hw
  have hΦ : ∀ c, C.gs D w s (C.f c w.1 w.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c
    cases s
    · exact hgg.2 _
    · exact hgg.1 _
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ
  have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w s := by
    have := (hnu C rfl D A hset').2.1 w (by
      have h1 := hcl.1 hw
      unfold Params.A0clean at h1
      have h2 := (Finset.mem_filter.1 h1).1
      unfold Params.Aalg at h2
      exact (Finset.mem_filter.1 h2).1)
    cases s
    · exact this.2
    · exact this.1
  have hν0 := C.νs_nonneg D w s
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε5ν : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 := by
    have := mul_le_mul_of_nonneg_left hν97 hx0
    linarith
  have hε5x : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) / 1000 := by linarith
  have hel' : el ≤ exp (-27 * C.P.llN ^ 2) / 100 := by
    have := exp_neg_loglog_le h32
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  set Mx := C.E0 (C.sl D s) (C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
    (fun c => C.gs D w s (C.f c w.1 w.2))) with hMx
  have hAmem := C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ
  have hE0 : 0 ≤ C.E0 (C.sl D s) (fun c => C.gs D w s (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hΦ c).1
  constructor
  · -- upper bound
    have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w s (C.f c w.1 w.2)) c ≤
        (fun _ => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s) c := by
      intro c hc hcB
      have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
      exact (hpt c hcm).1
    have hgl := C.E0_good_le C.Bmid hUB hAB (fun c => (hAmem c).2)
      (fun _ => mul_nonneg (by positivity) hν0)
    rw [C.E0_const hZ] at hgl
    have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
      refine C.P0_sub_le hZpos htmid ?_
      intro c hc
      obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
      exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
    exact bx_asm_up (x := exp (-27 * C.P.llN ^ 2)) hx0 h27 hν0 hε50 hε5ν hel0 hel' hE0 hm1
      (by linarith)
  · -- lower bound
    intro hwE
    have hbw := hbd w (Finset.mem_sdiff.2 ⟨hw, hwE⟩) s
    set G : Finset C.Vec := C.Bmid.filter fun c => ¬ (D.q : ℤ) ∣ C.Z0c D w s c with hG
    have hk0 : 0 ≤ (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s :=
      mul_nonneg (by linarith) hν0
    have hgg2 := C.E0_good_ge G hUB hZ (fun c => (hAmem c).1) (by
      intro c hc hcG
      obtain ⟨hcB, hnd⟩ := Finset.mem_filter.1 hcG
      exact (hpt c (Finset.mem_inter.2 ⟨hc, hcB⟩)).2 hnd)
    have hP0 : C.P0 (C.sl D s) (C.Bt \ G) ≤ 4 * L13 C.P.N (-5) := by
      refine C.P0_sub_le hZpos (S := (C.sl D s \ C.Bmid) ∪
        (C.sl D s).filter fun c => (D.q : ℤ) ∣ C.Z0c D w s c) ?_ ?_
      · refine (C.Z0_union_le _ _).trans ?_
        linarith
      · intro c hc
        obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
        obtain ⟨hcBt, hcG⟩ := Finset.mem_sdiff.1 hcB
        by_cases hmid : c ∈ C.Bmid
        · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcU, ?_⟩)
          by_contra hnd
          exact hcG (Finset.mem_filter.2 ⟨hmid, hnd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcU, hmid⟩)
    have hM : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s -
        exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 ≤ Mx := by
      have h1 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s *
          (1 - C.P0 (C.sl D s) (C.Bt \ G)) ≤ Mx := hgg2
      have h2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G) ≤
          C.νs D w s * (4 * L13 C.P.N (-5)) := by
        have hP0nn : 0 ≤ C.P0 (C.sl D s) (C.Bt \ G) := by
          unfold PolyCtx.P0; exact div_nonneg (C.Z0_nonneg _) hZpos.le
        calc (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G)
            ≤ C.νs D w s * C.P0 (C.sl D s) (C.Bt \ G) := by
              apply mul_le_mul_of_nonneg_right _ hP0nn
              nlinarith
          _ ≤ C.νs D w s * (4 * L13 C.P.N (-5)) := mul_le_mul_of_nonneg_left hP0 hν0
      have h3 : C.νs D w s * (4 * L13 C.P.N (-5)) ≤
          exp (-27 * C.P.llN ^ 2) * C.νs D w s / 100 := by
        have := mul_le_mul_of_nonneg_left hε5x hν0
        nlinarith [mul_nonneg hx0 hν0]
      nlinarith
    exact bx_asm_lo (x := exp (-27 * C.P.llN ^ 2)) hx0 h27 hν0 (by positivity) le_rfl hel0 hel'
      hE0 (by linarith) hM

open Classical in
/-- **L4.4(1) shift, AP-admissible pair** (PDF p. 36): for an AP-admissible pair
`(a₁, a₂)` the shift fixes `f(a₂)`, so `U_{a₁}(c̃ + δ)U_{a₂}(c̃ + δ) = U_{a₁}(c̃ + δ)U_{a₂}(c̃)`,
and the pointwise bound for `a₁` (`boxAvg_gs_bounds_of_APAdmissible`) with Lemma 4.2(4) gives
`E_{U_s}[·_{a₁}·_{a₂}] ≤ (1 + 4e^{−27(ln ln N)²}) ν_s(a₁) E_{U_s}[·_{a₂}] + 3L_N(1/3,−5)`
(the additive error is `3L_N(1/3,−5)`: `e^{ε_lip}(L_N(1/3,−5) + L_N(1/3,−5))`; the paper's
`2L_N(1/3,−5)` is the same up to the factor `e^{ε_lip}`, absorbed in the constant). -/
theorem E0_gs_mul_le_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      ∀ s : Bool,
        C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) ≤
          (1 + 4 * exp (-27 * P.llN ^ 2)) * C.νs D w₁ s *
            C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) := by
  refine ((boxAvg_gs_bounds_of_APAdmissible hC).and (exists_E0_sl_boxAvg_bounds.and
      (Z0_sl_pos_and_tails_le.and
    (box_shift_numeric.and gU_gV_mem_Icc)))).mono ?_
  rintro P hP ⟨hsh, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
    hadm s
  subst hCP
  have hset' := hset
  obtain ⟨hleg, -, -, -, hpt⟩ := hsh C rfl D A hset' w₁ hw₁ w₂ hw₂ hadm s
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg1 := hgUV C rfl D A hset' w₁ hw₁
  have hgg2 := hgUV C rfl D A hset' w₂ hw₂
  have hΦ1 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg1.2 _
    · exact hgg1.1 _
  have hΦ2 : ∀ c, C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg2.2 _
    · exact hgg2.1 _
  have hΦ12 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈
      Set.Icc (0 : ℝ) 1 := fun c => Icc01_mul (hΦ1 c) (hΦ2 c)
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ12
  have hν0 := C.νs_nonneg D w₁ s
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hel' : el ≤ exp (-27 * C.P.llN ^ 2) / 100 := by
    have := exp_neg_loglog_le h32
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hZ : C.Z0 (C.sl D s) ≠ 0 := hZpos.ne'
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hE0 : 0 ≤ C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hΦ12 c).1
  -- factor out the fixed value `g₂(f(a₂))`
  have hfac : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) * C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2)) c := by
    intro c
    unfold PolyCtx.boxAvg
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2) *
        C.gs D w₂ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2) =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) *
        C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2)
    rw [(hleg x hx).2.2 c]
    ring
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤
      (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := by
    intro c hc hcB
    have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
    rw [hfac c]
    have h := (hpt c hcm).1
    have h2 := (hΦ2 c).1
    nlinarith [mul_le_mul_of_nonneg_left h h2]
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ12 c).2
  have hB0 : ∀ c, 0 ≤ (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := fun c => by
    have h := (hΦ2 c).1
    exact mul_nonneg (mul_nonneg (by positivity) hν0) h
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1 hB0
  have hBE : C.E0 (C.sl D s) (fun c => (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) =
      (1 + 2 * exp (-27 * C.P.llN ^ 2)) * C.νs D w₁ s *
        C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_const_mul _ _ _
  rw [hBE] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have ha0 : 0 ≤ C.νs D w₁ s * C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    mul_nonneg hν0 (C.E0_nonneg fun c _ => (hΦ2 c).1)
  have := bx_asm_up_add_error (x := exp (-27 * C.P.llN ^ 2)) (a := C.νs D w₁ s *
    C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2))) hx0 h27 ha0 hε50 hel0 hel' hE0 hm1
    (by nlinarith [hgl, hP0])
  nlinarith [this]

/-- **L4.4(1) `P₀` part (first moment, upper, `U_S` side)** (PDF p. 36): shift by
`3P_anc(X,Y)(b₂X − a₂Y)∑ w_s X^s(−Y)^{n−s}` for an AP-admissible partner `a₂`, Proposition 2.4,
Lemma 3.5(4)(a),(3), Lemma 4.2(3)(a),(4): `E_{U_S}[U_a] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a)`. -/
theorem E0_sliceS_gU_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν1 D w := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset w hw
  obtain ⟨Eq, -, -, hb⟩ := h C hCP D A hset
  exact (hb w hw true).1

/-- **L4.4(1) `P₀` part (first moment, upper, `U_O` side)**: as above for `V_a` on `U_O`
(PDF p. 36, "and identically for `V` on `U_{ι'}`"). -/
theorem E0_sliceO_gV_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν2 D w := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset w hw
  obtain ⟨Eq, -, -, hb⟩ := h C hCP D A hset
  exact (hb w hw false).1

/-- **L4.4(1) `P₀` part (first moment, lower)** (PDF pp. 36–37): there is `E_q ⊆ A_clean`,
`|E_q| ≤ 1`, such that for `a ∈ A_clean \ E_q`, `P₀(q² ∣ f(a) | U_S) ≤ 3L_N(1/3,−5)` and
`P₀(q ∣ f(a) | U_O) ≤ 3L_N(1/3,−5) ≤ L_N(1/3,−4)ν_s(a) ≪ e^{−27(ln ln N)²}ν_s(a)`, whence
`E_{U_S}[U_a] ≥ (1 − 3e^{−27(ln ln N)²})ν₁(a)` and likewise
`E_{U_O}[V_a] ≥ (1 − 3e^{−27(ln ln N)²})ν₂(a)` (the paper's `1 + O(e^{−27(ln ln N)²})`; the
constant `3` is ours). -/
theorem exists_E0_gU_gV_ge (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ w ∈ A \ Eq,
      (1 - 3 * exp (-27 * P.llN ^ 2)) * C.ν1 D w ≤
        C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ∧
      (1 - 3 * exp (-27 * P.llN ^ 2)) * C.ν2 D w ≤
        C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) := by
  refine (exists_E0_gs_bounds hC).mono ?_
  intro P hP h C hCP D A hset
  obtain ⟨Eq, hEqA, hEqc, hb⟩ := h C hCP D A hset
  refine ⟨Eq, hEqA, hEqc, fun w hw => ?_⟩
  obtain ⟨hwA, hwE⟩ := Finset.mem_sdiff.1 hw
  exact ⟨(hb w hwA true).2 hwE, (hb w hwA false).2 hwE⟩

/-- **L4.4(1) `P₀` part (AP-admissible pairs, one side at a time)** (PDF p. 36): for an
AP-admissible pair `(a₁, a₂)` (`m₁`, `m₂` have no divisor in `S_bad`),
`E_{U_S}[U_{a₁}U_{a₂}] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a₁)E_{U_S}[U_{a₂}] + 3L_N(1/3,−5)` and the same
for `V` on `U_O` with `ν₂(a₁)`. -/
theorem E0_gU_gV_mul_le_of_APAdmissible (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν1 D w₁ *
          C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) ∧
      C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * C.ν2 D w₁ *
          C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) + 3 * L13 P.N (-5) := by
  refine (E0_gs_mul_le_of_APAdmissible hC).mono ?_
  intro P hP h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm
  exact ⟨h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm true, h C hCP D A hset w₁ hw₁ w₂ hw₂ hadm false⟩

/-- `E2` of a `[0,1]`-valued function is in `[0,1]`. -/
theorem PolyCtx.E2_mem_Icc01 (C : PolyCtx) {U U' : Finset C.Vec} {Φ : C.Vec → C.Vec → ℝ}
    (h : ∀ c c', Φ c c' ∈ Set.Icc (0 : ℝ) 1) : C.E2 U U' Φ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [C.E2_eq_E0]
  exact C.E0_mem_Icc fun c => C.E0_mem_Icc fun c' => h c c'

/-- `ε = L_N(1/3,−5) ≤ 1/100`. -/
theorem L13_neg_five_le_hundredth : EvParams fun P => L13 P.N (-5) ≤ 1 / 100 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_le_L13 100 (δ := 5) (by norm_num)] with N h P hPN _
  subst hPN
  have h1 : L13 (P.N : ℝ) (-5) * L13 (P.N : ℝ) 5 = 1 := by
    rw [L13_mul]; unfold L13; norm_num
  have hp : 0 < L13 (P.N : ℝ) (-5) := exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

/-- Pure algebra for the close-pair bound on `P₀`: two probabilities `S, O ≤ 1` with
`S ≤ a + 3ε`, `O ≤ b + 3ε` satisfy `S·O ≤ ab + 15ε` (no bound on `a, b` is needed). -/
theorem close_prod_alg {S O a b ε : ℝ} (hS0 : 0 ≤ S) (hO0 : 0 ≤ O) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hS1 : S ≤ 1) (hO1 : O ≤ 1)
    (hS : S ≤ a + 3 * ε) (hO : O ≤ b + 3 * ε) : S * O ≤ a * b + 15 * ε := by
  by_cases h1 : 1 ≤ a
  · have e1 : S * O ≤ O := by nlinarith only [mul_le_mul_of_nonneg_right hS1 hO0]
    nlinarith only [e1, hO, mul_nonneg (sub_nonneg.2 h1) hb, hε0]
  by_cases h2 : 1 ≤ b
  · have e1 : S * O ≤ S := by nlinarith only [mul_le_mul_of_nonneg_left hO1 hS0]
    nlinarith only [e1, hS, mul_nonneg ha (sub_nonneg.2 h2), hε0]
  push Not at h1 h2
  have e1 : S * O ≤ (a + 3 * ε) * (b + 3 * ε) := mul_le_mul hS hO hO0 (by linarith only [ha, hε0])
  have e2 : ε * ε ≤ ε := mul_le_of_le_one_left hε0 hε1
  have e3 : ε * a ≤ ε := mul_le_of_le_one_right hε0 h1.le
  have e4 : ε * b ≤ ε := mul_le_of_le_one_right hε0 h2.le
  nlinarith only [e1, e2, e3, e4]

/-- Pure algebra for the Lap transfer of the close-pair bound. `P = E_Lap[X₁X₂]`,
`e0 = E₀[X₂]`, `eL = E_Lap[X₂]`, `K = L_N(1/3,0.08)ν₁ν₂(a₁)`. -/
theorem close_lap_alg {P e0 eL K ε : ℝ} (hK : 0 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (he0 : 0 ≤ e0) (heL0 : 0 ≤ eL) (heL1 : eL ≤ 1) (hPe : P ≤ eL)
    (hP : P ≤ (1 + 6 * ε) * (K * e0 + 15 * ε) + 15 * ε)
    (he : (1 - 6 * ε) * e0 ≤ eL + 15 * ε) : P ≤ K * eL + 100 * ε := by
  by_cases hK1 : 1 ≤ K
  · nlinarith only [mul_le_mul_of_nonneg_right hK1 heL0, hPe, hε0]
  push Not at hK1
  have ht0 : 0 ≤ K * e0 := mul_nonneg hK he0
  have ha : (1 - 6 * ε) * (K * e0) ≤ K * eL + 15 * ε := by
    have := mul_le_mul_of_nonneg_left he hK
    have h15 : K * (15 * ε) ≤ 15 * ε := mul_le_of_le_one_left (by positivity) hK1.le
    nlinarith only [this, h15]
  have hKe : K * eL ≤ 1 := by
    nlinarith only [mul_le_mul hK1.le heL1 heL0 (by norm_num : (0 : ℝ) ≤ 1)]
  have hb : K * e0 ≤ 2 := by
    nlinarith only [ha, hKe, hε, hε0, mul_le_mul_of_nonneg_right hε ht0, ht0]
  have hc : K * e0 ≤ K * eL + 27 * ε := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left hb hε0]
  have hεε : ε * ε ≤ ε / 100 := by nlinarith only [mul_le_mul_of_nonneg_left hε hε0]
  nlinarith only [hP, hc, hεε, mul_le_mul_of_nonneg_left hb hε0, hε0]

/-- Pure algebra for the Lap transfer of the `E_sk` bound. `P = E_Lap`, `e0 = E₀`,
`K = L_N(1/3,−0.80)ν₁ν₂`. The hypothesis `he0` allows an additive `6ε` on the `P₀` bound;
`E2_Esk_Xa_le_P0` gives `e0 ≤ K`, which implies it. -/
theorem esk_lap_alg_add {P e0 K ε : ℝ} (_hK : 0 ≤ K) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hP1 : P ≤ 1) (hP : P ≤ (1 + 6 * ε) * e0 + 15 * ε) (he0 : e0 ≤ K + 6 * ε) :
    P ≤ K + 30 * ε := by
  by_cases hK1 : 1 ≤ K
  · linarith only [hP1, hK1, hε0]
  push Not at hK1
  have hεε : ε * ε ≤ ε / 100 := by nlinarith only [mul_le_mul_of_nonneg_left hε hε0]
  have h1 := mul_le_mul_of_nonneg_left he0 (by linarith only [hε0] : (0 : ℝ) ≤ 1 + 6 * ε)
  have h2 : ε * K ≤ ε := mul_le_of_le_one_right hε0 hK1.le
  nlinarith only [hP, h1, h2, hεε, hε0]

/-- Assembly of the upper bound `E ≤ K a + 3ε` from the mixture and the pointwise bound. -/
theorem close_asm_alg {E M a Kp K ε el : ℝ} (hel : el ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (ha0 : 0 ≤ a) (hK : exp el * Kp ≤ K)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ Kp * a + ε) : E ≤ K * a + 3 * ε := by
  have h1 : E ≤ exp el * (M + ε) := by
    have h2 : exp (-el) * E ≤ M + ε := by linarith
    have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
    calc E = exp el * (exp (-el) * E) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ exp el * (M + ε) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hexp : exp el ≤ 3 / 2 := by
    have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
    have h4 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos el).le
    nlinarith [exp_pos el]
  have h5 : exp el * (M + ε) ≤ exp el * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h6 : exp el * (Kp * a) ≤ K * a := by
    have := mul_le_mul_of_nonneg_right hK ha0
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hexp hε0]

namespace PolyCtx

/-- The tuned parameters at an algebraic node satisfy the conclusion of Lemma 2.8(4)
(`TunedGood`): `u₀ ≥ max(10, Υ/30)`, `Y_k^{0.999} ≤ y ≤ Y_k = y(j)`, `B^{0.99} ≤ y`,
`4u₀ ≤ 0.96Υ`, `(8u₀ ln y)^{u₀} ≤ L_N(1/3, 0.25)`. -/
theorem tn_good (C : PolyCtx) {D : NodeData} {w : ℤ × ℤ} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hNH : C.NodeHyp D) (hw : w ∈ C.P.Bq D.q) (s : Bool) :
    max (10 : ℝ) (Ups (C.P.N : ℝ) / 30) ≤ ((C.tn D w s).1 : ℝ) ∧
    ((C.tn D w s).1 : ℝ) ≤ C.P.ucap ∧
    (C.P.ycap D.j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ ((C.tn D w s).2 : ℝ) ∧
    ((C.tn D w s).2 : ℝ) ≤ C.P.ycap D.j ∧
    (C.P.B : ℝ) ^ (0.99 : ℝ) ≤ ((C.tn D w s).2 : ℝ) ∧
    4 * ((C.tn D w s).1 : ℝ) ≤ 0.96 * Ups (C.P.N : ℝ) ∧
    (8 * ((C.tn D w s).1 : ℝ) * log ((C.tn D w s).2 : ℝ)) ^ (C.tn D w s).1 ≤
      L13 C.P.N 0.25 := by
  obtain ⟨hj, -, hqb, -⟩ := hNH
  have h := Params.alg_case hP hL hj hqb hw
  cases s
  · obtain ⟨-, h2⟩ := h
    unfold Params.TunedGood at h2
    obtain ⟨a1, a2, a3, a4, a5, -, a7, -, a9⟩ := h2
    simp only [PolyCtx.tn, PolyCtx.tuned2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨a1, Nat.cast_le.2 a2, a3, Nat.cast_le.2 a4, a5, a7, a9⟩
  · obtain ⟨h1, -⟩ := h
    unfold Params.TunedGood at h1
    obtain ⟨a1, a2, a3, a4, a5, -, a7, -, a9⟩ := h1
    simp only [PolyCtx.tn, PolyCtx.tuned1, ↓reduceIte]
    exact ⟨a1, Nat.cast_le.2 a2, a3, Nat.cast_le.2 a4, a5, a7, a9⟩

end PolyCtx


end IntegerFactorization
