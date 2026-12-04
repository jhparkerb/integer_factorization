module

public import IntegerFactorization.Sec4.EvalDef
public import IntegerFactorization.Sec4.FiberTail
public import IntegerFactorization.Sec4.FiberNumeric
public import IntegerFactorization.Sec4.FiberDecouple
public import IntegerFactorization.Params

@[expose] public section

/-!
# L4.2(3)(a),(b): fiber tail and mod-`N` decoupling (PDF pp. 30–31)

Proved from the lattice parametrization `FiberPar` (`FiberParam.lean`, `FiberKernel.lean`), the
counting bounds of `FiberTail.lean`, and for (b) the sublattice `Λ_{n,q}` of `FiberLattice.lean`
and the shift-averaging of `FiberDecouple.lean`.
-/

namespace IntegerFactorization

open Real Polynomial

/-- Side facts for the lattice parametrization: `r ≤ R ≤ ⌈J/2⌉ + 3 < d`, `Q₀ ≥ 1`, `N ≠ 0`,
`gcd(g₁, N) = 1`. -/
theorem fiber_setup : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R →
      r ≤ C.d ∧ 1 ≤ P.Q0 ∧ C.N ≠ 0 ∧ Nat.Coprime C.g₁ C.N ∧ 0 < P.W := by
  obtain ⟨N₀, hN₀⟩ := (valid_and_Kch_add_one_le.and lemma_2_8_1.1).and lemma_2_8_2
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr => ?_⟩
  subst hCP
  obtain ⟨⟨⟨hval, -⟩, -, -, -, -, hQ⟩, -, hWge, -⟩ := hN₀ C.P hS hN
  have hJd : C.P.J + 4 < C.P.d := hval.2.2.2.2.2.2.1
  have hR := hV.1
  have hN0 : C.N ≠ 0 := by
    have := hS.N_gt
    have : 0 < C.P.N := lt_of_le_of_lt (Nat.zero_le _) this
    exact this.ne'
  refine ⟨by change r ≤ C.P.d; omega, ?_, hN0, ?_, ?_⟩
  · by_contra h
    have h0 : C.P.Q0 = 0 := by omega
    have hr0 : 2 * C.P.r0 ≠ 0 := by have := hval.2.1; omega
    rw [h0, Nat.cast_zero, zero_pow hr0] at hQ
    have : (0 : ℝ) < C.P.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    linarith
  · exact Nat.Coprime.coprime_mul_left hH.1.2.2.2.2.2.2
  · have := (exp_pos (7.99 * Lambda23 (C.P.N : ℝ))).trans_le hWge
    exact_mod_cast this

/-- The two counting estimates for a slice with a `FiberPar`. -/
theorem tail_assemble {C : PolyCtx} {V : EvalData C} {r : ℕ} {w : Fin V.R → ℤ} {c0 : C.Vec}
    (F : EvalData.FiberPar C V r w c0) (hc0 : c0 ∈ C.Bcore) (hW : 0 < C.P.W) {m : ℕ}
    (hm : F.n = m + 1) (Ui Uo : ℕ)
    (hUi : ((C.d : ℝ) + 1) * ((∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ))) * Ui) ≤ C.P.W / 16)
    (hUo : 2 * (C.P.W : ℝ) * ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ))) ≤ Uo) :
    C.Z0 (V.slice r w \ C.Bmid) ≤ exp (-(C.P.Λ0 : ℝ) / 2) *
        ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / F.q1 + 1)) ∧
      exp (-5 * (C.P.Λ0 : ℝ) / 16) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / F.q1 - 1)) ≤ C.Z0 (V.slice r w) := by
  have hq : 0 < F.q1 := F.q1_pos
  have hc0' : 4 * C.l1 c0 ≤ C.P.W := (Finset.mem_filter.1 hc0).2
  constructor
  · refine C.slice_upper_gen hW hm F.T c0 F.q1 hq F.ρ Uo _ fun c hc => ?_
    obtain ⟨hcs, hcm⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨hcB, u, rfl, hd⟩ := (F.slice_iff c).1 hcs
    refine ⟨hcB, hcm, u, hd, fun j => ?_, rfl⟩
    have hcb := C.mem_Bt_iff.1 hcB
    have h0b := C.mem_Bt_iff.1 (Finset.mem_filter.1 hc0).1
    have hT : ∀ i, |((F.T u i : ℤ) : ℝ)| ≤ 2 * C.P.W := by
      intro i
      have h1 := C.natAbs_le_linf (c0 + F.T u) i
      have h2 := C.natAbs_le_linf c0 i
      have h3 : (F.T u i) = (c0 + F.T u) i - c0 i := by simp
      have h4 : (F.T u i).natAbs ≤ 2 * C.P.W := by omega
      have : |((F.T u i : ℤ) : ℝ)| = ((F.T u i).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [this]; exact_mod_cast h4
    have h5 := (F.low u (2 * C.P.W) hT j).trans hUo
    have h6 : ((|u j| : ℤ) : ℝ) ≤ Uo := by
      rw [Int.cast_abs]; exact h5
    exact_mod_cast h6
  · refine C.slice_lower_gen hW hm F.T F.inj _ F.up c0 hc0' F.q1 hq F.ρ Ui hUi _ ?_
    intro u hd hb hBt
    exact ((F.slice_iff _).2 ⟨hBt, u, rfl, hd⟩)

/-- `∏_{s<r} (4/3) v_{s,1} ≤ L_N(2/3, 0.80)` (from `∏ 2 v_{s,1} ≤ L_N(2/3, 0.80)`). -/
theorem pup_le {C : PolyCtx} {V : EvalData C} (hV : V.Hyp) (r : ℕ) :
    ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) ≤ L23 C.P.N 0.8 := by
  have hpos' : ∀ s ∈ V.pts r, (0 : ℝ) < (V.v s).1 := fun s hs => by
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    exact_mod_cast (by omega : 0 < (V.v s).1)
  have h80 : L23 (C.N : ℝ) 0.80 = L23 C.P.N 0.8 := by norm_num
  rw [← h80]
  refine le_trans ?_ hV.2.2.2.1
  rw [Int.cast_prod]
  push_cast
  have h1 : ∀ s ∈ V.pts r, 4 / 3 * ((V.v s).1 : ℝ) ≤ 2 * ((V.v s).1 : ℝ) := by
    intro s hs
    have := hpos' s hs
    linarith
  have h2 : ∀ s ∈ V.pts r, 0 ≤ 4 / 3 * ((V.v s).1 : ℝ) := by
    intro s hs
    have := hpos' s hs
    positivity
  refine (Finset.prod_le_prod₀ h2 h1).trans ?_
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun s hs => by have := hpos' s hs; positivity) fun s _ _ => ?_
  have h3 := (hV.2.2.1 s).2.1
  have h0 := (hV.2.2.1 s).2.2
  have : (1 : ℝ) ≤ (V.v s).1 := by exact_mod_cast (by omega : 1 ≤ (V.v s).1)
  linarith

/-- **L4.2(3)(a)**, numerics (PDF p. 31): with `U_in = ⌊W/(16(d+1)∏(4/3)v₁)⌋`,
`U_out = ⌈2W ∏ 3/(2v₁)⌉`, `m + 1 = d + 1 − r`, `r ≤ ⌈J/2⌉ + 3`, `∏ 2v₁ ≤ L_N(2/3, 0.80)`,
`1 ≤ q₁ ≤ Q₀`: `e^{-Λ₀/2} X_out ≤ L_N(1/3, −5) e^{-5Λ₀/16} X_in` (the ratio
`(U_out/U_in)^n ≤ (36(d+1)2^R)^n ≤ e^{0.45Λ_{1/3}}`, `3Λ₀/16 ≥ 6Λ_{1/3}`). -/
theorem tail_numeric : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ (q1 m : ℕ), 1 ≤ q1 → q1 ≤ P.Q0 →
      m + 1 = C.d + 1 - r →
      ∀ Ui Uo : ℕ,
        Ui = ⌊(P.W : ℝ) / (16 * ((C.d : ℝ) + 1) * ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)))⌋₊ →
        Uo = ⌈2 * (P.W : ℝ) * ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ)))⌉₊ →
          0 < (2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1) ∧
          exp (-(P.Λ0 : ℝ) / 2) * ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1)) ≤
            L13 P.N (-5) * (exp (-5 * (P.Λ0 : ℝ) / 16) *
              ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1))) := by
  obtain ⟨N₀, h⟩ := Params.evLargeN.and lemma_2_8_2
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr q1 m hq1 hq1Q hm Ui Uo hUi hUo => ?_⟩
  obtain ⟨hL, -, hW, -⟩ := h P hS hN
  subst hCP
  have hPpos : 0 < ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) := by
    refine Finset.prod_pos fun s hs => ?_
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    have : (0 : ℝ) < (V.v s).1 := by exact_mod_cast (by omega : 0 < (V.v s).1)
    positivity
  have hSpos : 0 < ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ))) := by
    refine Finset.prod_pos fun s hs => ?_
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    have : (0 : ℝ) < (V.v s).1 := by exact_mod_cast (by omega : 0 < (V.v s).1)
    positivity
  have has : (∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ))) *
      (∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ)))) = 2 ^ r := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ s ∈ V.pts r, 4 / 3 * ((V.v s).1 : ℝ) * (3 / (2 * ((V.v s).1 : ℝ))) = 2 := by
      intro s hs
      have h3 := EvalData.pts_three hV r s hs
      have h0 := EvalData.pts_pos hV r s hs
      have : (0 : ℝ) < (V.v s).1 := by exact_mod_cast (by omega : 0 < (V.v s).1)
      field_simp; norm_num
    rw [Finset.prod_congr rfl this, Finset.prod_const, EvalData.card_pts V hr]
  have hpos' : ∀ s ∈ V.pts r, (0 : ℝ) < (V.v s).1 := fun s hs => by
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    exact_mod_cast (by omega : 0 < (V.v s).1)
  have hale := pup_le hV r
  obtain ⟨ht5, htQ⟩ := t_big hS hL hPpos hale hW
  have hUi2 : 2 * q1 ≤ Ui := by
    have : ((2 * C.P.Q0 + 2 : ℕ) : ℝ) ≤ (C.P.W : ℝ) / (16 * ((C.d : ℝ) + 1) *
        ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ))) := by push_cast; exact htQ
    have := hUi ▸ Nat.le_floor this
    have hQ := hq1Q
    omega
  have hD1 : (1 : ℝ) ≤ (C.d : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg C.d : (0 : ℝ) ≤ C.d)]
  obtain ⟨hpos, hle⟩ := ratio_alg (D := (C.d : ℝ) + 1) (m := m) (q := q1) hD1 hPpos hSpos has hr
    rfl ht5 hUi hUo hUi2 hq1
  have hρ := rho_pow_le hS hL (n := m + 1) hV.1 (by have : C.d = C.P.d := rfl; omega)
  refine ⟨hpos, ?_⟩
  have hlam := hL.lam
  have hΛ := abs_le.1 hS.Λ13h_err
  have hΛ0 : 32 * (C.P.Λ13h : ℝ) ≤ (C.P.Λ0 : ℝ) := by
    have : 32 * C.P.Λ13h ≤ (C.P.Λ0 : ℚ) := Nat.le_ceil _
    exact_mod_cast this
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hexp : exp (-(C.P.Λ0 : ℝ) / 2) * (2 * exp (0.45 * Lambda13 (C.P.N : ℝ))) ≤
      L13 C.P.N (-5) * exp (-5 * (C.P.Λ0 : ℝ) / 16) := by
    calc exp (-(C.P.Λ0 : ℝ) / 2) * (2 * exp (0.45 * Lambda13 (C.P.N : ℝ))) ≤
        exp (-(C.P.Λ0 : ℝ) / 2) * (exp 1 * exp (0.45 * Lambda13 (C.P.N : ℝ))) := by gcongr
      _ = exp (-(C.P.Λ0 : ℝ) / 2 + 1 + 0.45 * Lambda13 (C.P.N : ℝ)) := by
          rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ exp (-5 * Lambda13 (C.P.N : ℝ) + -5 * (C.P.Λ0 : ℝ) / 16) :=
          exp_le_exp.2 (by norm_num at hΛ ⊢; linarith)
      _ = _ := by unfold L13; rw [← exp_add]
  have hX := hpos
  calc exp (-(C.P.Λ0 : ℝ) / 2) * ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1))
      ≤ exp (-(C.P.Λ0 : ℝ) / 2) * (2 * (36 * ((C.d : ℝ) + 1) * 2 ^ V.R) ^ (m + 1) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1))) := by gcongr
    _ ≤ exp (-(C.P.Λ0 : ℝ) / 2) * (2 * exp (0.45 * Lambda13 (C.P.N : ℝ)) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1))) := by gcongr
    _ = exp (-(C.P.Λ0 : ℝ) / 2) * (2 * exp (0.45 * Lambda13 (C.P.N : ℝ))) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1)) := by ring
    _ ≤ L13 C.P.N (-5) * exp (-5 * (C.P.Λ0 : ℝ) / 16) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1)) := by gcongr
    _ = _ := by ring

/-- **L4.2(3)(a)**, analytic core (PDF p. 31, "For (a)"): for a slice with the lattice
parametrization `FiberPar` and `c̃* ∈ B̃_core`. -/
theorem tail_core : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ (w : Fin V.R → ℤ) (c0 : C.Vec),
      EvalData.FiberPar C V r w c0 → c0 ∈ C.Bcore →
        C.Z0 (V.slice r w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice r w) := by
  obtain ⟨N₀, h⟩ := tail_numeric.and fiber_setup
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr w c0 F hc0 => ?_⟩
  obtain ⟨hnum, hset⟩ := h P hS hN
  obtain ⟨hd, -, -, -, hW⟩ := hset C hCP hH V hV r hr
  subst hCP
  have hn1 : 1 ≤ F.n := by rw [F.n_eq]; omega
  obtain ⟨m, hm⟩ : ∃ m, F.n = m + 1 := ⟨F.n - 1, by omega⟩
  have hPpos : 0 < ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) := by
    refine Finset.prod_pos fun s hs => ?_
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    have : (0 : ℝ) < (V.v s).1 := by exact_mod_cast (by omega : 0 < (V.v s).1)
    positivity
  set Pup := ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) with hPup
  set Plow := ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ))) with hPlow
  set Ui := ⌊(C.P.W : ℝ) / (16 * ((C.d : ℝ) + 1) * Pup)⌋₊ with hUi
  set Uo := ⌈2 * (C.P.W : ℝ) * Plow⌉₊ with hUo
  have hd1 : (0 : ℝ) < (C.d : ℝ) + 1 := by positivity
  have hUi' : ((C.d : ℝ) + 1) * (Pup * Ui) ≤ C.P.W / 16 := by
    have h1 : (Ui : ℝ) ≤ (C.P.W : ℝ) / (16 * ((C.d : ℝ) + 1) * Pup) :=
      Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hUo' : 2 * (C.P.W : ℝ) * Plow ≤ Uo := Nat.le_ceil _
  obtain ⟨hup, hlow⟩ := tail_assemble F hc0 hW hm Ui Uo hUi' hUo'
  have hq1 := F.q1_pos
  obtain ⟨hXi, hnum'⟩ := hnum C rfl hH V hV r hr F.q1 m hq1 F.q1_le (by
    have := F.n_eq; omega) Ui Uo rfl rfl
  have hL : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  calc C.Z0 (V.slice r w \ C.Bmid) ≤ _ := hup
    _ ≤ _ := hnum'
    _ ≤ L13 C.P.N (-5) * C.Z0 (V.slice r w) := mul_le_mul_of_nonneg_left hlow hL


/-- Positivity of the two products over the evaluation points and `Pup * Plow = 2^r`. -/
theorem pts_prod {C : PolyCtx} {V : EvalData C} (hV : V.Hyp) {r : ℕ} (hr : r ≤ V.R) :
    0 < ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) ∧
      0 < ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ))) ∧
      (∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ))) *
        (∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ)))) = 2 ^ r := by
  have hpos' : ∀ s ∈ V.pts r, (0 : ℝ) < (V.v s).1 := fun s hs => by
    have h3 := EvalData.pts_three hV r s hs
    have h0 := EvalData.pts_pos hV r s hs
    exact_mod_cast (by omega : 0 < (V.v s).1)
  refine ⟨Finset.prod_pos fun s hs => by have := hpos' s hs; positivity,
    Finset.prod_pos fun s hs => by have := hpos' s hs; positivity, ?_⟩
  rw [← Finset.prod_mul_distrib]
  have : ∀ s ∈ V.pts r, 4 / 3 * ((V.v s).1 : ℝ) * (3 / (2 * ((V.v s).1 : ℝ))) = 2 := by
    intro s hs
    have := hpos' s hs
    field_simp; norm_num
  rw [Finset.prod_congr rfl this, Finset.prod_const, EvalData.card_pts V hr]

/-- The elementary inequalities `L ≤ 1`, `δ ≤ 1/8` of (b). -/
theorem L13_neg5_le_one {P : Params} (hL : LargeN P.N) : L13 P.N (-5) ≤ 1 := by
  unfold L13
  rw [Real.exp_le_one_iff]
  have := hL.lam
  linarith

theorem delta_le {P : Params} (hS : P.Spec) (hL : LargeN P.N) :
    exp (-(3 * (P.Λ0 : ℝ) / 16)) ≤ 1 / 8 := by
  have hl := hL.lam
  have hΛ := abs_le.1 (hS.Λ13h_err.trans (show (2⁻¹ : ℝ) ^ 20 ≤ 1 / 100 by norm_num))
  have hΛ0 : 32 * (P.Λ13h : ℝ) ≤ (P.Λ0 : ℝ) := by
    have : 32 * P.Λ13h ≤ (P.Λ0 : ℚ) := Nat.le_ceil _
    exact_mod_cast this
  have h8 : (8 : ℝ) ≤ exp (3 * (P.Λ0 : ℝ) / 16) := by
    linarith [add_one_le_exp (3 * (P.Λ0 : ℝ) / 16)]
  have hm : exp (-(3 * (P.Λ0 : ℝ) / 16)) * exp (3 * (P.Λ0 : ℝ) / 16) = 1 := by
    rw [← exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h8 (exp_pos (-(3 * (P.Λ0 : ℝ) / 16))).le]

/-- **L4.2(3)(b)**, analytic core (PDF p. 31, "For (b)"): for `c̃* ∈ F_w ∩ B̃_mid`,
`Z₀(F_w ∩ L̃_N) = (1 + O(L_N(1/3,-5))) Z₀(F_w)/N`. The class `u ∈ u* + Λ_n` of the lattice
parameter is moved to every other class by a short vector of `L_q` (`short_rep_sub`, the
dual-lattice bound `‖y‖∞ ≥ (4 q₁ G)^{-1}` through an LLL basis of `Λ_{n,q}`), which changes
`G_Lap` by the factor `e^{±ε}`, `ε ≤ L_N(2/3, -3.8)·poly`; the points with `‖c̃‖∞ > 15W/16`
have weight `≤ e^{-15Λ₀/16}` and the lower bound `Z₀(F_w) ≥ e^{-9Λ₀/16} X_in` dominates them
(`tail_numeric`). -/
theorem decouple_core : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ (w : Fin V.R → ℤ) (c0 : C.Vec),
      EvalData.FiberPar C V r w c0 → c0 ∈ C.Bmid →
        |C.Z0 (V.slice r w ∩ C.LNBt) - C.Z0 (V.slice r w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice r w) / P.N := by
  obtain ⟨N₀, h⟩ := (((tail_numeric.and fiber_setup).and Params.evLargeN).and lemma_2_8_2).and
    valid_and_Kch_add_one_le
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr w c0 F hc0 => ?_⟩
  obtain ⟨⟨⟨⟨hnum, hset⟩, hLarge⟩, hGpow, hW7, -, hGq, -⟩, hval, -⟩ := h P hS hN
  subst hCP
  have hJd : C.P.J + 4 < C.P.d := hval.2.2.2.2.2.2.1
  obtain ⟨hd, hQ1, hN0, hcop, hW⟩ := hset C rfl hH V hV r hr
  haveI : NeZero C.N := ⟨hN0⟩
  have hdd : C.d = C.P.d := rfl
  have hV1 := hV.1
  have hnr := F.n_eq
  have hn2 : 2 ≤ F.n := by omega
  obtain ⟨m, hm⟩ : ∃ m, F.n = m + 1 := ⟨F.n - 1, by omega⟩
  obtain ⟨hPpos, hSpos, has⟩ := pts_prod hV hr
  set Pup := ∏ s ∈ V.pts r, (4 / 3 * ((V.v s).1 : ℝ)) with hPup
  set Plow := ∏ s ∈ V.pts r, (3 / (2 * ((V.v s).1 : ℝ))) with hPlow
  set Ui := ⌊(C.P.W : ℝ) / (16 * ((C.d : ℝ) + 1) * Pup)⌋₊ with hUi
  set Uo := ⌈2 * (C.P.W : ℝ) * Plow⌉₊ with hUo
  have hd1 : (0 : ℝ) < (C.d : ℝ) + 1 := by positivity
  have hUi' : ((C.d : ℝ) + 1) * (Pup * Ui) ≤ C.P.W / 16 := by
    have h1 : (Ui : ℝ) ≤ (C.P.W : ℝ) / (16 * ((C.d : ℝ) + 1) * Pup) :=
      Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hUo' : 2 * (C.P.W : ℝ) * Plow ≤ Uo := Nat.le_ceil _
  have hq1 := F.q1_pos
  obtain ⟨hXi, hnum'⟩ := hnum C rfl hH V hV r hr F.q1 m hq1 F.q1_le (by omega) Ui Uo rfl rfl
  -- lower bound for `Z₀(F_w)`
  have hc0mid : (2 : ℝ) * C.l1 c0 ≤ C.P.W := by exact_mod_cast (Finset.mem_filter.1 hc0).2
  have hlow : exp (-((1 / 2 + 1 / 16) * (C.P.Λ0 : ℝ))) *
      ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / F.q1 - 1)) ≤ C.Z0 (V.slice r w) :=
    C.slice_lower_gen_of_l1_le_mul hW hm F.T F.inj Pup F.up c0 (1 / 2) (by norm_num)
        (by linarith) F.q1 hq1
      F.ρ Ui hUi' _ fun u hd hb hBt => (F.slice_iff _).2 ⟨hBt, u, rfl, hd⟩
  -- parameter sizes
  have hPupL : Pup ≤ exp (0.8 * Lambda23 (C.P.N : ℝ)) := pup_le hV r
  have hWL : exp (7.99 * Lambda23 (C.P.N : ℝ)) ≤ (C.P.W : ℝ) := hW7
  set η : ℝ := (F.n : ℝ) * 2 ^ (((F.n : ℝ) + 1) / 2) * ((F.q1 : ℝ) * C.P.G) with hηdef
  have hnd : F.n ≤ C.P.d + 1 := by omega
  have hη_le : η ≤ exp (3.35 * Lambda23 (C.P.N : ℝ)) :=
    fiber_eta_le hS hLarge hGq hnd F.q1_le
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨h16, hε⟩ := fiber_eps_le hS hLarge (a := Pup) (η := η) hPpos.le hPupL hη0 hη_le hWL
  have hPlowlow : exp (-(0.8 * Lambda23 (C.P.N : ℝ))) ≤ Plow := by
    have h1 : (1 : ℝ) ≤ Pup * Plow := by
      rw [has]; exact one_le_pow₀ (by norm_num)
    have h2 : Pup * Plow ≤ exp (0.8 * Lambda23 (C.P.N : ℝ)) * Plow :=
      mul_le_mul_of_nonneg_right hPupL hSpos.le
    have h3 : exp (-(0.8 * Lambda23 (C.P.N : ℝ))) * exp (0.8 * Lambda23 (C.P.N : ℝ)) = 1 := by
      rw [← exp_add]; simp
    calc exp (-(0.8 * Lambda23 (C.P.N : ℝ))) = exp (-(0.8 * Lambda23 (C.P.N : ℝ))) * 1 :=
          (mul_one _).symm
      _ ≤ exp (-(0.8 * Lambda23 (C.P.N : ℝ))) *
          (exp (0.8 * Lambda23 (C.P.N : ℝ)) * Plow) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (exp_pos _).le
      _ = Plow := by rw [← mul_assoc, h3, one_mul]
  have hnR : (F.n : ℝ) ≤ (C.P.d : ℝ) + 1 := by exact_mod_cast hnd
  obtain ⟨hcnt, hηU⟩ := fiber_count_ok hS hLarge (s := Plow) (W := (C.P.W : ℝ)) (Uo := (Uo : ℝ))
    (η := η) (n := (F.n : ℝ)) hPlowlow hWL hUo' hnR (Nat.cast_nonneg _) hη0 hη_le
  -- the lattice facts
  have hGpos : 0 < C.P.G := by
    rcases Nat.eq_zero_or_pos C.P.G with h0 | h0
    · rw [h0, zero_pow (by omega)] at hGpow; omega
    · exact h0
  obtain ⟨-, hGg0, hg0G, hGg1, hg1G, hcop01, -⟩ := hH.1
  have hGint : (1 : ℤ) ≤ (C.P.G : ℤ) := by exact_mod_cast hGpos
  have hg0 : 1 ≤ (C.g₀ : ℤ) ∧ (C.g₀ : ℤ) ≤ 2 * (C.P.G : ℤ) := by
    constructor <;> [exact_mod_cast hGpos.trans_le hGg0; exact_mod_cast hg0G]
  have hg1 : 1 ≤ (C.g₁ : ℤ) ∧ (C.g₁ : ℤ) ≤ 2 * (C.P.G : ℤ) := by
    constructor <;> [exact_mod_cast hGpos.trans_le hGg1; exact_mod_cast hg1G]
  have hcopZ : IsCoprime (C.g₀ : ℤ) (C.g₁ : ℤ) := Nat.isCoprime_iff_coprime.2 hcop01
  have hmZ := C.dvd_g1_mN_sub hN0 hcop
  have hbig : (C.N : ℤ) < 2 * (C.g₁ : ℤ) ^ (F.n - 1) := by
    have h1 : C.P.G ^ (C.P.d - C.P.J - 4) ≤ C.g₁ ^ (F.n - 1) :=
      (Nat.pow_le_pow_right hGpos (by omega)).trans (Nat.pow_le_pow_left hGg1 _)
    have : C.P.N < 2 * C.g₁ ^ (F.n - 1) := by omega
    exact_mod_cast this
  have hNZ : (0 : ℤ) < C.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hcq : IsCoprime (C.N : ℤ) (F.q1 : ℤ) := Nat.isCoprime_iff_coprime.2 F.q1_cop.symm
  have hGcast : ((C.P.G : ℤ) : ℝ) = (C.P.G : ℝ) := Int.cast_natCast _
  have hvs : ∀ t : ZMod C.N, ∃ v : Fin F.n → ℤ, (F.q1 : ℤ) ∣ ∑ j, v j * F.ρ ^ (j : ℕ) ∧
      C.polyU F.n v = t ∧ ∀ i, |((F.T v i : ℤ) : ℝ)| ≤ Pup * η := by
    intro t
    obtain ⟨v, hv1, hv2, hv3⟩ := short_rep_sub (n := F.n) (C.N : ℤ) (C.P.G : ℤ) (C.g₀ : ℤ)
      (C.g₁ : ℤ) (C.mN : ℤ) F.ρ F.q1 hq1 hn2 hGint hg0 hg1 hcopZ hmZ hbig hNZ hcq (t.val : ℤ)
    refine ⟨v, hv2, ?_, fun i => ?_⟩
    · show ((∑ i, v i * (C.mN : ℤ) ^ (i : ℕ) : ℤ) : ZMod C.N) = t
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (t.val : ℤ) (∑ i, v i * (C.mN : ℤ) ^ (i : ℕ))
        C.N).2 hv1
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
      exact this.symm
    · have hM : ∀ j, |v j| ≤ ⌊η⌋ := fun j => Int.le_floor.2 (by
        rw [Int.cast_abs]
        have := hv3 j
        rw [hGcast] at this
        exact this)
      have := F.up v ⌊η⌋ hM i
      exact this.trans (mul_le_mul_of_nonneg_left (Int.floor_le η) hPpos.le)
  -- the box `‖u‖∞ ≤ U_out`
  have hUoF : ∀ u : Fin F.n → ℤ, (F.q1 : ℤ) ∣ ∑ j, u j * F.ρ ^ (j : ℕ) → c0 + F.T u ∈ C.Bt →
      ∀ j, |u j| ≤ Uo := by
    intro u hd hBt j
    have hcb := C.mem_Bt_iff.1 hBt
    have h0b := C.mem_Bt_iff.1 (Finset.mem_filter.1 hc0).1
    have hT : ∀ i, |((F.T u i : ℤ) : ℝ)| ≤ 2 * C.P.W := by
      intro i
      have h1 := C.natAbs_le_linf (c0 + F.T u) i
      have h2 := C.natAbs_le_linf c0 i
      have h3 : (F.T u i) = (c0 + F.T u) i - c0 i := by simp
      have h4 : (F.T u i).natAbs ≤ 2 * C.P.W := by omega
      have : |((F.T u i : ℤ) : ℝ)| = ((F.T u i).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [this]; exact_mod_cast h4
    have h5 := (F.low u (2 * C.P.W) hT j).trans hUo'
    have h6 : ((|u j| : ℤ) : ℝ) ≤ Uo := by
      rw [Int.cast_abs]; exact h5
    exact_mod_cast h6
  -- count of the class
  set Xo : ℝ := (2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / F.q1 + 1) with hXo
  have hcls := card_classBox_le (n := F.n) (C.N : ℤ) (C.P.G : ℤ) (C.g₀ : ℤ) (C.g₁ : ℤ) (C.mN : ℤ)
    F.ρ F.q1 hq1 hn2 hGint hg0 hg1 hcopZ hmZ hbig hNZ hcq F.ρN η
    (by rw [hGcast]) Uo hηU
  have hpowm : (2 * (Uo : ℝ) + 1) ^ F.n = (2 * (Uo : ℝ) + 1) ^ m * (2 * Uo + 1) := by
    rw [hm, pow_succ]
  have hcard : ((classBox F.n (C.N : ℤ) (F.q1 : ℤ) (C.mN : ℤ) F.ρ F.ρN Uo).card : ℝ) ≤
      2 * Xo / C.N := by
    have hA : (0 : ℝ) < 2 * Uo + 1 := by positivity
    have hB : (0 : ℝ) ≤ 2 * η := by positivity
    have h1 : (2 * (Uo : ℝ) + 2 * η) ^ F.n ≤ 2 * (2 * (Uo : ℝ) + 1) ^ F.n := by
      have hab : 2 * (Uo : ℝ) + 2 * η ≤ (2 * Uo + 1) + 2 * η := by linarith
      refine (pow_le_pow_left₀ (by positivity) hab F.n).trans ?_
      refine fiber_pow_add_le_two hA hB ?_
      linarith only [hcnt]
    have hq1R : (0 : ℝ) < F.q1 := by exact_mod_cast hq1
    have hNR : (0 : ℝ) < C.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have h2 : (2 * (Uo : ℝ) + 1) ^ m * (2 * Uo + 1) ≤ F.q1 * Xo := by
      rw [hXo]
      have : (0 : ℝ) ≤ (2 * (Uo : ℝ) + 1) ^ m := by positivity
      have e : (F.q1 : ℝ) * ((2 * (Uo : ℝ) + 1) ^ m * ((2 * Uo + 1) / F.q1 + 1)) =
          (2 * (Uo : ℝ) + 1) ^ m * (2 * Uo + 1) + F.q1 * (2 * (Uo : ℝ) + 1) ^ m := by
        field_simp
      rw [e]
      nlinarith only [this, hq1R]
    rw [le_div_iff₀ hNR]
    have hcls' := hcls
    simp only [Int.cast_natCast] at hcls'
    have h3 : (C.N : ℝ) * F.q1 *
        (classBox F.n (C.N : ℤ) (F.q1 : ℤ) (C.mN : ℤ) F.ρ F.ρN Uo).card
        ≤ 2 * ((2 * (Uo : ℝ) + 1) ^ m * (2 * Uo + 1)) := by
      have := hcls'.trans h1
      rwa [hpowm] at this
    have h4 : (C.N : ℝ) * F.q1 *
        (classBox F.n (C.N : ℤ) (F.q1 : ℤ) (C.mN : ℤ) F.ρ F.ρN Uo).card
        ≤ F.q1 * (2 * Xo) := by nlinarith only [h3, h2]
    have h5 : (C.N : ℝ) * (classBox F.n (C.N : ℤ) (F.q1 : ℤ) (C.mN : ℤ) F.ρ F.ρN Uo).card
        ≤ 2 * Xo := by
      refine le_of_mul_le_mul_left ?_ hq1R
      nlinarith only [h4]
    rw [mul_comm]
    exact h5
  obtain ⟨hU1, hLo1⟩ := C.decouple_slice hW hm F.T F.inj c0 F.q1 hq1 F.ρ F.ρN (V.slice r w)
    F.slice_iff F.LN_iff Uo hUoF (Pup * η) (by positivity) h16 hvs (2 * Xo / C.N) hcard
  have hNR : (0 : ℝ) < C.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set L := L13 C.P.N (-5) with hLdef
  have hLpos : 0 < L := exp_pos _
  have hL1 : L ≤ 1 := L13_neg5_le_one hLarge
  set ε : ℝ := ((C.d : ℝ) + 1) * (Pup * η) * C.αLap with hεdef
  have hε' : ε ≤ L / 8 := hε
  have hε0 : 0 ≤ ε := by have := C.αLap_nonneg; positivity
  have hE1 : 1 ≤ exp ε := one_le_exp hε0
  have hE : exp ε ≤ 1 + L / 4 := by
    have := exp_le_one_add_two hε0 (by linarith)
    linarith
  set a := exp (-(15 * (C.P.Λ0 : ℝ) / 16)) with hadef
  set δ := exp (-(3 * (C.P.Λ0 : ℝ) / 16)) with hδdef
  have hδ : δ ≤ 1 / 8 := delta_le hS hLarge
  have haX : a * Xo ≤ δ * L * C.Z0 (V.slice r w) := by
    have e1 : a = exp (-(7 * (C.P.Λ0 : ℝ) / 16)) * exp (-(C.P.Λ0 : ℝ) / 2) := by
      rw [hadef, ← exp_add]; ring_nf
    have e2 : exp (-(7 * (C.P.Λ0 : ℝ) / 16)) * exp (-5 * (C.P.Λ0 : ℝ) / 16) =
        δ * exp (-((1 / 2 + 1 / 16) * (C.P.Λ0 : ℝ))) := by
      rw [hδdef, ← exp_add, ← exp_add]; ring_nf
    calc a * Xo = exp (-(7 * (C.P.Λ0 : ℝ) / 16)) * (exp (-(C.P.Λ0 : ℝ) / 2) * Xo) := by
          rw [e1]; ring
      _ ≤ exp (-(7 * (C.P.Λ0 : ℝ) / 16)) * (L * (exp (-5 * (C.P.Λ0 : ℝ) / 16) *
          ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / F.q1 - 1)))) :=
          mul_le_mul_of_nonneg_left hnum' (exp_pos _).le
      _ = L * (exp (-(7 * (C.P.Λ0 : ℝ) / 16)) * exp (-5 * (C.P.Λ0 : ℝ) / 16)) *
          ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / F.q1 - 1)) := by ring
      _ = δ * L * (exp (-((1 / 2 + 1 / 16) * (C.P.Λ0 : ℝ))) *
          ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / F.q1 - 1))) := by rw [e2]; ring
      _ ≤ δ * L * C.Z0 (V.slice r w) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hZ : 0 ≤ C.Z0 (V.slice r w) := (mul_nonneg (exp_pos _).le hXi.le).trans hlow
  have hZX : 0 ≤ C.Z0 (V.slice r w ∩ C.LNBt) :=
    Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  exact fiber_decouple_alg hNR hE1 hE hLpos hL1 hZ hZX hU1 hLo1 haX hδ (exp_pos _).le

/-- **L4.2(3)(a)**, first part, for every initial segment of the evaluation points
(PDF p. 31; the hypotheses of `EvalData.Hyp` are monotone in `R`). -/
theorem fiber_tail_mid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bcore).Nonempty →
        C.Z0 (V.slice r w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice r w) := by
  obtain ⟨N₀, h⟩ := tail_core.and fiber_setup
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr w hne => ?_⟩
  obtain ⟨c0, hc0⟩ := hne
  rw [Finset.mem_inter] at hc0
  obtain ⟨hd, hQ, hN0, hcop, -⟩ := (h P hS hN).2 C hCP hH V hV r hr
  have hQ' : 1 ≤ C.P.Q0 := hCP ▸ hQ
  obtain ⟨F⟩ := V.fiberPar_exists hV hr hd hQ' hN0 hcop hc0.1
  exact (h P hS hN).1 C hCP hH V hV r hr w c0 F hc0.2

/-- **L4.2(3)(b)**, for every initial segment of the evaluation points
(PDF p. 31). -/
theorem fiber_decouple : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bmid).Nonempty →
        |C.Z0 (V.slice r w ∩ C.LNBt) - C.Z0 (V.slice r w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice r w) / P.N := by
  obtain ⟨N₀, h⟩ := decouple_core.and fiber_setup
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr w hne => ?_⟩
  obtain ⟨c0, hc0⟩ := hne
  rw [Finset.mem_inter] at hc0
  obtain ⟨hd, hQ, hN0, hcop, -⟩ := (h P hS hN).2 C hCP hH V hV r hr
  have hQ' : 1 ≤ C.P.Q0 := hCP ▸ hQ
  obtain ⟨F⟩ := V.fiberPar_exists hV hr hd hQ' hN0 hcop hc0.1
  exact (h P hS hN).1 C hCP hH V hV r hr w c0 F hc0.2

end IntegerFactorization
