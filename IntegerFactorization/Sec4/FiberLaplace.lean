import IntegerFactorization.Sec4.EvalDef
import IntegerFactorization.Sec4.FiberTail
import IntegerFactorization.Params

/-!
# L4.2(3)(a),(b): fiber tail and mod-`N` decoupling (PDF pp. 30–31)

Proved from the lattice parametrization `FiberPar` (`FiberParam.lean`, `FiberKernel.lean`) and the
counting bounds of `FiberTail.lean`. Remaining holes: `tail_numeric` (parameter numerics) and
`decouple_core` (the dual-lattice/tiling argument for (b)).
-/

namespace IntegerFactorization

open Real Polynomial

/-- Side facts for the lattice parametrization: `r ≤ R ≤ ⌈J/2⌉ + 3 < d`, `Q₀ ≥ 1`, `N ≠ 0`,
`gcd(g₁, N) = 1`. -/
theorem fiber_setup : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R →
      r ≤ C.d ∧ 1 ≤ P.Q0 ∧ C.N ≠ 0 ∧ Nat.Coprime C.g₁ C.N ∧ 0 < P.W := by
  obtain ⟨N₀, hN₀⟩ := (lemma_2_8_valid.and lemma_2_8_1).and lemma_2_8_2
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
  sorry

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


/-- **L4.2(3)(b)**, analytic core (PDF p. 31, "For (b)"): `Z₀(F_w) ≥ (1−o(1)) q₁^{-1}
(2U_in+1)^n e^{-9Λ₀/16}` for `c̃* ∈ B̃_mid`; the lattice `Λ_{n,q} = Λ_n ∩ L_q` has index `q₁ N`,
dual bound `‖y‖∞ ≥ (4 q₁ G)^{-1}` (from `q₁ Λ_n ⊆ Λ_{n,q}` and Prop. 2.2(1)), hence a
`(3/4)`-LLL basis has `sup_{z ∈ P_{n,q}} ‖T z‖∞ ≤ L_N(2/3, 4.20) ≪ W`; tiling by
`v + P_{n,q}` gives the bound (equivalently: box counts in cosets of `Λ_{n,q}` with
`η = n 2^{(n+1)/2} q₁ G`, the analogue of `prop22_box`, then a cube partition on which `G_Lap`
is nearly constant). -/
theorem decouple_core : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ (w : Fin V.R → ℤ) (c0 : C.Vec),
      EvalData.FiberPar C V r w c0 → c0 ∈ C.Bmid →
        |C.Z0 (V.slice r w ∩ C.LNBt) - C.Z0 (V.slice r w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice r w) / P.N := by
  sorry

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
