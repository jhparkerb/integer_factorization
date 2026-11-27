import IntegerFactorization.Sec4.EvalDef
import IntegerFactorization.Sec4.FiberParam
import IntegerFactorization.Params

/-!
# L4.2(3)(a),(b): fiber tail and mod-`N` decoupling (PDF pp. 30–31)
-/

namespace IntegerFactorization

open Real Polynomial

/-- Side facts for the lattice parametrization: `r ≤ R ≤ ⌈J/2⌉ + 3 < d`, `Q₀ ≥ 1`, `N ≠ 0`,
`gcd(g₁, N) = 1`. -/
theorem fiber_setup : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R →
      r ≤ C.d ∧ 1 ≤ P.Q0 ∧ C.N ≠ 0 ∧ Nat.Coprime C.g₁ C.N := by
  obtain ⟨N₀, hN₀⟩ := lemma_2_8_valid.and lemma_2_8_1
  refine ⟨N₀, fun P hS hN C hCP hH V hV r hr => ?_⟩
  subst hCP
  obtain ⟨⟨hval, -⟩, -, -, -, -, hQ⟩ := hN₀ C.P hS hN
  have hJd : C.P.J + 4 < C.P.d := hval.2.2.2.2.2.2.1
  have hR := hV.1
  have hN0 : C.N ≠ 0 := by
    have := hS.N_gt
    have : 0 < C.P.N := lt_of_le_of_lt (Nat.zero_le _) this
    exact this.ne'
  refine ⟨by change r ≤ C.P.d; omega, ?_, hN0, ?_⟩
  · by_contra h
    have h0 : C.P.Q0 = 0 := by omega
    have hr0 : 2 * C.P.r0 ≠ 0 := by have := hval.2.1; omega
    rw [h0, Nat.cast_zero, zero_pow hr0] at hQ
    have : (0 : ℝ) < C.P.N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    linarith
  · exact Nat.Coprime.coprime_mul_left hH.1.2.2.2.2.2.2

/-- **L4.2(3)(a)**, analytic core (PDF p. 31, "For (a)"): for a slice with the lattice
parametrization `FiberPar` and `c̃* ∈ B̃_core`, count `Z₀(F_w)` from below on
`{u ∈ L_q : ‖u‖∞ ≤ U_in}` and `|F_w|` from above on `{‖u‖∞ ≤ U_out}`; the ratio is at most
`(36 (d+1) 2^R)^n e^{-3Λ₀/16} ≤ L_N(1/3, −5.5)`. -/
theorem tail_core : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ (w : Fin V.R → ℤ) (c0 : C.Vec),
      EvalData.FiberPar C V r w c0 → c0 ∈ C.Bcore →
        C.Z0 (V.slice r w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice r w) := by
  sorry

/-- **L4.2(3)(b)**, analytic core (PDF p. 31, "For (b)"): `Z₀(F_w) ≥ (1−o(1)) q₁^{-1}
(2U_in+1)^n e^{-9Λ₀/16}` for `c̃* ∈ B̃_mid`; the lattice `Λ_{n,q} = Λ_n ∩ L_q` has index `q₁ N`,
dual bound `‖y‖∞ ≥ (4 q₁ G)^{-1}` (from `q₁ Λ_n ⊆ Λ_{n,q}` and Prop. 2.2(1)), hence a
`(3/4)`-LLL basis has `sup_{z ∈ P_{n,q}} ‖T z‖∞ ≤ L_N(2/3, 4.20) ≪ W`; tiling by
`v + P_{n,q}` gives the bound. -/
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
  obtain ⟨hd, hQ, hN0, hcop⟩ := (h P hS hN).2 C hCP hH V hV r hr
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
  obtain ⟨hd, hQ, hN0, hcop⟩ := (h P hS hN).2 C hCP hH V hV r hr
  have hQ' : 1 ≤ C.P.Q0 := hCP ▸ hQ
  obtain ⟨F⟩ := V.fiberPar_exists hV hr hd hQ' hN0 hcop hc0.1
  exact (h P hS hN).1 C hCP hH V hV r hr w c0 F hc0.2

end IntegerFactorization
