import IntegerFactorization.Sec6.DescentCostC
import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.Sec6.SetupCostC
import IntegerFactorization.Sec6.Step3CostC
import IntegerFactorization.Sec6.Step45CostC
import IntegerFactorization.Sec6.Step45TimeC

/-!
# One outer phase of `SingleSplit(N)`: expected time and worst-case space (PDF pp. 47–49)

Step 4 of the proof of Theorem 1.1 (PDF pp. 48–49), "Uniformly over all tuples `(g₀, g₁, f₁, f₂)`,
one outer phase of `SingleSplit(N)` has expected cost: Steps 1 and 2 … `≤ L_N(1/3, 37)`; Step 3
(smooth-ratio calls) …; Step 3 (descent trees) …; Steps 4 and 5 …", and Step 2 (PDF p. 47), the
workspace of one phase.

The phase is `bindDC setupC (fun D => bindDC (step3C fac D) fun za => step45C D za.1 za.2)`
followed by reading off the divisor. The parts' bounds are `setupC_tb`/`setupC_sb`
(Sec6/SetupCostC.lean), `step3C_tb`/`step3C_sb` (Sec6/Step3CostC.lean) and
`step45C_tb` (Sec6/Step45TimeC.lean), `step45C_sb` (Sec6/Step45CostC.lean); the bridges below
turn the output invariants of each part into the hypotheses of the next.
-/

namespace IntegerFactorization

open Real Phase
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace PhaseC

variable {P : Params}

/-! ### Bridges between the parts -/

theorem X_N (D : SetupData P) : D.1.X.C.N = P.N := by show D.1.C.P.N = P.N; rw [D.1.hP]

/-- The stored data of Steps 1–2 (every coin sequence) gives what Step 3 uses on every coin
sequence: `G ≤ g₀, g₁ ≤ N`, `h̄ᵢ < 3`, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` (`DescHypAll`); `R_tot = D_row + 3` with
the stored lists (Step 2, PDF p. 45); `R_tot ≤ L_N(1/3, 18.1)`, `M_cap ≤ L_N(1/3, 21.15)`; the
primes and factor-base primes `≤ B < N`; `|c_{ι,i}| ≤ 2M ≤ N`; the characters' `ℓ, s ≤ x_ch`
(`I_ch(ι)`). -/
theorem step3HypAll_of (hP : P.Spec) (hL : LargeN P.N) {D : SetupData P} (h : SetupOKAll P D) :
    Step3HypAll D := by
  classical
  have hXP : D.1.X.C.P = P := D.1.hP
  obtain ⟨-, hBN, -⟩ := setup_sizes hP hL
  have hMN := two_M_le hP hL
  have hlists := h.lists
  have hcaps := h.caps
  refine ⟨⟨⟨?_, ?_⟩, h.hbar, fun ι => ?_⟩, ?_, ?_, ?_, ?_, ?_, h.g_range.2.2.1, h.g_range.2.2.2,
    fun ι i => ?_, fun ι j => ?_⟩
  · rw [X_N]; exact h.g_range.2.2.1
  · rw [X_N]; exact h.g_range.2.2.2
  · exact h.c_mem ι
  · rw [hcaps, hlists]; rfl
  · rw [hcaps]; exact h.Rtot_le
  · rw [hcaps]; exact h.Mcap_le
  · intro p hp
    rw [hlists] at hp
    have hp' : p ∈ (Finset.range (P.B + 1)).filter Nat.Prime := by
      unfold primesB at hp; exact (Finset.mem_sort _).1 hp
    have := Finset.mem_range.1 (Finset.mem_filter.1 hp').1
    omega
  · intro e he
    rw [hlists] at he
    have hfb : ∀ ι, e ∈ factorBase D.1 ι → e.1 ≤ P.N := fun ι hι => by
      unfold factorBase at hι
      have := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_filter.1 (Finset.mem_toList.1 hι)).1).1
      omega
    rcases List.mem_append.1 he with he | he
    · exact hfb .one he
    · exact hfb .two he
  · have h1 := h.coeff_le ι i
    have : (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ 2 * P.M := by
      rw [Int.abs_eq_natAbs] at h1; exact_mod_cast h1
    omega
  · have hmem : ∀ ls ∈ IchV D.1.C (D.1.X.vec ι), ls.1 ≤ P.xch ∧ ls.2 ≤ P.xch := by
      intro ls hls
      unfold IchV at hls
      have h1 := (Finset.mem_filter.1 hls).1
      rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at h1
      have hCP : D.1.C.P = P := D.1.hP
      rw [hCP] at h1
      exact ⟨h1.1.2, h1.2.le⟩
    cases ι
    · exact hmem _ (h.chars j).1
    · exact hmem _ (h.chars j).2

/-- The almost-sure data of Steps 1–2 gives Step 3's expected-time hypotheses: those of
`Step3HypAll`, and `DescHyp` (Definition 4.1's hypotheses, and `c̃⁽ι⁾ ∈ L̃_N ∩ B̃ ⊆ B̃`,
Lemma 4.2(2)). -/
theorem step3Hyp_of (hP : P.Spec) (hL : LargeN P.N) {D : SetupData P} (h : SetupOK P D) :
    Step3Hyp D :=
  ⟨step3HypAll_of hP hL h.all, h.hyp, D.1.C.LNBt_subset (h.all.c_mem .one),
    D.1.C.LNBt_subset (h.all.c_mem .two)⟩

/-- The every-coin-sequence data of Steps 1–3 gives Steps 4–5's space hypotheses. -/
theorem step45HypAll_of {D : SetupData P} (h : SetupOKAll P D) {zs : List ℕ}
    {acc : List (ℕ × Acc)} (h3 : Step3OutAll D (.ok (zs, acc))) : Step45HypAll D zs acc := by
  obtain ⟨ha, -, hrec, -, -, hz⟩ := h3.2 zs acc rfl
  refine ⟨⟨h.g_range.2.2.1, h.g_range.2.2.2⟩, h.coeff_le, fun ι => ?_, ha.le, ?_,
    congrArg Prod.fst h.lists, fun x hx => ?_, hz⟩
  · rw [(PolyCtx.ftil_map_three D.1.C (D.1.X.vec ι)).trans (D.1.C.fX_map_three (D.1.X.vec ι))]
    exact h.h0.2.1
  · rw [h.caps]; exact h.Rtot_le
  · obtain ⟨-, -, -, -, -, hlen, hy, -⟩ := hrec x hx
    refine ⟨hlen, fun y hy' => ⟨(hy y hy').2, fun w hw => ?_⟩⟩
    have := (hy y hy').2.2.2.1 w hw
    rw [X_N] at this
    exact this

/-- The almost-sure data of Steps 1–3 gives Steps 4–5's expected-time hypotheses. -/
theorem step45Hyp_of {D : SetupData P} (h : SetupOK P D) {zs : List ℕ}
    {acc : List (ℕ × Acc)} (h3 : Step3Out D (.ok (zs, acc))) : Step45Hyp D zs acc := by
  obtain ⟨ha, -, hrec, -, -, -⟩ := h3.1.2 zs acc rfl
  refine ⟨h.hyp, h.all.c_mem .one, h.all.c_mem .two, ha.le, ?_, congrArg Prod.fst h.all.lists,
    fun x hx => ⟨(hrec x hx).2.2.2.2.2.1,
    fun y hy => h3.2 zs acc rfl x hx y hy⟩⟩
  rw [h.all.caps]; exact h.all.Rtot_le

/-- A value of a part of the phase that is `fail` or a proper divisor of `N` has
`≤ lg N + 2` bits. -/
theorem bits_splitOK_le {α : Type} [Sized α] {N : ℕ} {o : DOut α} (h : SplitOK N o)
    (hno : ∀ a, o ≠ .ok a) : Sized.bits o ≤ lg N + 2 := by
  rcases o with _ | g | a
  · show 1 ≤ _; omega
  · have := LapCost.bits_nat_le (lt_trans (h g rfl).2.1 (LapCost.lt_two_pow_lg N))
    show 1 + Sized.bits g ≤ _; omega
  · exact absurd rfl (hno a)

/-! ### The numerics -/

/-- `L_N(1/3, 37) + L_N(1/3, 40) + L_N(1/3, 55.05) ≤ L_N(1/3, 55.1)` once `Λ ≥ 10⁴`. -/
theorem time_sum_le {N : ℕ} (hΛ : 10 ^ 4 ≤ Lambda13 (N : ℝ)) :
    L13 N 37 + L13 N 40 + L13 N 55.05 ≤ L13 N 55.1 := by
  have hΛ0 : 0 ≤ Lambda13 (N : ℝ) := by linarith
  have h1 := L13_mono_of_nonneg hΛ0 (show (37 : ℝ) ≤ 55.05 by norm_num)
  have h2 := L13_mono_of_nonneg hΛ0 (show (40 : ℝ) ≤ 55.05 by norm_num)
  have h3 : 3 ≤ exp (0.05 * Lambda13 (N : ℝ)) := by
    have := add_one_le_exp (0.05 * Lambda13 (N : ℝ)); linarith
  have h4 : L13 N 55.1 = exp (0.05 * Lambda13 (N : ℝ)) * L13 N 55.05 := by
    unfold L13; rw [← exp_add]; ring_nf
  have h5 := L13_pos (N : ℝ) 55.05
  nlinarith

/-- The held values and the parts' workspaces fit in `L_N(1/3, 37.4)`, once `Λ ≥ 10⁴`:
`1 + L(18.2) + (⌈L(37.3)⌉ + ⌈L(21.2)⌉ + ⌈L(37)⌉ + 2) ≤ ⌈L(37.4)⌉`. -/
theorem space_sum_le {N : ℕ} (hΛ : 10 ^ 4 ≤ Lambda13 (N : ℝ)) {b : ℕ}
    (hb : (b : ℝ) ≤ L13 N 18.2) :
    1 + b + (⌈L13 N 37.3⌉₊ + ⌈L13 N 21.2⌉₊ + ⌈L13 N 37⌉₊ + 2) ≤ ⌈L13 N 37.4⌉₊ := by
  have hΛ0 : 0 ≤ Lambda13 (N : ℝ) := by linarith
  have h1 := L13_mono_of_nonneg hΛ0 (show (18.2 : ℝ) ≤ 37.3 by norm_num)
  have h2 := L13_mono_of_nonneg hΛ0 (show (21.2 : ℝ) ≤ 37.3 by norm_num)
  have h3 := L13_mono_of_nonneg hΛ0 (show (37 : ℝ) ≤ 37.3 by norm_num)
  have h0 : 1 ≤ L13 N 37.3 := one_le_exp (by positivity)
  have c1 := (Nat.ceil_lt_add_one (L13_pos (N : ℝ) 37.3).le).le
  have c2 := (Nat.ceil_lt_add_one (L13_pos (N : ℝ) 21.2).le).le
  have c3 := (Nat.ceil_lt_add_one (L13_pos (N : ℝ) 37).le).le
  have h10 : 10 ≤ exp (0.1 * Lambda13 (N : ℝ)) := by
    have := add_one_le_exp (0.1 * Lambda13 (N : ℝ)); linarith
  have h4 : L13 N 37.4 = exp (0.1 * Lambda13 (N : ℝ)) * L13 N 37.3 := by
    unfold L13; rw [← exp_add]; ring_nf
  have key : ((1 + b + (⌈L13 N 37.3⌉₊ + ⌈L13 N 21.2⌉₊ + ⌈L13 N 37⌉₊ + 2) : ℕ) : ℝ) ≤
      L13 N 37.4 := by
    push_cast
    nlinarith
  exact Nat.cast_le.1 (key.trans (Nat.le_ceil _))

end PhaseC

open PhaseC

/-- **Expected time of one outer phase** (PDF pp. 48–49):
`≤ L_N(1/3, 55.1) + L_N(1/3, 21.2) S₁ + L_N(1/3, 23.3) S₂`. The parts: "Steps 1 and 2 …
total `≤ L_N(1/3, 37)`" (`setupC_tb`); Step 3, `L_N(1/3, 40) + L_N(1/3, 21.2) S₁ +
L_N(1/3, 23.3) S₂` (`step3C_tb`); "Steps 4 and 5", `≤ L_N(1/3, 55.05)` (`step45C_tb`); and
`L_N(1/3, 37) + L_N(1/3, 40) + L_N(1/3, 55.05) ≤ L_N(1/3, 55.1)`. -/
theorem phaseC_tb (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.phaseC prim (Params.ofN N) fac).TB
      (ENNReal.ofReal (L13 N 55.1) + ENNReal.ofReal (L13 N 21.2) * S₁ +
        ENNReal.ofReal (L13 N 23.3) * S₂) (fun _ => True) := by
  obtain ⟨N₁, h1⟩ := setupC_tb hC prim
  obtain ⟨N₂, h2⟩ := step3C_tb prim
  obtain ⟨N₃, h3⟩ := step45C_tb prim
  obtain ⟨N₄, h4⟩ := Filter.eventually_atTop.1 eventually_LargeN
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hSS fac S₁ S₂ T hfac => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  have hL : LargeN (Params.ofN N).N := h4 N hN4
  have hin : (Comp.bindDC (setupC prim (Params.ofN N)) fun D =>
      Comp.bindDC (step3C prim fac D) fun za => step45C prim D za.1 za.2).TB
      (ENNReal.ofReal (L13 N 37) + ((ENNReal.ofReal (L13 N 40) +
        ENNReal.ofReal (L13 N 21.2) * S₁ + ENNReal.ofReal (L13 N 23.3) * S₂) +
        ENNReal.ofReal (L13 N 55.05))) (fun _ => True) := by
    refine Comp.TB.bindDC trivial (fun _ => trivial) (h1 N hN1 hSS)
      (fun D => (Comp.ok_bindDC (ok_step3C prim fac hfac.ok D) fun _ =>
        ok_step45C prim D _ _).1) fun D hD => ?_
    refine Comp.TB.bindDC trivial (fun _ => trivial)
      ((h2 N hN2 hSS D (step3Hyp_of hP hL hD) fac S₁ S₂ T hfac).mono le_rfl
        (Q' := fun o => ∀ za, o = .ok za → Step3Out D (.ok za)) fun o ho za hza => hza ▸ ho)
      (fun za => (ok_step45C prim D _ _).1) fun za hza => ?_
    exact h3 N hN3 hSS D za.1 za.2 (step45Hyp_of hD hza) (hza.1.2 za.1 za.2 rfl).2.2.2.2.2
  unfold PhaseC.phaseC
  refine (Comp.TB.bind hin (fun o => Comp.meas_pure _) fun o _ =>
    Comp.tb_pure (Q := fun _ : Option ℕ => True) trivial).mono ?_ fun _ _ => trivial
  have hs := time_sum_le (N := N) hL.lam
  have e : ENNReal.ofReal (L13 N 37) + ((ENNReal.ofReal (L13 N 40) +
        ENNReal.ofReal (L13 N 21.2) * S₁ + ENNReal.ofReal (L13 N 23.3) * S₂) +
        ENNReal.ofReal (L13 N 55.05)) + 0 =
      (ENNReal.ofReal (L13 N 37) + ENNReal.ofReal (L13 N 40) + ENNReal.ofReal (L13 N 55.05)) +
        ENNReal.ofReal (L13 N 21.2) * S₁ + ENNReal.ofReal (L13 N 23.3) * S₂ := by ring
  rw [e]
  gcongr
  rw [← ENNReal.ofReal_add (L13_pos _ _).le (L13_pos _ _).le,
    ← ENNReal.ofReal_add (add_pos (L13_pos _ _) (L13_pos _ _)).le (L13_pos _ _).le]
  exact ENNReal.ofReal_le_ofReal hs

/-- **Worst-case space of one outer phase** (PDF p. 47): `≤ L_N(1/3, 37.4) + T`. Steps 1–2 use
`≤ L_N(1/3, 19)` (`setupC_sb`); their stored data `D` (`≤ L_N(1/3, 18.2)` bits) is held through
Steps 3–5; Step 3 uses `≤ L_N(1/3, 37.3) + T` (`step3C_sb`), and its output `(z_m)`, the accepted
records (`≤ L_N(1/3, 21.2) + L_N(1/3, 37)` bits) is held through Steps 4–5, which use
`≤ L_N(1/3, 37.3)` (`step45C_sb`); a returned divisor has `≤ lg N + 2` bits. -/
theorem phaseC_sb (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.phaseC prim (Params.ofN N) fac).SB ((⌈L13 N 37.4⌉₊ : ℕ∞) + T) (fun _ => True) := by
  obtain ⟨N₁, h1⟩ := setupC_sb hC prim
  obtain ⟨N₂, h2⟩ := step3C_sb prim
  obtain ⟨N₃, h3⟩ := step45C_sb prim
  obtain ⟨N₄, h4⟩ := Filter.eventually_atTop.1 (eventually_LargeN.and
    (polylog_le_L13 3 1 (show (0 : ℝ) < 21.2 by norm_num)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hSS fac S₁ S₂ T hfac => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  obtain ⟨hL, hpl⟩ := h4 N hN4
  have hL : LargeN (Params.ofN N).N := hL
  have hPN : (Params.ofN N).N = N := rfl
  have hΛ : 10 ^ 4 ≤ Lambda13 (N : ℝ) := hL.lam
  have hΛ0 : 0 ≤ Lambda13 (N : ℝ) := by linarith
  set S : ℕ∞ := (⌈L13 N 37.4⌉₊ : ℕ∞) + T with hSdef
  set A : ℕ := ⌈L13 N 37.3⌉₊ + ⌈L13 N 21.2⌉₊ + ⌈L13 N 37⌉₊ + 2 with hAdef
  -- a returned divisor has `≤ lg N + 2 ≤ L(21.2)` bits
  have hlg : lg N + 2 ≤ ⌈L13 N 21.2⌉₊ := by
    have hN1' : 1 ≤ N := by have := hP.four_le_N; rw [hPN] at this; omega
    have hl := lg_le_log N hN1'
    have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
    have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1')
    have hdiv : log (N : ℝ) / log 2 ≤ 2 * log N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : (3 : ℝ) * (log N + 1) ^ 1 ≤ L13 N 21.2 := hpl
    have : ((lg N + 2 : ℕ) : ℝ) ≤ L13 N 21.2 := by push_cast; nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  have hc21 : ⌈L13 N 21.2⌉₊ ≤ ⌈L13 N 37.4⌉₊ :=
    Nat.ceil_mono (L13_mono_of_nonneg hΛ0 (by norm_num))
  have hbo : ∀ o : DOut Bool, PhaseC.SplitOK N o → Sized.bits o ≤ lg N + 2 := by
    intro o ho
    rcases o with _ | g | b
    · show 1 ≤ _; omega
    · exact bits_splitOK_le ho fun _ h => by cases h
    · show 1 + 1 ≤ _; omega
  have hall : (Comp.bindDC (setupC prim (Params.ofN N)) fun D =>
      Comp.bindDC (step3C prim fac D) fun za => step45C prim D za.1 za.2).AllOut
      (PhaseC.SplitOK N) :=
    allOut_bindDC (allOut_setupC prim _) fun D =>
      allOut_bindDC (allOut_step3C prim fac D) fun _ => allOut_step45C prim D _ _
  have hin : (Comp.bindDC (setupC prim (Params.ofN N)) fun D =>
      Comp.bindDC (step3C prim fac D) fun za => step45C prim D za.1 za.2).SB S
      (fun _ => True) := by
    refine sb_bindDC trivial (fun _ => trivial) (Q := SetupOKAll (Params.ofN N))
      (((h1 N hN1 hSS).and_allOut (allOut_setupC prim _)).mono le_rfl fun o ho => ⟨ho.1, ?_⟩)
      ?_ fun D hD => ?_
    · rcases o with _ | g | D
      · exact le_trans (by exact_mod_cast (show Sized.bits (DOut.fail : DOut (SetupData
          (Params.ofN N))) ≤ ⌈L13 N 37.4⌉₊ by show 1 ≤ _; omega)) le_self_add
      · have := bits_splitOK_le ho.2 fun _ h => by cases h
        exact le_trans (by exact_mod_cast this.trans (hlg.trans hc21)) le_self_add
      · have hb := space_sum_le hΛ (ho.1 D rfl).bits_le
        rw [bits_dout_ok]
        exact le_trans (by exact_mod_cast (show 1 + Sized.bits D ≤ ⌈L13 N 37.4⌉₊ by omega))
          le_self_add
    · exact le_trans (by exact_mod_cast Nat.ceil_mono (L13_mono_of_nonneg hΛ0 (by norm_num)))
        le_self_add
    refine ⟨(A : ℕ∞) + T, ?_, ?_⟩
    · have hb := space_sum_le hΛ hD.bits_le
      rw [bits_dout_ok, ← add_assoc]
      exact add_le_add (by exact_mod_cast hb) le_rfl
    refine sb_bindDC trivial (fun _ => trivial) (Q := fun za => Step3OutAll D (.ok za))
      ((h2 N hN2 hSS D (step3HypAll_of hP hL hD) fac S₁ S₂ T hfac).mono le_rfl
        fun o ho => ⟨fun za hza => hza ▸ ho, ?_⟩) ?_ fun za hza => ?_
    · rcases o with _ | g | ⟨zs, acc⟩
      · exact le_trans (by exact_mod_cast (show Sized.bits (DOut.fail : LSt) ≤ A by
          show 1 ≤ _; omega)) le_self_add
      · have := bits_splitOK_le ho.1 fun _ h => by cases h
        change Sized.bits _ ≤ lg N + 2 at this
        exact le_trans (by exact_mod_cast (show Sized.bits (DOut.split g : LSt) ≤ A by omega))
          le_self_add
      · obtain ⟨-, -, -, hz, ha, -⟩ := ho.2 zs acc rfl
        change (Sized.bits zs : ℝ) ≤ L13 N 21.2 at hz
        change (Sized.bits acc : ℝ) ≤ L13 N 37 at ha
        have hz' : Sized.bits zs ≤ ⌈L13 N 21.2⌉₊ := Nat.cast_le.1 (hz.trans (Nat.le_ceil _))
        have ha' : Sized.bits acc ≤ ⌈L13 N 37⌉₊ := Nat.cast_le.1 (ha.trans (Nat.le_ceil _))
        rw [bits_dout_ok]
        exact le_trans (by exact_mod_cast (show 1 + (Sized.bits zs + Sized.bits acc) ≤ A by
          omega)) le_self_add
    · exact add_le_add (by exact_mod_cast (show ⌈L13 N 37.3⌉₊ ≤ A by omega)) le_rfl
    · refine ⟨(⌈L13 N 37.3⌉₊ : ℕ∞), ?_, h3 N hN3 hSS D za.1 za.2 (step45HypAll_of hD hza)⟩
      obtain ⟨-, -, -, hz, ha, -⟩ := hza.2 za.1 za.2 rfl
      change (Sized.bits za.1 : ℝ) ≤ L13 N 21.2 at hz
      change (Sized.bits za.2 : ℝ) ≤ L13 N 37 at ha
      have hz' : Sized.bits za.1 ≤ ⌈L13 N 21.2⌉₊ := Nat.cast_le.1 (hz.trans (Nat.le_ceil _))
      have ha' : Sized.bits za.2 ≤ ⌈L13 N 37⌉₊ := Nat.cast_le.1 (ha.trans (Nat.le_ceil _))
      rw [bits_dout_ok]
      exact le_trans (by exact_mod_cast (show 1 + (Sized.bits za.1 + Sized.bits za.2) +
        ⌈L13 N 37.3⌉₊ ≤ A by omega)) le_self_add
  unfold PhaseC.phaseC
  refine (hin.and_allOut hall).bind le_rfl fun o ho => ⟨0, ?_, Comp.sb_pure trivial⟩
  rw [add_zero]
  exact le_trans (by exact_mod_cast (hbo o ho.2).trans (hlg.trans hc21)) le_self_add

end IntegerFactorization
