module

public import IntegerFactorization.Sec4.Lemma442.PairShift

@[expose] public section

/-!
# Lemma 4.4(2), part 6: geometric inputs, arithmetic and P0 moment bounds.
-/

namespace IntegerFactorization

open Real

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-! #### Sorried geometric inputs (paper `3083–3128`): box directions, windows and AP parameters -/

/-- **Evaluation data for the transfer `P₀ → P_Lap`** (Lemma 4.2(3)(c) at `r = 0`, no conditioning):
the data `V` of Lemma 4.2(3) with evaluation points `a₁, a₂` (a single point if `a₁ = a₂`), no
special
prime, such that `V.slice 0 w = B̃`, `B̃ ∩ B̃_core ≠ ∅`, and `V.Hyp` holds (`V.Hyp`: `R ≤ 2 ≤
(J+1)/2 + 3`;
non-proportionality of distinct `a₁, a₂ ∈ B_{q₀}`; `gcd(a,b) = 1`, `3b ≤ a`, `b ≥ 1` from `B_q`;
`∏ 2a ≤ L_N(2/3, 0.80)` from `a ≤ L_N(1/3,…)`; `gcd(a g₁ − b g₀, N) = 1` since `q₀ ∤ N`-roots are
`N`-coprime). Same shape as `exists_evalData_of_nodeSetting`. -/
theorem exists_evalData_Rq0 : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀, C.RootSetting q₀ →
    ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      ∃ (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (i j : Fin V.R), V.Hyp ∧ r ≤ V.R ∧
        V.slice r w = C.Bt ∧ (V.slice r w ∩ C.Bcore).Nonempty ∧
        ∀ c, V.E c i = C.f c w₁.1 w₁.2 ∧ V.E c j = C.f c w₂.1 w₂.2 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₁ hw₁ w₂ hw₂
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨hN1, -, -⟩ := (Finset.mem_filter.1 hw₁).2
  obtain ⟨hN2, -, -⟩ := (Finset.mem_filter.1 hw₂).2
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have pt1 : Int.gcd w₁.1 w₁.2 = 1 ∧ 3 * w₁.2 ≤ w₁.1 ∧ 1 ≤ w₁.2 := ⟨hg1, h31, by omega⟩
  have pt2 : Int.gcd w₂.1 w₂.2 = 1 ∧ 3 * w₂.2 ≤ w₂.1 ∧ 1 ≤ w₂.2 := ⟨hg2, h32, by omega⟩
  have ha1 : (1 : ℝ) ≤ w₁.1 := by
    have : (1 : ℤ) ≤ w₁.1 := by omega
    exact_mod_cast this
  have ha2 : (1 : ℝ) ≤ w₂.1 := by
    have : (1 : ℤ) ≤ w₂.1 := by omega
    exact_mod_cast this
  obtain ⟨hp2, hp1⟩ := prod_two_mul_le_exp_of_le hm8 ha1 ha2 hae1 hae2
  by_cases heq : w₁ = w₂
  · have hE1 : ∀ c : C.Vec, (⟨1, fun _ => w₁, none⟩ : EvalData C).E c 0 = C.f c w₁.1 w₁.2 :=
      fun c => rfl
    refine ⟨⟨1, fun _ => w₁, none⟩, 0, fun _ => 0, (0 : Fin 1), (0 : Fin 1), ?_, Nat.zero_le _,
      ?_, ?_, fun c => ⟨hE1 c, by subst heq; exact hE1 c⟩⟩
    · refine C.evalData_Hyp (by norm_num) (fun _ => w₁)
        (fun s t hst => absurd (Subsingleton.elim s t) hst) (fun _ => pt1) ?_ (fun _ => hN1)
      rw [Fin.prod_univ_one]
      show ((2 * w₁.1 : ℤ) : ℝ) ≤ exp (0.80 * Lambda23 (C.P.N : ℝ))
      push_cast
      exact hp1
    · exact EvalData.slice_zero_none _ rfl _
    · exact EvalData.slice_zero_core _ rfl _
  · have hcross : w₁.1 * w₂.2 ≠ w₁.2 * w₂.1 := by
      intro h
      apply heq
      exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) hg1 hg2
        (by linarith)
    refine ⟨⟨2, ![w₁, w₂], none⟩, 0, fun _ => 0, (0 : Fin 2), (1 : Fin 2), ?_, Nat.zero_le _,
      ?_, ?_, fun c => ⟨rfl, rfl⟩⟩
    · refine C.evalData_Hyp (by norm_num) ![w₁, w₂] ?_
        (Fin.forall_fin_two.2 ⟨pt1, pt2⟩) ?_ (Fin.forall_fin_two.2 ⟨hN1, hN2⟩)
      · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hcross⟩,
          Fin.forall_fin_two.2 ⟨fun _ (h : w₂.1 * w₁.2 = w₂.2 * w₁.1) => hcross (by linarith),
            fun h => absurd rfl h⟩⟩
      · rw [Fin.prod_univ_two]
        show ((2 * w₁.1 * (2 * w₂.1) : ℤ) : ℝ) ≤ exp (0.80 * Lambda23 (C.P.N : ℝ))
        push_cast
        exact hp2
    · exact EvalData.slice_zero_none _ rfl _
    · exact EvalData.slice_zero_core _ rfl _

/-- **Transfer `P₀ → P_Lap`** (PDF p. 38, Lemma 4.2(3)(c)): for any `[0,1]`-valued function
of `f_{c̃}(a₁), f_{c̃}(a₂)`, `a₁, a₂ ∈ R_{q₀}` (`a₁ = a₂` allowed),
`|E_{P_Lap(·|L̃_N ∩ B̃)} − E_{P₀(·|B̃)}| ≤ 2ε E_{P₀} + 5ε`, `ε = L_N(1/3,−5)`. -/
theorem abs_E0_LNBt_sub_E0_Bt_le_of_Rq0 : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      ∀ g : ℤ → ℤ → ℝ, (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
        |C.E0 C.LNBt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
            C.E0 C.Bt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
          2 * L13 P.N (-5) * C.E0 C.Bt (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
            5 * L13 P.N (-5) := by
  refine (exists_evalData_Rq0.and lemma_4_2_3).mono ?_
  rintro P hP ⟨hev, h423⟩ C hCP q₀ hR w₁ hw₁ w₂ hw₂ g hg
  obtain ⟨V, r, w, i, j, hVH, hr, hsl, hne, hE⟩ := hev C hCP q₀ hR w₁ hw₁ w₂ hw₂
  have h := (h423 C hCP hR.1 V hVH w).2.2 r hr hne (fun x => g (x i) (x j)) (fun x => hg _ _)
  have hφ : (fun x : Fin V.R → ℤ => g (x i) (x j)) ∘ V.E =
      fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2) := by
    funext c
    show g (V.E c i) (V.E c j) = g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)
    rw [(hE c).1, (hE c).2]
  rw [hφ, hsl, Finset.inter_eq_right.2 C.LNBt_subset] at h
  exact h

/-- **Box geometry for the first moment** (PDF p. 37): shifting `c̃` by `3∑ wₛ X^s(−Y)^{d−s}`,
`w ∼ Unif([−W₀,W₀]^{d+1})` (`n = d`, `sh = id`, `m_AP = 3`, `S_d(w) = ∑ wₛ aˢ(−b')^{d−s}` with
`b' = −b`): there are `W₀` (`≈ e^{−32(ln ln N)²}W/((d+1)Λ₀)`), `Δ = W₀` and
`R_min = ⌊e^{−32(ln ln N)²}W₀ aᵈ⌋` such that `BoxGeom` holds and, for every core `c̃`,
`z₀ = f_{c̃}(a) ≈ M aᵈ` and `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]` for all `R ∈ [R_min, R_n]`,
i.e.
the hypotheses of Lemma 3.5(4)(a) hold. -/
theorem exists_idShift_boxGeom_APAsympHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ W₀ Δ Rmin : ℕ,
      C.BoxGeom C.d w.1 (-w.2) W₀ Rmin Δ (fun v => v) ∧
      ∀ c ∈ C.Bcore, ∃ z0 : ℕ, (z0 : ℤ) = C.f c w.1 w.2 ∧
        (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
          APAsympHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R 3) ∧
        |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
          exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w hw
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb, h3, h750, hg, hae, -⟩ := Params.root_geom hP hL hq hw
  obtain ⟨W₀, Rmin, hbox, hwin⟩ := C.dirId_exists hP hL hb h3 hg h750 hae
  refine ⟨W₀, W₀, Rmin, hbox, ?_⟩
  intro c hc
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb h3 hc
  refine ⟨z0, hz0, ?_, hzc⟩
  intro R hR1 hR2
  obtain ⟨hRu, hRl⟩ := hwin R hR1 hR2
  exact C.apAsympHyp_root_three hP hL hq hw hzc hRu hRl

/-- **Box geometry for non-adjacent pairs** (PDF p. 37): the shift
`σ(b₂X − a₂Y)·∑ⱼ qⱼ Xʲ Y^{d−1−j}`, `q ∼ Unif([−W₀,W₀]^d)` (`n = d − 1`, `sh = pairSh`) fixes
`f(a₂)` and
moves `f(a₁)` by `m₂·S_{d−1}(q)`, `m₂ = 3|b₂a₁ − a₂b₁|` (`pairM`), which is free of `S_bad`
(`q₀ ∉ Q_exc`, `|b₂a₁ − a₂b₁|/q₀ ≤ L_N(1/3,4.01) < y_{2,a₁}`); `H/X₀ ≥ L_N(1/3,−0.195)` on `R ≥
R_min`.

**Cores with `q₀ ∣ f_{c̃}(a₁)` are excluded** (the paper treats them separately, p. 37): for them
the per-core claim is false. `q₀ ∣ pairM w₁ w₂` (both points lie in `Λ_{q₀,r}`, so
`q₀ ∣ a₁b₂ − a₂b₁`), but `APAsympHyp` asks `gcd(z₀, m_AP) ≤ y^{3/10}` for *every* core `c̃`, and
some core has `q₀ ∣ z₀ = f_{c̃}(a₁)` (take `c̃ = k e_d`, `|k| ≤ W/4`,
`3k a₁ᵈ ≡ −f₀(a₁) (mod q₀)`; `q₀ ∤ 3a₁` and `W/4 > Q₀`), where `gcd ≥ q₀ > Q₀^{3/10} ≥ y^{3/10}`.
So the per-core clause is claimed only for `¬ (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2`, and the consumer treats
`q₀ ∣ f_{c̃}(a₁)` separately: then `q₀ ∣ f_{c̃+δ}(a₁)` for every shift `δ` (as `q₀ ∣ m₂`) and
`w̃_{y,u}(n) = 0` when a prime `q₀ > y` divides `n`, so `X_{a₁}^{(0)}(c̃ + δ) = 0`. -/
theorem exists_pairSh_boxGeom_APAsympHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ →
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        ∃ W₀ Δ Rmin : ℕ,
          C.BoxGeom (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.d - 1)) ∧
          ∀ c ∈ C.Bcore,
            (¬ ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) → ∃ z0 : ℕ, (z0 : ℤ) = C.f c w₁.1 w₁.2 ∧
              (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
                APAsympHyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 R (pairM w₁ w₂)) ∧
              |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
                exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d)) ∧
            ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2 →
              ∀ v ∈ boxZ (C.d - 1) W₀, C.X0a w₁ (c + C.pairSh w₁ w₂ (C.d - 1) v) = 0) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  have hq := hR.2.2
  obtain ⟨W₀, Δ, Rmin, hbox, hU, hLw, hA⟩ := C.pair_window hP hL hq hw₁ hw₂ hne
  refine ⟨W₀, Δ, Rmin, hbox, ?_⟩
  intro c hc
  refine ⟨fun hdv => ?_, fun hdv v hv => C.pair_vanish hP hL hq hw₁ hw₂ hne hdv v⟩
  obtain ⟨hb1, h31, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb1 h31 hc
  have hnot : ¬ q₀ ∣ z0 := fun h => hdv (by
    rw [← hz0]; exact_mod_cast Int.natCast_dvd_natCast.2 h)
  refine ⟨z0, hz0, fun R hR1 hR2 => ?_, hzc⟩
  exact C.far_clause hP hL hq hw₁ hw₂ hne hnot hzc (hU R hR2) (hLw hna R hR1)

/-- **Box geometry for adjacent pairs** (PDF p. 37): as above, with the hypotheses of
Lemma 3.5(4)(b) for `u′ = 2` (`(y_{2,a₁}/2)³ ≥ L_N(2/3, 0.55) ≫ 6m₂(z₀/H)`), for all `R ∈ [R_min,
R_n]`.

**Cores with `q₀ ∣ f_{c̃}(a₁)` are excluded**, for the same reason as
`exists_pairSh_boxGeom_APAsympHyp`
(`APHyp` contains `gcd(z₀, m₂) ≤ y^{3/10}`, false for the cores with `q₀ ∣ f_{c̃}(a₁)`), and
treated the same way. -/
theorem exists_pairSh_boxGeom_APHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ →
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        ∃ W₀ Δ Rmin : ℕ,
          C.BoxGeom (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.d - 1)) ∧
          ∀ c ∈ C.Bcore,
            (¬ ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) → ∃ z0 : ℕ, (z0 : ℤ) = C.f c w₁.1 w₁.2 ∧
              APHyp P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) ∧
              (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
                1 ≤ R ∧
                6 * (pairM w₁ w₂) * ((z0 : ℝ) / (2 * (pairM w₁ w₂) * R : ℝ)) ≤
                  (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) ∧
                (2 * (pairM w₁ w₂) * R : ℝ) ≤ z0 / 2) ∧
              |(z0 : ℝ) - (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d| ≤
                exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d)) ∧
            ((q₀ : ℤ) ∣ C.f c w₁.1 w₁.2 →
              ∀ v ∈ boxZ (C.d - 1) W₀, C.X0a w₁ (c + C.pairSh w₁ w₂ (C.d - 1) v) = 0) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w₂ hw₂ w₁ hw₁
  subst hCP
  have hq := hR.2.2
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ := Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  have hne : w₁ ≠ w₂ := Finset.ne_of_mem_erase (Finset.mem_filter.1 hw₁).1
  obtain ⟨W₀, Δ, Rmin, hbox, hU, -, hA⟩ := C.pair_window hP hL hq hw₁R hw₂ hne
  obtain ⟨hm0, hmN, hgcdf⟩ := C.pair_gcd_N hP hL hq hw₁R hw₂ hne
  refine ⟨W₀, Δ, Rmin, hbox, ?_⟩
  intro c hc
  refine ⟨fun hdv => ?_, fun hdv v hv => C.pair_vanish hP hL hq hw₁R hw₂ hne hdv v⟩
  obtain ⟨hb1, h31, -⟩ := Params.root_geom hP hL hq hw₁R
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb1 h31 hc
  have hnot : ¬ q₀ ∣ z0 := fun h => hdv (by
    rw [← hz0]; exact_mod_cast Int.natCast_dvd_natCast.2 h)
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁R
  refine ⟨z0, hz0, ?_, ?_, hzc⟩
  · unfold APHyp
    exact ⟨hadm, omega_le_two_log hm0 hmN, hgcdf z0 hnot, C.ap_pt hP hL hq hw₁R hzc⟩
  · intro R hR1 hR2
    have hRm1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
    exact C.adj_clause hP hL hm0 hzc hD (hRm1.trans hR1) (hU R hR2) (hA R hR1)

open Classical in
/-- **Box geometry for `E_sk^{(0)}`** (PDF p. 37): `n = d`, `sh = id`, `m_AP = 3`, `Y_forb = 1`,
`u′ = 1`; the hypotheses of Lemma 3.6(3) hold at `z₀ = f_{c̃}(a)` for every core `c̃` and every
`R ∈ [R_min, R_n]`. -/
theorem exists_idShift_boxGeom_BadChildHyp : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∃ W₀ Δ Rmin : ℕ,
      C.BoxGeom C.d w.1 (-w.2) W₀ Rmin Δ (fun v => v) ∧
      ∀ c ∈ C.Bcore, ∃ z0 : ℕ, (z0 : ℤ) = C.f c w.1 w.2 ∧
        (∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
          BadChildHyp P (C.tuned0 w).2 (C.tuned0 w).1 w.1 w.2 1 z0 R 3 1) ∧
        |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
          exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP q₀ hR w hw
  subst hCP
  have hq := hR.2.2
  obtain ⟨hb, h3, h750, hg, hae, -⟩ := Params.root_geom hP hL hq hw
  obtain ⟨W₀, Rmin, hbox, hwin⟩ := C.dirId_exists hP hL hb h3 hg h750 hae
  refine ⟨W₀, W₀, Rmin, hbox, ?_⟩
  intro c hc
  obtain ⟨z0, hz0, hzc⟩ := C.core_z0 hP hL hR.1 hb h3 hc
  refine ⟨z0, hz0, ?_, hzc⟩
  intro R hR1 hR2
  obtain ⟨hRu, hRl⟩ := hwin R hR1 hR2
  have hRm1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
  exact C.esk_three hP hL hq hw hzc (hRm1.trans hR1) hRu hRl

/-! #### Pure arithmetic for the box bounds and the `P_Lap` transfer -/

/-- From the box-window upper bound to a pointwise bound. -/
theorem box_up_alg {A hi H e r x : ℝ} (hx0 : 0 ≤ x) (_hx : x ≤ 1 / 100) (hhi : hi ≤ H)
    (hhi0 : 0 ≤ hi) (her : e + r ≤ x / 100) (hA : A ≤ hi * (1 + e + r) + e) :
    A ≤ H * (1 + x / 100) + e := by
  have h1 : hi * (1 + e + r) ≤ hi * (1 + x / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) hhi0
  have h2 : hi * (1 + x / 100) ≤ H * (1 + x / 100) :=
    mul_le_mul_of_nonneg_right hhi (by linarith)
  linarith

/-- From the box-window lower bound to a pointwise bound. -/
theorem box_lo_alg {A lo L e r x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hlo : L ≤ lo)
    (hL0 : 0 ≤ L) (her : e + r ≤ x / 100) (hA : lo * (1 - e - r) - e ≤ A) :
    L * (1 - x / 100) - e ≤ A := by
  have hlo0 : 0 ≤ lo := hL0.trans hlo
  have h1 : lo * (1 - x / 100) ≤ lo * (1 - e - r) :=
    mul_le_mul_of_nonneg_left (by linarith) hlo0
  have h2 : L * (1 - x / 100) ≤ lo * (1 - x / 100) :=
    mul_le_mul_of_nonneg_right hlo (by linarith)
  linarith

theorem box_coef_up {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) :
    (1 + 11 / 10 * x) * (1 + x / 100) ≤ 1 + 6 / 5 * x := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx)]

theorem box_coef_lo {x : ℝ} (hx0 : 0 ≤ x) :
    1 - 6 / 5 * x ≤ (1 - 11 / 10 * x) * (1 - x / 100) := by
  nlinarith [mul_nonneg hx0 hx0]

/-- Relative closeness of the two laws from the transfer bound. -/
theorem lap_rel_close {EL E0 ε x m : ℝ} (hx0 : 0 ≤ x) (hε1 : ε ≤ x / 10000)
    (hε2 : ε ≤ x * m / 10000) (hm : m ≤ E0) (hE0 : 0 ≤ E0)
    (h : |EL - E0| ≤ 2 * ε * E0 + 5 * ε) : |EL - E0| ≤ x / 1000 * E0 := by
  have a1 : ε * E0 ≤ x / 10000 * E0 := mul_le_mul_of_nonneg_right hε1 hE0
  have a2 : x * m ≤ x * E0 := mul_le_mul_of_nonneg_left hm hx0
  have a3 : 0 ≤ x * E0 := mul_nonneg hx0 hE0
  linarith

/-- Non-adjacent pairs under `P_Lap` from the `P₀` bound, the transfer and the first moments. -/
theorem far_lap_alg {x ε ν1 E20 A0 AL E1L E2L : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ x / 10000) (hν1 : 0 ≤ ν1) (hE20 : 0 ≤ E20)
    (h5 : 5 * ε ≤ x * (ν1 * E20) / 1000) (hA : A0 ≤ (1 + 3 * x) * ν1 * E20)
    (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε) (hE1 : (1 - 3 * x) * ν1 ≤ E1L)
    (hE2 : (1 - x / 1000) * E20 ≤ E2L) : AL ≤ (1 + 8 * x) * E1L * E2L := by
  have hQ : 0 ≤ ν1 * E20 := mul_nonneg hν1 hE20
  have hxx : x * x ≤ x / 100 := by nlinarith
  have hεx : x * ε ≤ x * (x / 10000) := mul_le_mul_of_nonneg_left hε1 hx0
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * ((1 + 3 * x) * ν1 * E20) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have hc1 : (1 + 2 * ε) * (1 + 3 * x) ≤ 1 + 31 / 10 * x := by nlinarith
  have a2 : (1 + 2 * ε) * ((1 + 3 * x) * ν1 * E20) ≤ (1 + 31 / 10 * x) * (ν1 * E20) := by
    have := mul_le_mul_of_nonneg_right hc1 hQ
    nlinarith
  have hAL' : AL ≤ (1 + 31 / 10 * x + x / 1000) * (ν1 * E20) := by nlinarith
  have b1 : 0 ≤ (1 - 3 * x) * ν1 := mul_nonneg (by linarith) hν1
  have b2 : 0 ≤ (1 - x / 1000) * E20 := mul_nonneg (by linarith) hE20
  have b3 : (1 - 3 * x) * ν1 * ((1 - x / 1000) * E20) ≤ E1L * E2L :=
    mul_le_mul hE1 hE2 b2 (b1.trans hE1)
  have hc : 1 + 31 / 10 * x + x / 1000 ≤ (1 + 8 * x) * (1 - 3 * x) * (1 - x / 1000) := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx), mul_nonneg (mul_nonneg hx0 hx0) hx0]
  have b4 := mul_le_mul_of_nonneg_right hc hQ
  have b5 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ 1 + 8 * x)
  nlinarith [hAL', b4, b5]

/-- Adjacent pairs under `P_Lap` from the `P₀` bound and the transfer. -/
theorem adj_lap_alg {x ε lN ν1 E20 A0 AL E2L : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 100)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ x / 10000) (hlN : (10 : ℝ) ^ 5 ≤ lN) (hν1 : 0 ≤ ν1)
    (hE20 : 0 ≤ E20) (h5 : 5 * ε ≤ x * (ν1 * E20) / 1000)
    (hA : A0 ≤ 20000 * lN ^ 3 * (ν1 * E20)) (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε)
    (hE2 : (1 - x / 1000) * E20 ≤ E2L) : AL ≤ lN ^ 4 * (ν1 * E2L) := by
  have hlN0 : 0 ≤ lN := by linarith
  have hQ : 0 ≤ ν1 * E20 := mul_nonneg hν1 hE20
  have hl3 : 0 ≤ lN ^ 3 := pow_nonneg hlN0 3
  have h1 : 1 ≤ lN ^ 3 := one_le_pow₀ (by linarith)
  have hE2' : E20 ≤ 11 / 10 * E2L := by
    have hE2nn : 0 ≤ E2L := le_trans (mul_nonneg (by linarith) hE20) hE2
    nlinarith [mul_nonneg (sub_nonneg.2 hx) hE20]
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * (20000 * lN ^ 3 * (ν1 * E20)) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have a2 : (1 + 2 * ε) * (20000 * lN ^ 3 * (ν1 * E20)) ≤ 20001 * lN ^ 3 * (ν1 * E20) := by
    have : 2 * ε * (20000 * lN ^ 3 * (ν1 * E20)) ≤ lN ^ 3 * (ν1 * E20) := by
      have hε' : 2 * ε ≤ 1 / 20000 := by linarith
      nlinarith [mul_nonneg hl3 hQ, mul_le_mul_of_nonneg_right hε' (mul_nonneg hl3 hQ)]
    linarith
  have a3 : 5 * ε ≤ lN ^ 3 * (ν1 * E20) := by
    have : x * (ν1 * E20) / 1000 ≤ lN ^ 3 * (ν1 * E20) := by
      nlinarith [mul_nonneg hl3 hQ, mul_le_mul_of_nonneg_right h1 hQ,
        mul_le_mul_of_nonneg_right hx hQ]
    linarith
  have a4 : AL ≤ 20002 * lN ^ 3 * (ν1 * E20) := by linarith
  have a5 : ν1 * E20 ≤ 11 / 10 * (ν1 * E2L) := by
    linarith [mul_le_mul_of_nonneg_left hE2' hν1]
  have a6 : 20002 * lN ^ 3 * (ν1 * E20) ≤ 20002 * lN ^ 3 * (11 / 10 * (ν1 * E2L)) :=
    mul_le_mul_of_nonneg_left a5 (by linarith)
  have hE2L0 : 0 ≤ ν1 * E2L := by
    have : 0 ≤ E2L := le_trans (mul_nonneg (by linarith) hE20) hE2
    exact mul_nonneg hν1 this
  have a7 : 22003 * lN ^ 3 * (ν1 * E2L) ≤ lN ^ 4 * (ν1 * E2L) := by
    have : 22003 * lN ^ 3 ≤ lN ^ 4 := by nlinarith [mul_nonneg hl3 (sub_nonneg.2 hlN)]
    exact mul_le_mul_of_nonneg_right this hE2L0
  nlinarith [a4, a6, a7, mul_nonneg hl3 hE2L0]

/-- `E_sk` under `P_Lap` from the `P₀` bound and the transfer. -/
theorem esk_lap_alg {ε L9 ν A0 AL : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (h5 : 5 * ε ≤ L9 * ν / 4) (hL9ν : 0 ≤ L9 * ν) (hA : A0 ≤ L9 * ν / 2)
    (hAL : AL ≤ (1 + 2 * ε) * A0 + 5 * ε) : AL ≤ L9 * ν := by
  have a1 : (1 + 2 * ε) * A0 ≤ (1 + 2 * ε) * (L9 * ν / 2) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hε1 hL9ν, a1, hAL, h5]

/-- First moment under `P_Lap` from the `P₀` first moment and the transfer. -/
theorem first_lap_alg {x ε ν E0 EL : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (hν : 0 ≤ ν)
    (hε1 : ε ≤ x / 10000) (hε2 : ε ≤ x * ν / 100000) (hP : |E0 - ν| ≤ 2 * x * ν)
    (ht : |EL - E0| ≤ 2 * ε * E0 + 5 * ε) : |EL - ν| ≤ 3 * x * ν := by
  have hxν : x * ν ≤ ν / 100 := by
    have := mul_le_mul_of_nonneg_right hx hν
    linarith
  have hxν0 : 0 ≤ x * ν := mul_nonneg hx0 hν
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  have hE0 : ν / 2 ≤ E0 := by linarith
  have hE00 : 0 ≤ E0 := by linarith
  have hrel := lap_rel_close hx0 hε1 (by linarith) hE0 hE00 ht
  obtain ⟨hr1, hr2⟩ := abs_le.1 hrel
  have h3 : x / 1000 * E0 ≤ x / 1000 * (2 * ν) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> linarith


/-- Lower bound `ν₂(a) ≥ L_N(1/3,−0.97)` (Lemma 3.5(3)). -/
theorem L13_le_ν0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      L13 P.N (-0.97) ≤ C.ν0 w := by
  have hL' : EvParams fun P => LargeN P.N := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL
  refine ((nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh).and hL').mono ?_
  rintro P hP ⟨hb, hL⟩ C hCP q₀ hR w hw
  subst hCP
  obtain ⟨hadm, hX0, hz, -, -⟩ := C.root_point hP hL hR.2.2 hw
  obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hX0 hz
  exact b3.trans b4

/-- Eventual relations between the tail `ε = L_N(1/3,−5/2)` and the other scales (with room
`1000`). -/
theorem root_tail_numeric : EvParams fun P =>
    1000 * L13 P.N (-5 / 2) ≤ exp (-31 * P.llN ^ 2) * L13 P.N (-1.94) ∧
    1000 * L13 P.N (-5 / 2) ≤ L13 P.N (-0.90) * L13 P.N (-0.97) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_L13_le_exp_loglog_mul 40 (a := -5 / 2) (b := -1.94) (by norm_num),
    eventually_exp_loglog_le (a := 1) (η := 1 / 1000) (by norm_num) (by norm_num),
    eventually_const_mul_L13_le 1000 (a := -5 / 2) (b := -1.87) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN
  unfold Params.llN
  have hy0 : 0 ≤ log (log (P.N : ℝ)) ^ 2 := sq_nonneg _
  generalize log (log (P.N : ℝ)) ^ 2 = y at hy0 h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · have h9 : exp (-40 * y) = exp (-31 * y) * exp (-9 * y) := by
      rw [← exp_add]; congr 1; ring
    have h10 : exp (-9 * y) ≤ 1 / 1000 := (exp_le_exp.2 (by linarith)).trans h2
    have hL0 : 0 ≤ L13 P.N (-1.94) := (exp_pos _).le
    have e1 : exp (-40 * y) ≤ exp (-31 * y) / 1000 := by
      rw [h9]; nlinarith [mul_le_mul_of_nonneg_left h10 (exp_pos (-31 * y)).le]
    nlinarith [mul_le_mul_of_nonneg_right e1 hL0]
  · calc 1000 * L13 P.N (-5 / 2) ≤ L13 P.N (-1.87) := h3
      _ = L13 P.N (-0.90) * L13 P.N (-0.97) := by rw [L13_mul]; norm_num

/-- Continuity of `ν` from `z₀ ≈ M a^d` to the tuned density `ν₂(a)` (Lemma 3.5(3)). -/
theorem abs_nu_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 : ℕ,
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 - C.ν0 w| ≤ exp (-28 * P.llN ^ 2) * C.ν0 w := by
  have hL' : EvParams fun P => LargeN P.N := by
    refine EvParams.of_eventually ?_
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL
  refine ((abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and hL').mono ?_
  rintro P hP ⟨hcont, hL⟩ C hCP q₀ hR w hw z0 hz0
  subst hCP
  obtain ⟨hadm, hX0, hz, -, -⟩ := C.root_point hP hL hR.2.2 hw
  exact hcont _ _ hadm _ hX0 hz (z0 : ℝ) hz0

/-- `avgW` is within `1.1 e^{−27(ln ln N)²} ν₂(a)` of `ν₂(a)` under the hypotheses of
Lemma 3.5(4)(a) with `z₀ ≈ M a^d`. -/
theorem abs_avgW_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ z0 R mAP : ℕ,
      APAsympHyp P (C.tuned0 w).2 (C.tuned0 w).1 z0 R mAP →
      |(z0 : ℝ) - (P.M : ℝ) * (w.1 : ℝ) ^ P.d| ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w.1 : ℝ) ^ P.d) →
      |avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 mAP R - C.ν0 w| ≤
        11 / 10 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_avgW_sub_nu_le hC).and ((abs_nu_sub_ν0_le hC).and root_moment_small_numeric)).mono ?_
  rintro P hP ⟨h4a, hnu, hs1, hs2, -⟩ C hCP q₀ hR w hw z0 R mAP hA hz0
  have h1 := h4a _ _ z0 R mAP hA
  have h2 := hnu C hCP q₀ hR w hw z0 hz0
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have he28 := exp_28_le hs2
  exact avg_alg (exp_pos _).le hs1 (exp_pos _).le he28 hν0 h1 h2

/-! #### The `P₀` moment bounds from the box shifts, and the transfer to `P_Lap` -/

/-- Transfer of a single first moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_X0a_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (C.X0a w) - C.E0 C.Bt (C.X0a w)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (C.X0a w) + 5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w hw
  subst hCP
  exact htr C rfl q₀ hR w hw w hw (fun m _ => (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ))
    (fun m _ => C.wt0_mem hP hL hR.2.2 hw m)

/-- Transfer of a pair moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_X0a_mul_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (fun c => C.X0a w₁ c * C.X0a w₂ c) -
          C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) + 5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w₁ hw₁ w₂ hw₂
  subst hCP
  refine htr C rfl q₀ hR w₁ hw₁ w₂ hw₂
    (fun m n => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1 m : ℝ) *
      (wt (C.tuned0 w₂).2 (C.tuned0 w₂).1 n : ℝ)) (fun m n => ?_)
  have h1 := C.wt0_mem hP hL hR.2.2 hw₁ m
  have h2 := C.wt0_mem hP hL hR.2.2 hw₂ n
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩

open Classical in
/-- Transfer of the `E_sk` moment. -/
theorem abs_E0_LNBt_sub_E0_Bt_Esk0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ q₀,
    C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.LNBt (fun c => if C.Esk0 w c then C.X0a w c else 0) -
          C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0)| ≤
        2 * L13 P.N (-5) * C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) +
          5 * L13 P.N (-5) := by
  refine (abs_E0_LNBt_sub_E0_Bt_le_of_Rq0.and root_moment_small_numeric).mono ?_
  rintro P hP ⟨htr, hs1, hs2, hL, hlog⟩ C hCP q₀ hR w hw
  subst hCP
  have hg : ∀ m n : ℤ, (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) m n ∈ Set.Icc (0 : ℝ) 1 := by
    intro m n
    by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m
    · simp only [ite_eq_left h]
      exact C.wt0_mem hP hL hR.2.2 hw m
    · simp only [ite_eq_right h, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have ht := htr C rfl q₀ hR w hw w hw (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) hg
  have hfun : (fun c => (fun m (_ : ℤ) =>
      if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ m then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 m : ℝ) else 0) (C.f c w.1 w.2) (C.f c w.1 w.2)) =
      fun c => if C.Esk0 w c then C.X0a w c else 0 := by
    funext c
    by_cases h : C.Esk0 w c
    · have h' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 := h
      show (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) : ℝ) else 0) =
        if C.Esk0 w c then C.X0a w c else 0
      rw [ite_eq_left h', ite_eq_left h]
      try rfl
    · have h' : ¬ ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 := h
      show (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ C.f c w.1 w.2 then
        (wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) : ℝ) else 0) =
        if C.Esk0 w c then C.X0a w c else 0
      rw [ite_eq_right h', ite_eq_right h]
  rw [← hfun]
  exact ht

/-- `P₀` first moment: `|E[X_a^{(0)}] − ν₂(a)| ≤ 2e^{−27(ln ln N)²}ν₂(a)` (PDF p. 37),
from the box shift along `3∑ wₛ X^s(−Y)^{d−s}` (`exists_idShift_boxGeom_APAsympHyp`,
`E0_Bt_le_of_avgBox_le/lower`),
Lemma 3.5(4)(a) and Lemma 3.5(3) pointwise on the core, `box_window` and the core tail. -/
theorem abs_E0_Bt_X0a_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 C.Bt (C.X0a w) - C.ν0 w| ≤ 2 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_avgW_sub_ν0_le hC).and (exists_idShift_boxGeom_APAsympHyp.and
      (E0_Bt_le_of_avgBox_le.and
    (le_E0_Bt_of_le_avgBox.and (X0a_le_one_of_mem_Rq0.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hav, hdir, hup, hlo, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR w hw
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w hw
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have hν97 := hνl C rfl q₀ hR w hw
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
  have hL194 : L13 C.P.N (-1.94) ≤ C.ν0 w :=
    (L13_mono_of_nonneg hlam (by norm_num)).trans hν97
  have hL0 : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hε_rel : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w / 100000 := by
    have a := mul_le_mul he31 hL194 hL0 (by positivity)
    linarith
  have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
    unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
  have hε_abs : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
    have a := mul_le_mul he31 hL1 hL0 (by positivity)
    linarith
  have hxν0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w := mul_nonneg hx0 hν0
  have hxν : exp (-27 * C.P.llN ^ 2) * C.ν0 w ≤ C.ν0 w / 100 := by
    have := mul_le_mul_of_nonneg_right hs1 hν0
    linarith
  have hη0 := boxEta_nonneg C.d w.1 (-w.2) W₀
  have hρ0 := boxRho_nonneg C.d w.1 (-w.2) W₀ Rmin
  have hθ' : boxEta C.d w.1 (-w.2) W₀ + boxRho C.d w.1 (-w.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  have hpt : ∀ c ∈ C.Bcore,
      (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀ ≤
        C.avgBox C.d W₀ (fun v => v) (C.X0a w) c ∧
      C.avgBox C.d W₀ (fun v => v) (C.X0a w) c ≤
        (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀ := by
    intro c hc
    obtain ⟨z0, hz0, hwin, hzz⟩ := hgood c hc
    rw [C.avgBox_X0a C.d W₀ (fun v => v) w 3 z0 c hz0 (fun v _ => C.id_S1 w v)]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
        (1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w ≤ winAvg (fun z : ℤ =>
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1
          ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R ≤
          (1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w := by
      intro R h1 h2
      have hA := abs_le.1 (hav C rfl q₀ hR w hw z0 R 3 (hwin R h1 h2) hzz)
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1
          ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w).2 (C.tuned0 w).1 z0 3 R := rfl
      rw [e]
      constructor <;> linarith [hA.1, hA.2]
    have hbw := box_window C.d w.1 (-w.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw _)
      ((1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w)
      ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w)
      (mul_nonneg (by linarith) hν0) hwin'
    obtain ⟨hbu, hbl⟩ := hbw
    constructor
    · have h := box_lo_alg hx0 hs1 (le_refl ((1 - 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w))
        (mul_nonneg (by linarith) hν0) hθ' hbl
      have hc' := mul_le_mul_of_nonneg_right (box_coef_lo hx0) hν0
      linarith
    · have h := box_up_alg hx0 hs1 (le_refl ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w))
        (mul_nonneg (by linarith) hν0) hθ' hbu
      have hc' := mul_le_mul_of_nonneg_right (box_coef_up hx0 hs1) hν0
      linarith
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, C.X0a w x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨C.X0a_nonneg w x, hX1 C rfl q₀ hR w hw x⟩
  -- upper bound
  have hU := hup C rfl hR.1 C.d W₀ Δ (fun v => v) hOK (C.X0a w) hΦ
    (fun _ => (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀)
    (fun _ => add_nonneg (mul_nonneg (by linarith) hν0) hη0)
    (fun c hc => (hpt c hc).2)
  rw [C.E0_const hZ] at hU
  have hU' : C.E0 C.Bt (C.X0a w) ≤ (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
      ((1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w +
        2 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hup' := first_up_alg hx0 hs1 hν0 he31 he310 (by linarith) (by linarith) hU'
  -- lower bound
  have hk : 0 ≤ (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀ := by
    linarith
  have hLo := hlo C rfl hR.1 C.d W₀ Δ (fun v => v) hOK (C.X0a w) hΦ _ hk
    (fun c hc => (hpt c hc).1)
  have h1x : 0 ≤ 1 - 6 / 5 * exp (-27 * C.P.llN ^ 2) := by linarith
  have hk' : (1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w *
        (1 - (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀)) -
        (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀) ≤
      ((1 - 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w - boxEta C.d w.1 (-w.2) W₀) *
        (1 - L13 C.P.N (-5 / 2)) - L13 C.P.N (-5 / 2) := by
    nlinarith [mul_nonneg (mul_nonneg h1x hν0) hη0, mul_nonneg hη0 hε0]
  have hLo' := le_trans (mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤
    1 - exp (-31 * C.P.llN ^ 2))) hLo
  have hlo' := first_lo_alg hx0 hs1 hν0 he31 he310 (by linarith) (by linarith) (by linarith) hLo'
  rw [abs_le]
  constructor <;> linarith

/-- Sharp first moment under both laws: `|E[X_a^{(0)}] − ν₂(a)| ≤ 3e^{−27(ln ln N)²}ν₂(a)`
(`P₀` by `abs_E0_Bt_X0a_sub_ν0_le`, `P_Lap` by the transfer Lemma 4.2(3)(c)). -/
theorem abs_E0_U0_X0a_sub_ν0_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      |C.E0 (C.U0 lap) (C.X0a w) - C.ν0 w| ≤ 3 * exp (-27 * P.llN ^ 2) * C.ν0 w := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric)))).mono ?_
  rintro P hP ⟨h0, htr, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w hw
  subst hCP
  have hP0 := h0 C rfl q₀ hR w hw
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    have h2 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w := mul_nonneg hx0 hν0
    obtain ⟨hP1, hP2⟩ := abs_le.1 hP0
    rw [abs_le]
    constructor <;> linarith
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have ht := htr C rfl q₀ hR w hw
    have hν97 := hνl C rfl q₀ hR w hw
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL194 : L13 C.P.N (-1.94) ≤ C.ν0 w :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97
    have hL0 : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hε_rel : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w / 100000 := by
      have a := mul_le_mul he31 hL194 hL0 (by positivity)
      linarith
    have hε_abs : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0 (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    exact first_lap_alg hx0 hs1 hν0 (by linarith) (by linarith) hP0 ht

/-- **L4.4(2) step (first moment)** (PDF p. 37): shifting `c̃⁽¹⁾` by
`3∑ w_s X^s(−Y)^{d−s}` (`m_AP = 3`, `w ∼ Unif([−W₀,W₀]^{d+1})`, Proposition 2.4), Lemma 3.5(4)(a)
gives
`E[X_a^{(0)}] = (1 + O(e^{−27(ln ln N)²}))ν(M a^d; y_{2,a}, u_{2,a})`. -/
theorem E0_U0_X0a_bounds (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      (1 - exp (-26 * P.llN ^ 2)) * C.ν0 w ≤ C.E0 (C.U0 lap) (C.X0a w) ∧
      C.E0 (C.U0 lap) (C.X0a w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.ν0 w := by
  refine ((abs_E0_U0_X0a_sub_ν0_le hC).and root_moment_small_numeric).mono ?_
  rintro P hP ⟨hfs, hs1, hs2, -⟩ C hCP q₀ hR lap w hw
  have h := hfs C hCP q₀ hR lap w hw
  obtain ⟨hl, hr⟩ := abs_le.1 h
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have h27 := exp_27_le hs2
  have k := mul_le_mul_of_nonneg_right h27 hν0
  have k2 := mul_nonneg (exp_pos (-26 * P.llN ^ 2)).le hν0
  have k3 := mul_nonneg (exp_pos (-27 * P.llN ^ 2)).le hν0
  constructor <;> linarith

theorem PolyCtx.avgBox_pair_zero (C : PolyCtx) (n W₀ : ℕ) (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (w₁ w₂ : ℤ × ℤ) (c : C.Vec) (h : ∀ v ∈ boxZ n W₀, C.X0a w₁ (c + sh v) = 0) :
    C.avgBox n W₀ sh (fun c => C.X0a w₁ c * C.X0a w₂ c) c = 0 := by
  unfold PolyCtx.avgBox
  rw [Finset.sum_eq_zero (fun v hv => by
    show C.X0a w₁ (c + sh v) * C.X0a w₂ (c + sh v) = 0
    rw [h v hv, zero_mul]), zero_div]

/-- `P₀` bound for non-adjacent pairs (PDF p. 37): shifting by `σ(b₂X − a₂Y)·Q` fixes `f(a₂)`
and moves `f(a₁)` by `m₂·S_{d−1}(q)`; Lemma 3.5(4)(a) gives
`E[X_{a₁}X_{a₂}] ≤ (1 + 3x)ν₂(a₁)E[X_{a₂}]` with `x = e^{−27(ln ln N)²}`. -/
theorem E0_Bt_X0a_mul_le_of_not_adjBins (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ →
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + 3 * exp (-27 * P.llN ^ 2)) * C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((abs_avgW_sub_ν0_le hC).and
    (exists_pairSh_boxGeom_APAsympHyp.and (E0_Bt_le_of_avgBox_le.and (X0a_le_one_of_mem_Rq0.and
    ((L13_le_ν0 hC).and (root_moment_small_numeric.and root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hf0, hav, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR
    w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hd : C.d = (C.d - 1) + 1 := by omega
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => C.X0a w₁ c * C.X0a w₂ c) x ∈ Set.Icc (0 : ℝ) 1 := fun c =>
    ⟨mul_nonneg (C.X0a_nonneg _ _) (C.X0a_nonneg _ _),
      (mul_le_of_le_one_left (C.X0a_nonneg _ _) (hX1 C rfl q₀ hR w₁ hw₁ c)).trans
        (hX1 C rfl q₀ hR w₂ hw₂ c)⟩
  have hν1 : 0 ≤ C.ν0 w₁ := nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg (C.d - 1) w₁.1 (-w₁.2) W₀
  have hθ' : boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ + boxRho (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  have hpt : ∀ c ∈ C.Bcore, C.avgBox (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1))
        (fun c => C.X0a w₁ c * C.X0a w₂ c) c ≤
      (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ * C.X0a w₂ c +
        boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
    intro c hc
    by_cases hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2
    · rw [C.avgBox_pair_zero (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ c
        ((hgood c hc).2 hdv)]
      exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) hν1) (C.X0a_nonneg _ _)) hη0
    obtain ⟨z0, hz0, hwin, hzz⟩ := (hgood c hc).1 hdv
    rw [C.avgBox_pair (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ (pairM w₁ w₂) z0 c hz0
      (fun v _ => C.pairSh_S1 (C.d - 1) hd w₁ w₂ v) (fun v _ => C.pairSh_S2 (C.d - 1) hd w₁ w₂ v)]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
        0 ≤ winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ≤
          (1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ := by
      intro R h1 h2
      have hA := abs_le.1 (hav C rfl q₀ hR w₁ hw₁ z0 R (pairM w₁ w₂) (hwin R h1 h2) hzz)
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) R := rfl
      refine ⟨winAvg_nonneg (fun z => (C.wt0_mem hP hL hR.2.2 hw₁ _).1) R, ?_⟩
      rw [e]
      linarith [hA.2]
    have hbw := box_window (C.d - 1) w₁.1 (-w₁.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw₁ _) 0
      ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁) le_rfl hwin'
    have h := box_up_alg hx0 hs1 (le_refl ((1 + 11 / 10 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁))
      (mul_nonneg (by linarith) hν1) hθ' hbw.1
    have hc' := mul_le_mul_of_nonneg_right (box_coef_up hx0 hs1) hν1
    have hX2 := hX1 C rfl q₀ hR w₂ hw₂ c
    have hX20 := C.X0a_nonneg w₂ c
    have h' : boxEf (C.d - 1) W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * boxS (C.d - 1) w₁.1 (-w₁.2) v) : ℝ)) ≤
        (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ +
          boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h' hX20, mul_le_of_le_one_left hη0 hX2]
  have hU := hup C rfl hR.1 (C.d - 1) W₀ Δ (C.pairSh w₁ w₂ (C.d - 1)) hOK
    (fun c => C.X0a w₁ c * C.X0a w₂ c) hΦ
    (fun c => (1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ * C.X0a w₂ c +
      boxEta (C.d - 1) w₁.1 (-w₁.2) W₀)
    (fun c => add_nonneg (mul_nonneg (mul_nonneg (by linarith) hν1) (C.X0a_nonneg _ _)) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_add, C.E0_const_mul, C.E0_const hZ] at hU
  have hν97₁ := hνl C rfl q₀ hR w₁ hw₁
  have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
  have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
  have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
    have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [this]
    exact mul_le_mul hν97₁ hν97₂ hL0 hν1
  have hE2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₂ ≤ C.E0 C.Bt (C.X0a w₂) := by
    have := (abs_le.1 (hf0 C rfl q₀ hR w₂ hw₂)).1
    linarith
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hT1 : 100 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2) ≤
      exp (-31 * C.P.llN ^ 2) * L13 C.P.N (-1.94) := by
    have := mul_nonneg he310 hL0'
    linarith
  have hε := eps_rel_alg hx0 hs1 he31 he310 hT1 hLL hν1 hν2 hE2
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hU' : C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        ((1 + 6 / 5 * exp (-27 * C.P.llN ^ 2)) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) +
          2 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hE := far_up_alg hx0 hs1 he31 he310 hQ hε (by linarith) hU'
  exact hE.trans (le_of_eq (by ring))

/-- **L4.4(2) step (non-adjacent bins)** (PDF p. 37): for distinct `a₁, a₂` with
`|α − β| ≥ 2`, `m₂ = 3|b₂a₁ − a₂b₁|` is free of `S_bad`, `H/X₀ ≥ L_N(1/3,−0.195)`, and
Lemma 3.5(4)(a) gives `E[X_{a₁}X_{a₂}] ≤ (1 + 8e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`
(`P₀` by `E0_Bt_X0a_mul_le_of_not_adjBins`; `P_Lap` by the transfer). -/
theorem E0_U0_X0a_mul_le_of_not_adjBins (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₁ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, w₁ ≠ w₂ →
        ¬ AdjBins (P.slopeBin w₁) (P.slopeBin w₂) →
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (1 + 8 * exp (-27 * P.llN ^ 2)) * C.E0 (C.U0 lap) (C.X0a w₁) *
            C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((abs_E0_U0_X0a_sub_ν0_le hC).and
    ((E0_Bt_X0a_mul_le_of_not_adjBins hC).and (abs_E0_LNBt_sub_E0_Bt_X0a_mul_le.and
    (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and (root_tail_numeric)))))))).mono ?_
  rintro P hP ⟨hf0, hfs, hfar, htp, htx, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR
    lap w₁ hw₁ w₂ hw₂ hne hna
  subst hCP
  have hP0 := hfar C rfl q₀ hR w₁ hw₁ w₂ hw₂ hne hna
  have hν1 : 0 ≤ C.ν0 w₁ := nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    exact le_one_add_eight_mul_of_abs_sub_le hx0 hs1 hP0 hE20 hν1 (hf0 C rfl q₀ hR w₁ hw₁)
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have h1L := hfs C rfl q₀ hR true w₁ hw₁
    rw [hU] at h1L
    have hTp := htp C rfl q₀ hR w₁ hw₁ w₂ hw₂
    have hT2 := htx C rfl q₀ hR w₂ hw₂
    have hν97₁ := hνl C rfl q₀ hR w₁ hw₁
    have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
      have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [this]
      exact mul_le_mul hν97₁ hν97₂ hL0 hν1
    have hL194₂ : L13 C.P.N (-1.94) ≤ C.ν0 w₂ :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97₂
    -- sizes of the tails
    have hεA : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ / 100000 := by
      have a := mul_le_mul he31 hL194₂ hL0' (by positivity)
      linarith
    have hεB : L13 C.P.N (-5 / 2) ≤
        exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) / 100000 := by
      have a := mul_le_mul he31 hLL hL0' (by positivity)
      linarith
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    -- the first moment of `X_{a₂}` and the relative transfer
    have hP2 := hf0 C rfl q₀ hR w₂ hw₂
    obtain ⟨hP21, hP22⟩ := abs_le.1 hP2
    have hxν2 : exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ ≤ C.ν0 w₂ / 100 := by
      have := mul_le_mul_of_nonneg_right hs1 hν2
      linarith
    have hxν20 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ := mul_nonneg hx0 hν2
    have hm : C.ν0 w₂ / 2 ≤ C.E0 C.Bt (C.X0a w₂) := by linarith
    have hrel := lap_rel_close hx0 (by linarith) (by linarith) hm hE20 hT2
    obtain ⟨hrel1, hrel2⟩ := abs_le.1 hrel
    have hE2L : (1 - exp (-27 * C.P.llN ^ 2) / 1000) * C.E0 C.Bt (C.X0a w₂) ≤
        C.E0 C.LNBt (C.X0a w₂) := by linarith
    have hE1L : (1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₁ ≤ C.E0 C.LNBt (C.X0a w₁) := by
      have := (abs_le.1 h1L).1
      linarith
    have hν12 : C.ν0 w₁ * C.ν0 w₂ ≤ 2 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
      have h := mul_le_mul_of_nonneg_left (show C.ν0 w₂ ≤ 2 * C.E0 C.Bt (C.X0a w₂) by linarith)
        hν1
      linarith
    have hxQ : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) :=
      mul_nonneg hx0 (mul_nonneg hν1 hν2)
    have hxQ0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg hx0 (mul_nonneg hν1 hE20)
    have h5' : 5 * L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) *
        (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) / 1000 := by
      have := mul_le_mul_of_nonneg_left hν12 hx0
      linarith
    have hAL := (abs_le.1 hTp).2
    exact far_lap_alg hx0 hs1 hε50 (by linarith) hν1 hE20 h5' hP0 (by linarith) hE1L hE2L

/-- `P₀` bound for adjacent pairs (PDF p. 37): Lemma 3.5(4)(b) with `u′ = 2` along the pair
shift gives `E[X_{a₁}X_{a₂}] ≤ 20000 (ln N)³ ν₂(a₁) E[X_{a₂}]`. -/
theorem E0_Bt_X0a_mul_le_of_adjPartners (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ →
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          20000 * (log P.N) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((lemma_3_5_4b hC.pnt hC.brunTitchmarsh).and
    ((abs_nu_sub_ν0_le hC).and (exists_pairSh_boxGeom_APHyp.and (E0_Bt_le_of_avgBox_le.and
    (X0a_le_one_of_mem_Rq0.and ((L13_le_ν0 hC).and (root_moment_small_numeric.and
    (root_tail_numeric))))))))).mono ?_
  rintro P hP ⟨hf0, h4b, hnu, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP
    q₀ hR w₂ hw₂ w₁ hw₁
  subst hCP
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ :=
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w₂ hw₂ w₁ hw₁
  obtain ⟨hn1, ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hd : C.d = (C.d - 1) + 1 := by omega
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => C.X0a w₁ c * C.X0a w₂ c) x ∈ Set.Icc (0 : ℝ) 1 := fun c =>
    ⟨mul_nonneg (C.X0a_nonneg _ _) (C.X0a_nonneg _ _),
      (mul_le_of_le_one_left (C.X0a_nonneg _ _) (hX1 C rfl q₀ hR w₁ hw₁R c)).trans
        (hX1 C rfl q₀ hR w₂ hw₂ c)⟩
  have hν1 : 0 ≤ C.ν0 w₁ := nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have he28 := exp_28_le hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 / 2 := by
    have := (exp_pos (-28 * C.P.llN ^ 2)).le
    linarith
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg (C.d - 1) w₁.1 (-w₁.2) W₀
  have hθ' : boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ + boxRho (C.d - 1) w₁.1 (-w₁.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw₁R
  have hu10 : 10 ≤ (C.tuned0 w₁).1 := by
    have := (le_max_left (10 : ℝ) _).trans hadm.2.2.1
    exact_mod_cast this
  have hu_le : ((C.tuned0 w₁).1 : ℝ) ≤ log (C.P.N : ℝ) := by
    have h4u := hadm.2.2.2.2.1
    have hU := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlog)
    linarith
  have hu1 : (1 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by
    have : (10 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by exact_mod_cast hu10
    linarith
  have hs : sqrt ((C.tuned0 w₁).1 : ℝ) ≤ log (C.P.N : ℝ) := by
    calc sqrt ((C.tuned0 w₁).1 : ℝ) ≤ sqrt (((C.tuned0 w₁).1 : ℝ) ^ 2) :=
          sqrt_le_sqrt (by nlinarith)
      _ = ((C.tuned0 w₁).1 : ℝ) := sqrt_sq (by linarith)
      _ ≤ _ := hu_le
  have hlog_y : log ((C.tuned0 w₁).2 : ℝ) ≤ log (C.P.N : ℝ) := log_le_log (by linarith) hyN
  have hlog_y0 : 0 ≤ log ((C.tuned0 w₁).2 : ℝ) := log_nonneg hy1
  have hlN0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := by linarith
  have hpt : ∀ c ∈ C.Bcore, C.avgBox (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1))
        (fun c => C.X0a w₁ c * C.X0a w₂ c) c ≤
      9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ * C.X0a w₂ c +
        boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
    intro c hc
    by_cases hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2
    · rw [C.avgBox_pair_zero (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ c
        ((hgood c hc).2 hdv)]
      exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlN0 3)) hν1)
        (C.X0a_nonneg _ _)) hη0
    obtain ⟨z0, hz0, hAP, hwin, hzz⟩ := (hgood c hc).1 hdv
    rw [C.avgBox_pair (C.d - 1) W₀ (C.pairSh w₁ w₂ (C.d - 1)) w₁ w₂ (pairM w₁ w₂) z0 c hz0
      (fun v _ => C.pairSh_S1 (C.d - 1) hd w₁ w₂ v) (fun v _ => C.pairSh_S2 (C.d - 1) hd w₁ w₂ v)]
    have hnz := hnu C rfl q₀ hR w₁ hw₁R z0 hzz
    have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 := nu_nonneg _ _ _
    have hnz2 : nu (z0 : ℝ) (C.tuned0 w₁).2 (C.tuned0 w₁).1 ≤ 3 / 2 * C.ν0 w₁ := by
      have := (abs_le.1 hnz).2
      nlinarith [mul_nonneg (sub_nonneg.2 he28') hν1]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ (C.d - 1) w₁.1 (-w₁.2) W₀ →
        0 ≤ winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ∧
        winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R ≤
          7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ := by
      intro R h1 h2
      obtain ⟨hR1', h6, hH⟩ := hwin R h1 h2
      have hb4 := h4b _ _ z0 R (pairM w₁ w₂) 2 hAP (by norm_num) (by omega) hR1' h6 hH
      have hA9 := adj_pt_alg hb4 (sqrt_nonneg _) hs hlog_y0 hlog_y hnz0 hnz2
      have e : winAvg (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
          ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ)) R =
          avgW (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 (pairM w₁ w₂) R := rfl
      refine ⟨winAvg_nonneg (fun z => (C.wt0_mem hP hL hR.2.2 hw₁R _).1) R, ?_⟩
      rw [e]
      exact hA9
    have hH0 : 0 ≤ 7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlN0 3)) hν1
    have hbw := box_window (C.d - 1) w₁.1 (-w₁.2) W₀ hn1 ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * z) : ℝ))
      (fun z => C.wt0_mem hP hL hR.2.2 hw₁R _) 0 (7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁)
      le_rfl hwin'
    have h := box_up_alg hx0 hs1 (le_refl (7290 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁)) hH0 hθ' hbw.1
    have hX2 := hX1 C rfl q₀ hR w₂ hw₂ c
    have hX20 := C.X0a_nonneg w₂ c
    have hQ0 : 0 ≤ log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ := mul_nonneg (pow_nonneg hlN0 3) hν1
    have hxs : exp (-27 * C.P.llN ^ 2) / 100 ≤ 1 / 10000 := by linarith
    have h' : boxEf (C.d - 1) W₀ (fun v => (wt (C.tuned0 w₁).2 (C.tuned0 w₁).1
        ((z0 : ℤ) + ((pairM w₁ w₂ : ℕ) : ℤ) * boxS (C.d - 1) w₁.1 (-w₁.2) v) : ℝ)) ≤
        9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ := by
      linarith only [h, mul_le_mul_of_nonneg_right hxs hH0, hQ0]
    linarith only [mul_le_mul_of_nonneg_left h' hX20, mul_le_of_le_one_left hη0 hX2]
  have hU := hup C rfl hR.1 (C.d - 1) W₀ Δ (C.pairSh w₁ w₂ (C.d - 1)) hOK
    (fun c => C.X0a w₁ c * C.X0a w₂ c) hΦ
    (fun c => 9720 * log (C.P.N : ℝ) ^ 3 * C.ν0 w₁ * C.X0a w₂ c +
      boxEta (C.d - 1) w₁.1 (-w₁.2) W₀)
    (fun c => add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg hlN0 3)) hν1) (C.X0a_nonneg _ _)) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_add, C.E0_const_mul, C.E0_const hZ] at hU
  have hν97₁ := hνl C rfl q₀ hR w₁ hw₁R
  have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
  have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
  have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
  have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
    have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [this]
    exact mul_le_mul hν97₁ hν97₂ hL0 hν1
  have hE2 : (1 - 2 * exp (-27 * C.P.llN ^ 2)) * C.ν0 w₂ ≤ C.E0 C.Bt (C.X0a w₂) := by
    have := (abs_le.1 (hf0 C rfl q₀ hR w₂ hw₂)).1
    linarith
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hT1 : 100 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2) ≤
      exp (-31 * C.P.llN ^ 2) * L13 C.P.N (-1.94) := by
    have := mul_nonneg he310 hL0'
    linarith
  have hε := eps_rel_alg hx0 hs1 he31 he310 hT1 hLL hν1 hν2 hE2
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hU' : C.E0 C.Bt (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        (9720 * log (C.P.N : ℝ) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) +
          2 * (L13 C.P.N (-5 / 2) + boxEta (C.d - 1) w₁.1 (-w₁.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  exact adj_up_alg hs1 he310 he31 hQ (by linarith) hε hlog hU'

/-- **L4.4(2) step (adjacent bins)** (PDF p. 37): for distinct `a₁, a₂` in adjacent
bins, Lemma 3.5(4)(b) with `u′ = 2` gives `E[X_{a₁}X_{a₂}] ≤ (ln N)^4 ν₂(a₁) E[X_{a₂}]`. -/
theorem E0_U0_X0a_mul_le_of_adjPartners (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap,
      ∀ w₂ ∈ P.Rq0 C.g₀ C.g₁ q₀, ∀ w₁ ∈ P.adjPartners C.g₀ C.g₁ q₀ w₂,
        C.E0 (C.U0 lap) (fun c => C.X0a w₁ c * C.X0a w₂ c) ≤
          (log P.N) ^ 4 * C.ν0 w₁ * C.E0 (C.U0 lap) (C.X0a w₂) := by
  refine ((abs_E0_Bt_X0a_sub_ν0_le hC).and ((E0_Bt_X0a_mul_le_of_adjPartners hC).and
    (abs_E0_LNBt_sub_E0_Bt_X0a_mul_le.and (abs_E0_LNBt_sub_E0_Bt_X0a_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and (root_tail_numeric))))))).mono ?_
  rintro P hP ⟨hf0, hadj, htp, htx, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w₂ hw₂
    w₁ hw₁
  subst hCP
  have hw₁R : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀ :=
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hw₁).1
  have hP0 := hadj C rfl q₀ hR w₂ hw₂ w₁ hw₁
  have hν1 : 0 ≤ C.ν0 w₁ := nu_nonneg _ _ _
  have hν2 : 0 ≤ C.ν0 w₂ := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hE20 : 0 ≤ C.E0 C.Bt (C.X0a w₂) := C.E0_nonneg fun _ _ => C.X0a_nonneg _ _
  have hQ : 0 ≤ C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂) := mul_nonneg hν1 hE20
  have hlN : (10 : ℝ) ^ 5 ≤ log (C.P.N : ℝ) := hlog
  have hlN0 : (0 : ℝ) ≤ log (C.P.N : ℝ) := by linarith
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    have h3 : 0 ≤ log (C.P.N : ℝ) ^ 3 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg (pow_nonneg hlN0 3) hQ
    have h4 : 20000 * log (C.P.N : ℝ) ^ 3 ≤ log (C.P.N : ℝ) ^ 4 := by
      nlinarith [mul_nonneg (pow_nonneg hlN0 3) (sub_nonneg.2 hlN), pow_nonneg hlN0 3]
    have := mul_le_mul_of_nonneg_right h4 hQ
    nlinarith [hP0, this]
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have hTp := htp C rfl q₀ hR w₁ hw₁R w₂ hw₂
    have hT2 := htx C rfl q₀ hR w₂ hw₂
    have hν97₁ := hνl C rfl q₀ hR w₁ hw₁R
    have hν97₂ := hνl C rfl q₀ hR w₂ hw₂
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have hL0 : 0 ≤ L13 C.P.N (-0.97) := (exp_pos _).le
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hLL : L13 C.P.N (-1.94) ≤ C.ν0 w₁ * C.ν0 w₂ := by
      have : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [this]
      exact mul_le_mul hν97₁ hν97₂ hL0 hν1
    have hL194₂ : L13 C.P.N (-1.94) ≤ C.ν0 w₂ :=
      (L13_mono_of_nonneg hlam (by norm_num)).trans hν97₂
    have hεA : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ / 100000 := by
      have a := mul_le_mul he31 hL194₂ hL0' (by positivity)
      linarith
    have hεB : L13 C.P.N (-5 / 2) ≤
        exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.ν0 w₂) / 100000 := by
      have a := mul_le_mul he31 hLL hL0' (by positivity)
      linarith
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    have hP2 := hf0 C rfl q₀ hR w₂ hw₂
    obtain ⟨hP21, hP22⟩ := abs_le.1 hP2
    have hxν2 : exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ ≤ C.ν0 w₂ / 100 := by
      have := mul_le_mul_of_nonneg_right hs1 hν2
      linarith
    have hxν20 : 0 ≤ exp (-27 * C.P.llN ^ 2) * C.ν0 w₂ := mul_nonneg hx0 hν2
    have hm : C.ν0 w₂ / 2 ≤ C.E0 C.Bt (C.X0a w₂) := by linarith
    have hrel := lap_rel_close hx0 (by linarith) (by linarith) hm hE20 hT2
    obtain ⟨hrel1, hrel2⟩ := abs_le.1 hrel
    have hE2L : (1 - exp (-27 * C.P.llN ^ 2) / 1000) * C.E0 C.Bt (C.X0a w₂) ≤
        C.E0 C.LNBt (C.X0a w₂) := by linarith
    have hν12 : C.ν0 w₁ * C.ν0 w₂ ≤ 2 * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) := by
      have h := mul_le_mul_of_nonneg_left (show C.ν0 w₂ ≤ 2 * C.E0 C.Bt (C.X0a w₂) by linarith)
        hν1
      linarith
    have hxQ0 : 0 ≤ exp (-27 * C.P.llN ^ 2) * (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) :=
      mul_nonneg hx0 (mul_nonneg hν1 hE20)
    have h5' : 5 * L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) *
        (C.ν0 w₁ * C.E0 C.Bt (C.X0a w₂)) / 1000 := by
      have := mul_le_mul_of_nonneg_left hν12 hx0
      linarith
    have hAL := (abs_le.1 hTp).2
    have := adj_lap_alg hx0 hs1 hε50 (by linarith) hlN hν1 hE20 h5' hP0 (by linarith) hE2L
    exact this.trans (le_of_eq (by ring))

open Classical in
/-- `P₀` bound for `E_sk^{(0)}` (PDF p. 37): Lemma 3.6(3) with `u′ = 1` along the box shift
gives `E[X_a 1_{E_sk}] ≤ L_N(1/3,−0.90)ν₂(a)/2`. -/
theorem E0_Bt_Esk0_X0a_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 P.N (-0.90) * C.ν0 w / 2 := by
  refine ((lemma_3_6_3 hC).and ((abs_nu_sub_ν0_le hC).and (exists_idShift_boxGeom_BadChildHyp.and
    (E0_Bt_le_of_avgBox_le.and (X0a_le_one_of_mem_Rq0.and
    ((L13_le_ν0 hC).and (root_moment_small_numeric.and (root_esk_numeric.and
    root_tail_numeric)))))))).mono ?_
  rintro P hP ⟨h36, hnu, hdir, hup, hX1, hνl, ⟨hs1, hs2, hL, hlog⟩, ⟨hn1, hn2⟩, htn1, htn2⟩
    C hCP q₀ hR w hw
  subst hCP
  obtain ⟨W₀, Δ, Rmin, hgeom, hgood⟩ := hdir C rfl q₀ hR w hw
  obtain ⟨hn1', ha, hb, hgcd, hW4, hR1, hRle, hOK, hθ, hηε⟩ := hgeom
  have hZ : C.Z0 C.Bt ≠ 0 := C.Z0_Bt_pos.ne'
  have hΦ : ∀ x, (fun c => if C.Esk0 w c then C.X0a w c else 0) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro c
    by_cases h : C.Esk0 w c
    · show (if C.Esk0 w c then C.X0a w c else 0) ∈ Set.Icc (0 : ℝ) 1
      rw [ite_eq_left h]
      exact ⟨C.X0a_nonneg w c, hX1 C rfl q₀ hR w hw c⟩
    · show (if C.Esk0 w c then C.X0a w c else 0) ∈ Set.Icc (0 : ℝ) 1
      rw [ite_eq_right h]
      exact ⟨le_rfl, zero_le_one⟩
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have he28 := exp_28_le hs2
  have he28' : exp (-28 * C.P.llN ^ 2) ≤ 1 / 2 := by
    have := (exp_pos (-28 * C.P.llN ^ 2)).le
    linarith
  have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_31_le (sq_nonneg _) hs2
  have he30 : exp (-30 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
    exp_30_le (sq_nonneg _) hs2
  have he310 : 0 ≤ exp (-31 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5 / 2) := (exp_pos _).le
  have hη0 := boxEta_nonneg C.d w.1 (-w.2) W₀
  have hθ' : boxEta C.d w.1 (-w.2) W₀ + boxRho C.d w.1 (-w.2) W₀ Rmin ≤
      exp (-27 * C.P.llN ^ 2) / 100 := hθ.trans he30
  obtain ⟨hadm, hX0, hz, hy1, hyN⟩ := C.root_point hP hL hR.2.2 hw
  have hlog_y : log ((C.tuned0 w).2 : ℝ) ≤ log (C.P.N : ℝ) := log_le_log (by linarith) hyN
  have hlog_y0 : 0 ≤ log ((C.tuned0 w).2 : ℝ) := log_nonneg hy1
  have hL93 : 0 ≤ L13 C.P.N (-0.93) := (exp_pos _).le
  have hT0 : (0 : ℝ) ≤ log (C.P.N : ℝ) + 1 := by linarith
  have hpt : ∀ c ∈ C.Bcore, C.avgBox C.d W₀ (fun v => v)
        (fun c => if C.Esk0 w c then C.X0a w c else 0) c ≤
      12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w + boxEta C.d w.1 (-w.2) W₀ := by
    intro c hc
    obtain ⟨z0, hz0, hwin, hzz⟩ := hgood c hc
    rw [C.avgBox_esk C.d W₀ (fun v => v) w 3 z0 c hz0 (fun v _ => C.id_S1 w v)]
    have hnz := hnu C rfl q₀ hR w hw z0 hzz
    have hnz0 : 0 ≤ nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 := nu_nonneg _ _ _
    have hnz2 : nu (z0 : ℝ) (C.tuned0 w).2 (C.tuned0 w).1 ≤ 3 / 2 * C.ν0 w := by
      have := (abs_le.1 hnz).2
      nlinarith [mul_nonneg (sub_nonneg.2 he28') hν0]
    have hwin' : ∀ R : ℕ, Rmin ≤ R → R ≤ boxRn₀ C.d w.1 (-w.2) W₀ →
        0 ≤ winAvg (fun z : ℤ =>
          (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
            (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0)) R ∧
        winAvg (fun z : ℤ =>
          (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
            (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0)) R ≤
          9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w := by
      intro R h1 h2
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17⟩ :=
        hwin R h1 h2
      have h := h36 hR.1.1.1 _ _ _ _ _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
        k16 k17
      have hS := esk_pt_alg (T := log (C.P.N : ℝ) + 1) hlog_y0 (by linarith only [hlog_y]) hL93
        hnz0 h hnz2
      refine ⟨winAvg_nonneg (fun z => ?_) R, ?_⟩
      · by_cases hc' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z
        · simp only [ite_eq_left hc']
          exact (C.wt0_mem hP hL hR.2.2 hw _).1
        · simp only [ite_eq_right hc', le_refl]
      · exact hS
    have hH0 : 0 ≤ 9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hL93) hν0
    have hbw := box_window C.d w.1 (-w.2) W₀ hn1' ha hb hgcd hW4 Rmin hRle
      (fun z : ℤ =>
        (if ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2, (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z then
          (wt (C.tuned0 w).2 (C.tuned0 w).1 ((z0 : ℤ) + ((3 : ℕ) : ℤ) * z) : ℝ) else 0))
      (fun z => by
        by_cases hc' : ∃ p ∈ C.P.Pbad w.1 w.2 1 (C.tuned0 w).2,
            (p : ℤ) ∣ (z0 : ℤ) + ((3 : ℕ) : ℤ) * z
        · simp only [ite_eq_left hc']
          exact C.wt0_mem hP hL hR.2.2 hw _
        · simp only [ite_eq_right hc', Set.mem_Icc, le_refl, zero_le_one, and_self]) 0
      (9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w) le_rfl hwin'
    have h := box_up_alg hx0 hs1
      (le_refl (9 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w)) hH0 hθ' hbw.1
    have hxs : exp (-27 * C.P.llN ^ 2) / 100 ≤ 1 / 10000 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hxs hH0]
  have hU := hup C rfl hR.1 C.d W₀ Δ (fun v => v) hOK
    (fun c => if C.Esk0 w c then C.X0a w c else 0) hΦ
    (fun _ => 12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w +
      boxEta C.d w.1 (-w.2) W₀)
    (fun _ => add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0) hL93) hν0) hη0)
    (fun c hc => hpt c hc)
  rw [C.E0_const hZ] at hU
  have hν97 := hνl C rfl q₀ hR w hw
  have hε : 100 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2) ≤
      L13 C.P.N (-0.90) * C.ν0 w := by
    have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
    have := mul_le_mul_of_nonneg_left hν97 hL9
    linarith
  have hU' : C.E0 C.Bt (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
      (1 + 2 * exp (-31 * C.P.llN ^ 2)) *
        (12 * (log (C.P.N : ℝ) + 1) * L13 C.P.N (-0.93) * C.ν0 w +
          2 * (L13 C.P.N (-5 / 2) + boxEta C.d w.1 (-w.2) W₀ / 2)) :=
    hU.trans (le_of_eq (by ring))
  have hT0' : (0 : ℝ) ≤ log (C.P.N : ℝ) + 1 := hT0
  exact esk_up_alg hT0' hL93 hν0 he310 (by linarith) (by linarith) hn1 hε hU'

open Classical in
/-- **L4.4(2) step (`E_sk^{(0)}`)** (PDF p. 37): Lemma 3.6(3) with `u′ = 1` gives
`E[X_a^{(0)} 1_{E_sk^{(0)}(a)}] ≤ L_N(1/3,−0.90)ν₂(a)` (`P₀` by `E0_Bt_Esk0_X0a_le`, `P_Lap` by the
transfer). -/
theorem E0_U0_Esk0_X0a_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ q₀, C.RootSetting q₀ → ∀ lap, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      C.E0 (C.U0 lap) (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
        L13 P.N (-0.90) * C.ν0 w := by
  refine ((E0_Bt_Esk0_X0a_le hC).and (abs_E0_LNBt_sub_E0_Bt_Esk0_le.and ((L13_le_ν0 hC).and
    (root_moment_small_numeric.and root_tail_numeric)))).mono ?_
  rintro P hP ⟨hesk, htr, hνl, ⟨hs1, hs2, hL, hlog⟩, htn1, htn2⟩ C hCP q₀ hR lap w hw
  subst hCP
  have hP0 := hesk C rfl q₀ hR w hw
  have hν0 : 0 ≤ C.ν0 w := nu_nonneg _ _ _
  have hL9 : 0 ≤ L13 C.P.N (-0.90) := (exp_pos _).le
  have hL9ν : 0 ≤ L13 C.P.N (-0.90) * C.ν0 w := mul_nonneg hL9 hν0
  cases lap
  · have hU : C.U0 false = C.Bt := by simp [PolyCtx.U0]
    rw [hU]
    linarith
  · have hU : C.U0 true = C.LNBt := by simp [PolyCtx.U0]
    rw [hU]
    have ht := htr C rfl q₀ hR w hw
    have hν97 := hνl C rfl q₀ hR w hw
    have hlam : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
    have h5 : L13 C.P.N (-5) ≤ L13 C.P.N (-5 / 2) := L13_mono_of_nonneg hlam (by norm_num)
    have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    have hεν : 1000 * L13 C.P.N (-5 / 2) ≤ L13 C.P.N (-0.90) * C.ν0 w := by
      have := mul_le_mul_of_nonneg_left hν97 hL9
      linarith
    have he31 : exp (-31 * C.P.llN ^ 2) ≤ exp (-27 * C.P.llN ^ 2) / 100 :=
      exp_31_le (sq_nonneg _) hs2
    have hL1 : L13 C.P.N (-1.94) ≤ 1 := by
      unfold L13; rw [exp_le_one_iff]; nlinarith [hL.lam]
    have hL0' : 0 ≤ L13 C.P.N (-1.94) := (exp_pos _).le
    have hεC : L13 C.P.N (-5 / 2) ≤ exp (-27 * C.P.llN ^ 2) / 100000 := by
      have a := mul_le_mul he31 hL1 hL0' (by positivity)
      linarith
    exact esk_lap_alg hε50 (by linarith) (by linarith) hL9ν hP0 (by linarith [(abs_le.1 ht).2])


/-- **L4.4(2) step (numerics)**: the constants of the variance bound and Chebyshev's inequality
close. In the assembly:
`Pr[Z^{(0)} < μ/2] ≤ 288e^{−27(ln ln N)²} + 18/μ + 36(ln N)^{14}L_N(1/3,−0.18)`. -/
theorem root_concentration_numeric : EvParams fun P =>
    exp (-26 * P.llN ^ 2) ≤ 1 / 6 ∧
    288 * exp (-27 * P.llN ^ 2) + 18 * L13 P.N (-2.80) +
      36 * ((log P.N) ^ 14 * L13 P.N (-0.18)) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.90) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 26) (η := 1 / 6) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 288 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 3 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 2.80) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 36 14 26 (ε := 0.18) (by norm_num),
    eventually_L13_mono (a := -0.90) (b := -0.4) (by norm_num), eventually_log_ge 0]
    with N h0 h1 h2 h3 h5 h6 h7 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨h0, ?_, h6⟩
  simp only [pow_zero, mul_one] at h3
  have hp : log (P.N : ℝ) ^ 14 ≤ (log (P.N : ℝ) + 1) ^ 14 :=
    pow_le_pow_left₀ h7 (by linarith) 14
  have hL : 0 ≤ L13 P.N (-0.18) := (exp_pos _).le
  have h5' : 36 * (log (P.N : ℝ) ^ 14 * L13 P.N (-0.18)) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_right hp hL]
  nlinarith

end IntegerFactorization
