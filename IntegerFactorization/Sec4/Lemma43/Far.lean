import IntegerFactorization.Sec4.Lemma43.Pairs

/-!
# Lemma 4.3, part 4: column bounds, `pair_of_AP`, `far_pair`/`small_pair`, `far_total`.
-/

namespace IntegerFactorization

open Real
open Classical

open Classical in
/-- Generic class count: a `[0,1]`-valued function supported on the valid `g₁` sums over a set of
diameter `≤ Dd` to at most `Dd/q₀ + 1`. -/
theorem col_class_gen {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1) (_hF0 : ∀ g1, 0 ≤ F g1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0)
    (Bset : Finset ℕ) (Dd : ℕ) (hdiam : ∀ x ∈ Bset, ∀ y ∈ Bset, y ≤ x → x - y ≤ Dd) :
    ∑ g1 ∈ Bset, F g1 ≤ (Dd : ℝ) / q + 1 := by
  classical
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := Bset.filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ Bset, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ Bset.filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hVc : V.card ≤ Dd / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have h1 : ∑ g1 ∈ V, F g1 ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V F 1 (fun g1 _ => hF1 g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ ((Dd / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : ((Dd / q : ℕ) : ℝ) ≤ (Dd : ℝ) / q := Nat.cast_div_le
    rw [hsumV]
    linarith

open Classical in
/-- `2 E T_min + 1 ≤ L_G` (so the boundary shifts fit in a block). -/
theorem ET_lt_LG {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) : 2 * (P.Efun q * P.Tmin q) + 1 ≤ P.LG := by
  have h := ET_le_d hP hL hs
  have hlam := hL.lam
  have hx : L13 P.N (-0.19) ≤ 1 / 200 := by
    unfold L13
    exact exp_le_inv_200 (by linarith only [hlam])
  have hd0 : (0 : ℝ) ≤ P.LG := Nat.cast_nonneg _
  have h2 : (201 / 100 : ℝ) * L13 P.N (-0.19) * P.LG ≤ P.LG := by
    have := mul_le_mul_of_nonneg_right hx hd0
    nlinarith
  push_cast at h
  have h3 : ((2 * (P.Efun q * P.Tmin q) + 1 : ℕ) : ℝ) ≤ (P.LG : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

open Classical in
/-- **Shift-averaging step shared by `far_pair` and `small_pair`**: if the `w̃`-sums of `z_{a,b}`
along the progressions `g − t σ (a', b')` are at most `C T ν_{a,b}`, then the `Y_{a,b}Y_{a',b'}`
sum over `I ∖ I_bdry` is at most `C ν_{a,b} (1 + 9 e^{−27(ln ln N)²}) |I| ν_{a',b'}/q₀`
(`pair_shift` along the line, `rho_total` for the two halves, and a class count for the overlap). -/
theorem pair_of_AP {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) {w' : ℤ × ℤ}
    (hw' : w' ∈ P.Bstar q s) (hcr : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) (C : ℝ) (hC0 : 0 ≤ C)
    (hAP : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        C * ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuB q s w)
    (hrho : ∑ g ∈ P.subBlock s, P.Rho q s w' g ≤
      (1 + 8 * exp (-27 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w' / q))
    (hnu : L13 P.N (-0.17) ≤ P.nuB q s w') :
    ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
      C * P.nuB q s w *
        ((1 + 9 * exp (-27 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w' / q)) := by
  classical
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  -- integer facts on `w'`
  have hEz : ((P.Efun q : ℕ) : ℝ) = (P.Efun q : ℝ) := rfl
  have hw1p : 0 ≤ w'.1 := by
    have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2p : 0 ≤ w'.2 := by
    have : (0 : ℝ) ≤ (w'.2 : ℝ) := by linarith
    exact_mod_cast this
  have hw1E : w'.1 ≤ (P.Efun q : ℤ) := by exact_mod_cast ha2'
  have hw2E : w'.2 ≤ (P.Efun q : ℤ) := by
    have : (w'.2 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  have hw1q : w'.1 < (q : ℤ) := by
    have : (w'.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hw1pos : 0 < w'.1 := by
    have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hqa' : ¬ (q : ℤ) ∣ w'.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hw1q)
  -- validity for `w'` implies validity for `w`
  have hvalid : ∀ g0 g1 : ℤ, (q : ℤ) ∣ w'.1 * g1 - w'.2 * g0 → (q : ℤ) ∣ w.1 * g1 - w.2 * g0 := by
    intro g0 g1 hv
    have e : w'.1 * (w.1 * g1 - w.2 * g0) =
        w.1 * (w'.1 * g1 - w'.2 * g0) + g0 * (w.1 * w'.2 - w.2 * w'.1) := by ring
    have hd : (q : ℤ) ∣ w'.1 * (w.1 * g1 - w.2 * g0) := by
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hcr _)
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd hd with h | h
    · exact absurd h hqa'
    · exact h
  -- the shift data
  set ET : ℕ := P.Efun q * P.Tmin q with hET
  have hETd : 2 * ET + 1 ≤ P.LG := ET_lt_LG hP hL hs0
  set R : ℕ := P.Tmin q / 2 with hR
  set T : ℕ := 2 * R + 1 with hTdef
  have hTpos : 0 < T := by omega
  have hTmin : ∀ t : ℕ, t < T → t ≤ P.Tmin q := by intro t ht; omega
  have hshift : ∀ t : ℕ, t < T → ((t : ℤ) * w'.1 ≤ ET ∧ (t : ℤ) * w'.2 ≤ ET) := by
    intro t ht
    have h1 : (t : ℤ) ≤ P.Tmin q := by exact_mod_cast hTmin t ht
    have hET' : (ET : ℤ) = (P.Efun q : ℤ) * (P.Tmin q : ℤ) := by rw [hET]; push_cast; ring
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have hE0' : (0 : ℤ) ≤ (P.Efun q : ℤ) := Nat.cast_nonneg _
    constructor
    · rw [hET']; nlinarith
    · rw [hET']; nlinarith
  -- block endpoints
  set st1 := P.blockStart s.1 with hst1
  set st1' := P.blockStart (s.1 + 1) with hst1'
  set st2 := P.blockStart s.2 with hst2
  set st2' := P.blockStart (s.2 + 1) with hst2'
  have hgap1 : st1 + P.LG ≤ st1' := Params.blockStart_succ_ge (P := P) s.1
  have hgap2 : st2 + P.LG ≤ st2' := Params.blockStart_succ_ge (P := P) s.2
  set mid : ℕ := (st2 + st2') / 2 with hmid
  -- the cast
  set ι : ℕ × ℕ → ℤ × ℤ := fun g => ((g.1 : ℤ), (g.2 : ℤ)) with hι
  have hιinj : Function.Injective ι := by
    intro a b h
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  set Iz := (P.subBlock s).image ι with hIz
  have hIz_mem : ∀ h : ℤ × ℤ, (st1 : ℤ) ≤ h.1 → h.1 < st1' → (st2 : ℤ) ≤ h.2 → h.2 < st2' →
      h ∈ Iz := by
    intro h h1 h2 h3 h4
    have n1 : 0 ≤ h.1 := le_trans (Int.natCast_nonneg _) h1
    have n2 : 0 ≤ h.2 := le_trans (Int.natCast_nonneg _) h3
    refine Finset.mem_image.2 ⟨(h.1.toNat, h.2.toNat), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨Params.block_mem_of_between hs1 (by omega) (by omega),
         Params.block_mem_of_between hs2 (by omega) (by omega)⟩
    · simp only [hι]
      exact Prod.ext (Int.toNat_of_nonneg n1) (Int.toNat_of_nonneg n2)
  have hIz_bd : ∀ h ∈ Iz, (st1 : ℤ) ≤ h.1 ∧ h.1 < st1' ∧ (st2 : ℤ) ≤ h.2 ∧ h.2 < st2' := by
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a2 := Params.block_lt_of_mem hg1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    simp only [hι]
    refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩
  -- the functions along the line
  obtain ⟨fz, hfz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      (wt (P.tbar q s w).2 (P.tbar q s w).1 ((w.1 * h.2 - w.2 * h.1) / q) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρz, hρz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      if (q : ℤ) ∣ w'.1 * h.2 - w'.2 * h.1 then
        (wt (P.tbar q s w').2 (P.tbar q s w').1 ((w'.1 * h.2 - w'.2 * h.1) / q) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfz0 : ∀ h, 0 ≤ fz h := fun h => by
    rw [hfz]; exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hρ0 : ∀ h, 0 ≤ ρz h := by
    intro h; rw [hρz]
    split_ifs
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
    · exact le_rfl
  have hYf : ∀ g : ℕ × ℕ, P.Yab q s w g ≤ fz (ι g) := by
    intro g
    rw [hfz]
    unfold Params.Yab
    split_ifs with h
    · exact le_of_eq rfl
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hRhoρ : ∀ g : ℕ × ℕ, P.Rho q s w' g = ρz (ι g) := by
    intro g; rw [hρz]; unfold Params.Rho; rfl
  have hYρ : ∀ g : ℕ × ℕ, P.Yab q s w' g ≤ ρz (ι g) := fun g =>
    (P.Yab_le_Rho q s w' g).trans (le_of_eq (hRhoρ g))
  -- step 1
  set S0 := P.subBlock s \ P.Ibdry q s with hS0
  set S := S0.image ι with hSdef
  have hstep1 : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤ ∑ h ∈ S, ρz h * fz h := by
    calc ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g
        ≤ ∑ g ∈ S0, ρz (ι g) * fz (ι g) := by
          refine Finset.sum_le_sum fun g _ => ?_
          calc P.Yab q s w g * P.Yab q s w' g = P.Yab q s w' g * P.Yab q s w g := mul_comm _ _
            _ ≤ ρz (ι g) * fz (ι g) :=
              mul_le_mul (hYρ g) (hYf g) (Params.Yab_mem hP hL hs0 hw g).1 (hρ0 _)
      _ = ∑ h ∈ S, ρz h * fz h := (Finset.sum_image (f := fun h => ρz h *
          fz h) (fun x _ y _ h => hιinj h)).symm
  -- the data for `pair_shift`
  set v : ℤ × ℤ := (w'.1, w'.2) with hv
  have hρm : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h - t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h - t • v).2 - w'.2 * (h - t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hρp : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h + t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h + t • v).2 - w'.2 * (h + t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hmidET : mid + ET + 1 ≤ st2' := by omega
  have hmidlow : st2 + ET ≤ mid := by omega
  set Slow := S.filter (fun h => h.2 < (mid : ℤ)) with hSlow
  set Shigh := S.filter (fun h => (mid : ℤ) ≤ h.2) with hShigh
  set Elow := Iz.filter (fun h => h.2 < (mid : ℤ) + ET) with hElow
  set Ehigh := Iz.filter (fun h => (mid : ℤ) - ET ≤ h.2) with hEhigh
  have hSsub : S ⊆ Slow ∪ Shigh := by
    intro h hh
    by_cases hc : h.2 < (mid : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, not_lt.1 hc⟩)
  -- data of a point of `S0`
  have hS0data : ∀ g0 ∈ S0, g0 ∈ P.subBlock s ∧ st1 + ET ≤ g0.1 ∧ g0.1 + ET < st1' ∧
      st1 ≤ g0.1 ∧ st2 ≤ g0.2 ∧ g0.2 < st2' := by
    intro g0 hg0
    obtain ⟨hsb, hnb⟩ := Finset.mem_sdiff.1 hg0
    have hnb' : ¬ (g0.1 < st1 + ET ∨ st1' ≤ g0.1 + ET) := fun h =>
      hnb (Finset.mem_filter.2 ⟨hsb, h⟩)
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hsb
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    push Not at hnb'
    exact ⟨hsb, hnb'.1, hnb'.2, a1, a3, a4⟩
  have hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (g0.2 : ℤ) < mid := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 + t • v).1 = (g0.1 : ℤ) + t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 + t • v).2 = (g0.2 : ℤ) + t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  have hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (mid : ℤ) ≤ g0.2 := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 - t • v).1 = (g0.1 : ℤ) - t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 - t • v).2 = (g0.2 : ℤ) - t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  -- the line sums (from `pair_AP`)
  have hfm : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' - t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) /
            q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' - t • v).2 - w.2 * (ι g' - t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  have hfp : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' + t • v) =
      (wt (P.tbar q s w).2 (P.tbar q s w).1
        ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) *
            w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' + t • v).2 - w.2 * (ι g' + t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1)) :=
            by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  set ν : ℝ := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hε0 : 0 < exp (-27 * P.llN ^ 2) := exp_pos _
  have hpt : ∀ h ∈ Elow ∪ Ehigh, ∃ g' ∈ P.subBlock s, h = ι g' := by
    intro h hh
    have : h ∈ Iz := by
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 this
    exact ⟨g', hg', rfl⟩
  have hAPlow : ∀ h ∈ Elow, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h - t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_left _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, ite_eq_right hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP 1 (Or.inl rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' - t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfm g' t
      _ ≤ _ := h1
  have hAPhigh : ∀ h ∈ Ehigh, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h + t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_right _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, ite_eq_right hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP (-1) (Or.inr rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' + t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfp g' t
      _ ≤ _ := h1
  have hmain := pair_shift S Slow Shigh Elow Ehigh v T hTpos ρz fz hρm hρp hρ0 hfz0 hSsub hlow
    hhigh C ν hC0 hν0 hAPlow hAPhigh
  -- the two halves
  have hunion : Elow ∪ Ehigh = Iz := by
    ext h
    constructor
    · intro hh
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    · intro hh
      by_cases hc : h.2 < (mid : ℤ) + ET
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, ?_⟩)
        have : (0 : ℤ) ≤ ET := Nat.cast_nonneg _
        omega
  have hsplit : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h =
      ∑ h ∈ Iz, ρz h + ∑ h ∈ Elow ∩ Ehigh, ρz h := by
    have := Finset.sum_union_inter (s₁ := Elow) (s₂ := Ehigh) (f := ρz)
    rw [hunion] at this
    linarith
  have hIzsum : ∑ h ∈ Iz, ρz h = ∑ g ∈ P.subBlock s, P.Rho q s w' g := by
    rw [hIz, Finset.sum_image (fun x _ y _ h => hιinj h)]
    exact Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
  set Wg := (P.subBlock s).filter
    (fun g : ℕ × ℕ => (mid : ℤ) - ET ≤ g.2 ∧ (g.2 : ℤ) < mid + ET) with hWg
  have hinter : Elow ∩ Ehigh = Wg.image ι := by
    ext h
    constructor
    · intro hh
      obtain ⟨hi1, hc2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).1
      obtain ⟨-, hc1⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hh).2
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hi1
      exact Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hc1, hc2⟩, rfl⟩
    · intro hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨hg1, c1, c2⟩ := Finset.mem_filter.1 hg
      exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g, hg1, rfl⟩, c1⟩⟩
  set Bw := (P.block s.2).filter (fun g1 : ℕ => (mid : ℤ) - ET ≤ g1 ∧ (g1 : ℤ) < mid + ET) with hBw
  have hWgprod : Wg = P.block s.1 ×ˢ Bw := by
    ext g
    constructor
    · intro hg
      obtain ⟨hsb, c1, c2⟩ := Finset.mem_filter.1 hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hsb
      exact Finset.mem_product.2 ⟨a, Finset.mem_filter.2 ⟨b, c1, c2⟩⟩
    · intro hg
      obtain ⟨a, b⟩ := Finset.mem_product.1 hg
      obtain ⟨b', c1, c2⟩ := Finset.mem_filter.1 b
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, b'⟩, c1, c2⟩
  have hoverlap : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤
      ((P.block s.1).card : ℝ) * (((2 * ET : ℕ) : ℝ) / q + 1) := by
    rw [hinter, Finset.sum_image (fun x _ y _ h => hιinj h)]
    have e : ∑ g ∈ Wg, ρz (ι g) = ∑ g ∈ Wg, P.Rho q s w' g :=
      Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
    rw [e, hWgprod, Finset.sum_product]
    calc ∑ g0 ∈ P.block s.1, ∑ g1 ∈ Bw, P.Rho q s w' (g0, g1)
        ≤ ∑ _g0 ∈ P.block s.1, (((2 * ET : ℕ) : ℝ) / q + 1) := by
          refine Finset.sum_le_sum fun g0 _ => ?_
          refine col_class_gen hP hL hs0 hw' g0 (fun g1 => P.Rho q s w' (g0, g1))
            (fun g1 => Params.Rho_le_one hP hL hs0 hw' _) (fun g1 => P.Rho_nonneg q s w' _)
            (fun g1 hn => ?_) Bw (2 * ET) ?_
          · show P.Rho q s w' (g0, g1) = 0
            unfold Params.Rho
            exact ite_eq_right hn
          · intro x hx y hy hxy
            obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
            obtain ⟨-, hy1, hy2⟩ := Finset.mem_filter.1 hy
            omega
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- numerics
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  set ν' : ℝ := P.nuB q s w' with hν'
  have hν'0 : 0 ≤ ν' := P.nuB_nonneg q s w'
  have hν'low : L13 P.N (-0.17) ≤ ν' := hnu
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hdK : (P.LG : ℝ) ≤ K := by rw [hK]; exact_mod_cast P.block_card_ge hs2
  have hETR : 2 * (ET : ℝ) ≤ (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := by
    have h := ET_le_d hP hL hs0
    rw [← hET] at h
    linarith
  have hlam := hL.lam
  have hL190pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hL170pos : 0 < L13 P.N (-0.17) := by unfold L13; positivity
  have hf1 : 5 * L13 P.N (-0.19) ≤ ε * L13 P.N (-0.17) := by
    unfold L13
    rw [hε, ← exp_add]
    have h1 : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp 5 ≤
        exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith only [hL.lamll, sq_nonneg P.llN,
                                               hL.llN_ge, hL.lam, hL.lamloglog])
    have h2 : (6 : ℝ) ≤ exp 5 := by have := add_one_le_exp (5 : ℝ); linarith
    have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
    linarith [exp_pos (-0.19 * Lambda13 (P.N : ℝ))]
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  have hf2 : 2 ≤ ε * L13 P.N (-0.17) * ((q : ℝ) * q) := by
    have h1 : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤
        ε * L13 P.N (-0.17) * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e (mul_nonneg hε0.le hL170pos.le)
    have h2 : exp 1 ≤ ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
      have hx : ε * L13 P.N (-0.17) * exp (36 * Lambda13 (P.N : ℝ) - 40) =
          exp (-27 * P.llN ^ 2 + -0.17 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40)) := by
        unfold L13; rw [hε, exp_add, exp_add]
      rw [hx]; exact exp_le_exp.2 (by nlinarith only [hL.lamll, sq_nonneg P.llN,
                                        hL.llN_ge, hL.lam, hL.lamloglog])
    have h3 := add_one_le_exp (1 : ℝ)
    linarith
  have hqd3 : (q : ℝ) * q * q ≤ (P.LG : ℝ) := by
    have : q * q * q ≤ P.LG :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
        (le_trans (le_of_eq (by ring)) (Params.Q0_cube_le hP hL))
    exact_mod_cast this
  have hover : 2 * (ET : ℝ) + q ≤ ε * K * ν' := by
    have hLd : (0 : ℝ) ≤ (P.LG : ℝ) := Nat.cast_nonneg _
    have h1 : ε * L13 P.N (-0.17) * (P.LG : ℝ) ≤ ε * K * ν' := by
      have a1 := mul_le_mul hdK hν'low hL170pos.le hK0
      have a2 := mul_le_mul_of_nonneg_left a1 hε0.le
      linarith
    have h2 : (q : ℝ) ≤ ε * L13 P.N (-0.17) * (P.LG : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hqd3 (mul_nonneg hε0.le hL170pos.le)
      have h4 := mul_le_mul_of_nonneg_right hf2 hq0.le
      linarith
    have h3 : (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) ≤
        (ε * L13 P.N (-0.17) / 2) * (P.LG : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (201 / 100) * L13 P.N (-0.19) ≤
        ε * L13 P.N (-0.17) / 2 by linarith) hLd
      exact this
    linarith
  -- assembling
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  have hIq : 0 < (P.subBlock s).card := by
    obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs0
    exact Finset.card_pos.2 ⟨g', hgs⟩
  have hAr : (0 : ℝ) ≤ (P.block s.1).card := Nat.cast_nonneg _
  have hrho' : ∑ h ∈ Iz, ρz h ≤ (1 + 8 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hIzsum]; exact hrho
  have hov2 : ∑ h ∈ Elow ∩ Ehigh, ρz h ≤ ε * (P.subBlock s).card * (ν' / q) := by
    refine hoverlap.trans ?_
    have e1 : ((2 * ET : ℕ) : ℝ) = 2 * (ET : ℝ) := by push_cast; ring
    rw [e1, hI]
    have e2 : 2 * (ET : ℝ) / q + 1 = (2 * (ET : ℝ) + q) / q := by field_simp
    rw [e2]
    have e3 : ε * ((P.block s.1).card * K) * (ν' / q) =
        (P.block s.1).card * (ε * K * ν' / q) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hover hq0.le) hAr
  have hR : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h ≤
      (1 + 9 * ε) * (P.subBlock s).card * (ν' / q) := by
    rw [hsplit]; linarith only [hrho', hov2]
  have hSfin : ∑ g ∈ S0, P.Yab q s w g * P.Yab q s w' g ≤
      C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) := by
    refine hstep1.trans (hmain.trans ?_)
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg hC0 hν0)
  exact hSfin

open Classical in
/-- **L4.3 depth-3 leaf (interior fibres, `D ≥ D_min`)** (PDF p. 33):
Lemma 3.5(4)(a) and (3) along each interior fibre give
`E_I[1_{I∖I_bdry} Y_{a₁}Y_{a₂}] ≤ (1 + e^{−26(ln ln N)²})ν_{a₁}ν_{a₂}/q₀` (the sharper
`1 + O(e^{−27(ln ln N)²})` is what the proof gives; the statement keeps the weaker `e^{−26}`).
Proof: `Y_{a₁}Y_{a₂} ≤ f·ρ` with `ρ = w̃'(z₂)1[q ∣ a₂g₁ − b₂g₀]` invariant along `(a₂, b₂)`; shift
averaging (`pair_shift`) along the line bounds `∑ ρ f` by the progression sums of `f` (`pair_AP`,
i.e. `ap_window_sharp` with modulus `D`) times `∑ ρ` over two slightly overlapping halves of `I`
(`rho_total`, plus a class count for the overlap; the common work is `pair_of_AP`). -/
theorem far_pair (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      P.Dmin q ≤ pairD q w w' →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
        (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          (P.nuB q s w * P.nuB q s w' / q) := by
  classical
  have H := ((pair_AP hC).and (rho_total hC)).and ((mu_step_nu hC).and Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨hAP, hrho⟩, hnu, hL⟩ := hH
  intro q s hs w hw w' hw' hne hcr hDm
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hSfin := pair_of_AP hP hL hs0 hw hw' hcr (1 + 4 * exp (-27 * P.llN ^ 2)) (by positivity)
    (fun σ hσ g hg hv => hAP q s hs0 w hw w' hw' hcr hDm σ hσ g hg hv) (hrho q s hs0 w' hw')
    (hnu q s hs0 w' hw')
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  set ν : ℝ := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  set ν' : ℝ := P.nuB q s w' with hν'
  have hν'0 : 0 ≤ ν' := P.nuB_nonneg q s w'
  refine hSfin.trans ?_
  have hIr : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hX : 0 ≤ ν * ((P.subBlock s).card * (ν' / q)) :=
    mul_nonneg hν0 (mul_nonneg hIr (div_nonneg hν'0 hq0.le))
  have hcoef : (1 + 4 * ε) * (1 + 9 * ε) ≤ 1 + exp (-26 * P.llN ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hε1 hε0.le
    linarith only [h1, hε26, hε0, exp_pos (-26 * P.llN ^ 2)]
  have e5 : (1 + 4 * ε) * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) =
      ((1 + 4 * ε) * (1 + 9 * ε)) * (ν * ((P.subBlock s).card * (ν' / q))) := by
    ring
  have e6 : (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card * (ν * ν' / q) =
      (1 + exp (-26 * P.llN ^ 2)) * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  rw [e5, e6]
  exact mul_le_mul_of_nonneg_right hcoef hX

open Classical in
/-- **Short interior fibre, one line** (the per-point input of `small_pair`): for `(a,b) ≠ (a',b')
∈ B*`
on one lattice with `D = |ab' − a'b|/q₀ < D_min`, and a valid `g ∈ I`, the `w̃`-sum of `z_{a,b}`
along
`T = 2⌊T_min/2⌋+1` points `g − t σ (a', b')` is `≤ 2·20√u·3·(9 ln y)² T ν_{a,b}`: Lemma 3.5(4)(b)
with `u' = 2` and modulus `D`, `H = 2D⌊T_min/2⌋`, `6Dz₀/H = 3z₀/⌊T_min/2⌋ ≤ (y/2)³`, and the
continuity of `ν`.
Generalised (2026-11-27, the unused hypothesis `pairD < Dmin` removed) — deviates from the
original statement; can be undone. -/
theorem pair_AP_small (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      w' ≠ w → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        (2 * (20 * Real.sqrt ((P.tbar q s w).1 : ℕ) * 3 * (9 *
            Real.log ((P.tbar q s w).2 : ℕ)) ^ 2)) *
          ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuB q s w := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4b hC.brunTitchmarsh hC.pnt
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw w' hw' hcr hne σ hσ g hg hv => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hap := h1 P hP (le_trans (le_max_left _ _) hN)
  have hcont := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith only [hE0]
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  obtain ⟨hT, hBX, hXN, hzlow, hzup, hnd⟩ := zbar_facts hP hL hs hwB
  -- constants
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hBl1, hBl2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hE1', hE2', -⟩ := Params.E_log hP hL hBq hq2
  have hqtop : P.Q0 < 2 * q := by
    obtain ⟨-, hadm, -, -⟩ := hs
    simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
    omega
  obtain ⟨-, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  -- the cross determinant
  obtain ⟨δ, hδ⟩ := hcr
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hpD : pairD q w w' = |(δ : ℝ)| := by
    unfold pairD
    rw [hδ]; push_cast
    rw [abs_mul, abs_of_pos hq0]
    field_simp
  have hDne : δ ≠ 0 := by
    intro h0
    apply hne
    have hc0 : w.1 * w'.2 - w.2 * w'.1 = 0 := by rw [hδ, h0]; ring
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 hw).2.1
    have hg2 : Int.gcd w'.1 w'.2 = 1 := (Finset.mem_filter.1 hw').2.1
    have hcop1 : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 hg1
    have hcop2 : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 hg2
    have n1 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith only [ha1, hEpos]
      exact_mod_cast this
    have n2 : 0 ≤ w'.1 := by
      have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith only [ha1', hEpos]
      exact_mod_cast this
    have p2' : 0 < w'.1 := by
      have : (0 : ℝ) < (w'.1 : ℝ) := by linarith only [ha1', hEpos]
      exact_mod_cast this
    have hd1 : w.1 ∣ w'.1 := by
      have : w.1 ∣ w'.1 * w.2 := ⟨w'.2, by linarith only [hc0]⟩
      exact hcop1.dvd_of_dvd_mul_right this
    have hd2 : w'.1 ∣ w.1 := by
      have : w'.1 ∣ w.1 * w'.2 := ⟨w.2, by linarith only [hc0]⟩
      exact hcop2.dvd_of_dvd_mul_right this
    have hae : w.1 = w'.1 := Int.dvd_antisymm n1 n2 hd1 hd2
    have hbe : w.2 = w'.2 := by
      have : w'.1 * w.2 = w'.1 * w'.2 := by
        have h := hc0
        rw [hae] at h
        linarith only [h]
      exact mul_left_cancel₀ p2'.ne' this
    exact Prod.ext hae.symm hbe.symm
  set D : ℕ := δ.natAbs with hDdef
  have hDr : (D : ℝ) = |(δ : ℝ)| := by
    rw [hDdef, Nat.cast_natAbs, Int.cast_abs]
  have hDpos : 0 < D := Int.natAbs_pos.2 hDne
  have hDposr : (0 : ℝ) < D := by exact_mod_cast hDpos
  -- `D ≤ E²/(4q)`
  have hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
    have e1 : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = q * δ := by rw [hδ]; push_cast; ring
    push_cast at e1
    have p1 : (w.1 : ℝ) * w'.2 ≤ (P.Efun q : ℝ) * (P.Efun q / 4) :=
      mul_le_mul ha2 hb2' (by linarith only [hb1', hEpos]) (by linarith only [hEpos])
    have p2 : (w.2 : ℝ) * w'.1 ≤ (P.Efun q / 4 : ℝ) * (P.Efun q) :=
      mul_le_mul hb2 ha2' (by linarith only [ha1', hEpos]) (by linarith only [hEpos])
    have p3 : 0 ≤ (w.1 : ℝ) * w'.2 := mul_nonneg (by linarith only [ha1, hEpos])
        (by linarith only [hb1', hEpos])
    have p4 : 0 ≤ (w.2 : ℝ) * w'.1 := mul_nonneg (by linarith only [hb1, hEpos])
        (by linarith only [ha1', hEpos])
    have : |(q : ℝ) * δ| ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
      rw [← e1, abs_le]; constructor <;> nlinarith only [p1, p2, p3, p4]
    rw [abs_mul, abs_of_pos hq0] at this
    rw [hDr]; linarith only [this]
  -- sizes of the block and of `q`
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  set d := (P.G + 1) / P.nG with hd
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 1 ≤ P.G := by
      have h1 : 2 ≤ q * q * q :=
        le_trans hqp.two_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hqp.pos hqp.pos))
      have h2 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      omega
    exact_mod_cast this
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have hdup : (d : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : (d : ℝ) * exp (30 * P.llN ^ 2) ≤ P.G + 1 :=
      le_trans (mul_le_mul_of_nonneg_left hnGa (Nat.cast_nonneg _)) hdr
    have e : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by rw [← exp_add]; norm_num
    have h2 : (d : ℝ) ≤ (P.G + 1) * exp (-30 * P.llN ^ 2) := by
      have e2 : exp (-30 * P.llN ^ 2) * ((d : ℝ) * exp (30 * P.llN ^ 2)) = d := by
        rw [mul_left_comm, e, mul_one]
      have := mul_le_mul_of_nonneg_left h1 (exp_pos (-30 * P.llN ^ 2)).le
      rw [e2] at this
      linarith only [this]
    linarith only [h2, mul_le_mul_of_nonneg_right (show (P.G : ℝ) + 1 ≤ 2 * P.G by linarith)
      (exp_pos (-30 * P.llN ^ 2)).le]
  -- numerics with large exponents
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have hexp1 : ∀ x : ℝ, 1000 ≤ x → 1000 ≤ exp x := fun x hx => by
    linarith only [add_one_le_exp x, hx]
  have he30 : exp (-30 * P.llN ^ 2) ≤ e29 / 512 := by
    have h : exp (-30 * P.llN ^ 2) * 512 ≤ e29 := by
      have h2 : (512 : ℝ) ≤ exp (P.llN ^ 2) := by
        have := add_one_le_exp (P.llN ^ 2); linarith only [this, ht2]
      have e : exp (-30 * P.llN ^ 2) * exp (P.llN ^ 2) = e29 := by
        rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-30 * P.llN ^ 2)).le
      linarith only [this, e]
    linarith only [h]
  have hL190 : L13 P.N (-0.19) ≤ e29 / 64 := by
    unfold L13
    have h : exp (-0.19 * Lambda13 (P.N : ℝ)) * 64 ≤ e29 := by
      have h2 : (64 : ℝ) ≤ exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) := by
        have := add_one_le_exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ))
        nlinarith only [this, sq_nonneg P.llN, hL.lamll, hL.llN_ge, hL.lam]
      have e : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp (-29 * P.llN ^ 2 + 0.19 *
          Lambda13 (P.N : ℝ)) =
          e29 := by rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
      linarith only [this, e]
    linarith only [h]
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have hL2 : 12 * (P.nG : ℝ) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) := by
    unfold L13
    have h1 : exp 11 * exp (30 * P.llN ^ 2 + 1) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤
        exp (-35 * P.llN ^ 2) * exp (-0.19 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hL.lamll, hL.llN_ge,
                               hL.lam])
    have h2 : (12 : ℝ) ≤ exp 11 := by have := add_one_le_exp (11 : ℝ); linarith only [this]
    have h3 := mul_le_mul h2 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    linarith only [h1, h3, h4]
  -- `X = E G / q`
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hzlow' : X / 4 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    have : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
    linarith only [this, hzlow]
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * d := by
    have h1 : (P.G : ℝ) + 1 < P.nG * (d + 1) := by
      have : P.G + 1 < P.nG * (d + 1) := Nat.lt_mul_div_succ _ P.nG_pos
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ d := by
      have : 1 ≤ d := by
        have h1' : 1 ≤ q * q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
    linarith only [h1, mul_le_mul_of_nonneg_left h2 h3]
  set Xd : ℝ := (P.Efun q : ℝ) * d / q with hXd
  have hXXd : X ≤ 2 * P.nG * Xd := by
    have : X = (P.Efun q : ℝ) * P.G / q := rfl
    rw [this, hXd]
    have h := mul_le_mul_of_nonneg_left hGnd hEpos.le
    rw [div_le_iff₀ hq0]
    have e : 2 * (P.nG : ℝ) * ((P.Efun q : ℝ) * d / q) * q = 2 * P.nG * ((P.Efun q : ℝ) * d) := by
      field_simp
    rw [e]; linarith only [h]
  have hzup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * X := by
    have : 2 * (P.Efun q : ℝ) * P.G / q = 2 * X := by rw [hX]; ring
    linarith only [this, hzup]
  -- `E ≤ e29 G / 1000`
  have hEG : 1000 * (P.Efun q : ℝ) ≤ e29 * P.G := by
    have h1 : exp 2001 ≤ exp (-29 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by linarith only [hlam2, ht105, sq_nonneg P.llN])
    have h2 : (2001 : ℝ) ≤ exp 2001 := by
      have := add_one_le_exp (2001 : ℝ); linarith only [this]
    rw [exp_add, ← he29] at h1
    have h3 : 2001 ≤ e29 * ((q : ℝ) * q) :=
      h2.trans (h1.trans (mul_le_mul_of_nonneg_left hq2e he29p.le))
    have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
      have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
      exact_mod_cast this
    have h4 : (q : ℝ) ≤ q * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      exact le_mul_of_one_le_left hq0.le this
    have h5 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h6 := mul_le_mul_of_nonneg_left hGq he29p.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
    have h8 := mul_le_mul_of_nonneg_left hG1 he29p.le
    linarith only [h5, h6, h7, h8]
  -- the point `g` and the value `z`
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  obtain ⟨z, hz⟩ := hv
  have hzr : (q : ℝ) * z = (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at this; linarith only [this]
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have hqzb : (q : ℝ) * zb = (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by
    rw [ezb]; field_simp
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d := by
    exact ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d := by
    exact ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hzz : |(z : ℝ) - zb| ≤ 2 * X * exp (-30 * P.llN ^ 2) := by
    have hq' : (q : ℝ) * ((z : ℝ) - zb) =
        (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
            by
      linarith only [hzr, hqzb]
    have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
      mul_le_mul ha2 (by linarith only [hg2r.2]) (by linarith only [hg2r.1])
        (by linarith only [hEpos])
    have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
      mul_le_mul (by linarith only [hb2, hEpos]) (by linarith only [hg1r.2])
        (by linarith only [hg1r.1]) (by linarith only [hEpos])
    have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
      mul_nonneg (by linarith only [ha1, hEpos]) (by linarith only [hg2r.1])
    have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
      mul_nonneg (by linarith only [hb1, hEpos]) (by linarith only [hg1r.1])
    have h5 : |(q : ℝ) * ((z : ℝ) - zb)| ≤ P.Efun q * d := by
      rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    rw [abs_mul, abs_of_pos hq0] at h5
    have h6 : (P.Efun q : ℝ) * d ≤ (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hdup hEpos.le
    have h7 : (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) =
        (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) := by
      rw [hX]; field_simp
    have : (q : ℝ) * |(z : ℝ) - zb| ≤ (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) := by
      rw [h7]; linarith only [h5, h6]
    exact le_of_mul_le_mul_left this hq0
  -- the progression
  set R := P.Tmin q / 2 with hR
  set δ' : ℤ := σ * δ with hδ'
  have hδ'abs : δ'.natAbs = D := by
    rw [hδ', Int.natAbs_mul]
    rcases hσ with h | h <;> simp [h, hDdef]
  have hTr1 : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q + 1 := by
    unfold Params.Tmin Params.LG
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hTr0 : L13 P.N (-0.19) * d / P.Efun q ≤ (P.Tmin q : ℝ) := by
    unfold Params.Tmin Params.LG
    exact Nat.le_ceil _
  have hd2G : (d : ℝ) ≤ 2 * P.G := by
    have : (d : ℝ) ≤ P.G + 1 := by
      have h1 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      exact_mod_cast h1
    linarith only [this, hG1]
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hRge : (P.Tmin q : ℝ) - 1 ≤ 2 * R := by
    have : P.Tmin q ≤ 2 * (P.Tmin q / 2) + 1 := by omega
    have h' : (P.Tmin q : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith only [h']
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hEq' : (P.Efun q : ℝ) * P.G = X * q := by rw [hX]; field_simp
  -- `R D ≤ e29 X / 256`
  have hRD : (R : ℝ) * D ≤ e29 * X / 128 := by
    have h1 : (R : ℝ) * D * q ≤ (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) := by
      have := mul_le_mul hRle hDup (by positivity) (by positivity)
      calc (R : ℝ) * D * q = R * (D * q) := by ring
        _ ≤ _ := this
    have h2 : (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) ≤
        (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) := by
      have := mul_le_mul_of_nonneg_right hTr1 (show (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / 8 by positivity)
      linarith only [this]
    have h3 : (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) =
        L13 P.N (-0.19) * d * P.Efun q / 8 + (P.Efun q : ℝ) ^ 2 / 8 := by
      field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 8 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 8 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 8 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 8000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      nlinarith only [this]
    have h6 : (R : ℝ) * D * q ≤ e29 * X / 128 * q := by
      have hEGX : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEq']
      have hpos : 0 < e29 * ((P.Efun q : ℝ) * P.G) :=
        mul_pos he29p (by rw [hEq']; exact mul_pos hXpos hq0)
      nlinarith only [h1, h2, h3, h4, h5, hEGX, hpos]
    exact le_of_mul_le_mul_right h6 hq0
  -- the centre `z_c`
  set zcZ : ℤ := z - R * δ' with hzcZ
  have hzcR : ((zcZ : ℤ) : ℝ) = (z : ℝ) - R * (δ' : ℝ) := by rw [hzcZ]; push_cast; ring
  have hδ'D : |(δ' : ℝ)| = D := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hδ'abs]
  have hzcz : |((zcZ : ℤ) : ℝ) - z| ≤ R * D := by
    rw [hzcR]
    have : (z : ℝ) - R * δ' - z = -(R * δ') := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hR0, hδ'D]
  have hzcb : |((zcZ : ℤ) : ℝ) - zb| ≤ e29 * X / 64 := by
    have h1 := abs_sub_le (((zcZ : ℤ) : ℝ)) (z : ℝ) zb
    have h2 : 2 * X * exp (-30 * P.llN ^ 2) ≤ e29 * X / 256 := by
      linarith only [mul_le_mul_of_nonneg_left he30 hXpos.le]
    linarith only [h1, hzcz, hzz, hRD, h2, mul_pos he29p hXpos]
  have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
  obtain ⟨hzc1, hzc2⟩ := abs_le.1 hzcb
  have hzcpos : X / 8 ≤ ((zcZ : ℤ) : ℝ) := by
    linarith only [hzc1, hzlow', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzcup : ((zcZ : ℤ) : ℝ) ≤ 3 * X := by
    linarith only [hzc2, hzup', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzc0 : 0 ≤ zcZ := by
    have : (0 : ℝ) ≤ ((zcZ : ℤ) : ℝ) := by linarith only [hzcpos, hXpos]
    exact_mod_cast this
  set z0 : ℕ := zcZ.toNat with hz0
  have hz0Z : (z0 : ℤ) = zcZ := Int.toNat_of_nonneg hzc0
  have hz0R : (z0 : ℝ) = ((zcZ : ℤ) : ℝ) := by rw [← hz0Z]; simp
  have hz0pos : (0 : ℝ) < z0 := by rw [hz0R]; linarith only [hzcpos, hXpos]
  have hdist : |zb - z0| ≤ e29 * z0 := by
    rw [hz0R, abs_sub_comm]
    have : e29 * X / 64 ≤ e29 * ((zcZ : ℤ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hzcpos he29p.le, mul_pos he29p hXpos]
    linarith only [hzcb, this]
  -- the tuned pair
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  rw [← htb] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  set y := (P.tbar q s w).2 with hy
  set u := (P.tbar q s w).1 with hu
  have hU := hL.U
  have hAdm : P.Admissible y u := ⟨hy3, hy4, hu1, hu2, by linarith only [hu4], hpow⟩
  have hy1 : (1 : ℝ) ≤ y := by
    have : 1 ≤ y := le_trans (Nat.one_le_two_pow) hybd
    exact_mod_cast this
  have hu10 : (10 : ℝ) ≤ u := by exact_mod_cast hubd
  -- logarithmic condition at the centre
  have hlogc : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 := by
    have hzbX : X / 8 ≤ zb := by linarith only [hzlow', hXpos]
    have hz0X : X / 8 ≤ (z0 : ℝ) := by rw [hz0R]; exact hzcpos
    have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < X / 8) hzbX hz0X
    have h2 : |zb - (z0 : ℝ)| ≤ e29 * X / 64 := by rw [hz0R, abs_sub_comm]; exact hzcb
    have h3 : |zb - (z0 : ℝ)| / (X / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : e29 * X / 64 ≤ 1 / 2 * (X / 8) := by
        linarith only [mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
      linarith only [h2, this]
    have h4 : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤
        |4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb| + |Real.log zb - Real.log z0| := by
      have := abs_add_le (4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb)
        (Real.log zb - Real.log z0)
      have e : 4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb + (Real.log zb - Real.log z0) =
          4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0 := by ring
      rwa [e] at this
    linarith only [h4, hlog, h1, h3]
  -- `D` is small
  have hDN : D ≤ P.N := by
    have h1 : (D : ℝ) ≤ q := by
      have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
      have h8 := pow_le_pow_left₀ hEpos.le h7 2
      refine le_of_mul_le_mul_right ?_ hq0
      linarith only [hDup, h8, sq_nonneg (q : ℝ)]
    have h2 : D ≤ q := by exact_mod_cast h1
    exact h2.trans (hq2.trans Params.Q0_le_N)
  have hωD : (omega D : ℝ) ≤ 2 * Real.log P.N := omega_le_two_log hDpos hDN
  have hDexp : (D : ℝ) ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have hE2 : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      have h1 := pow_le_pow_left₀ hEpos.le hEle 2
      have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
          q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [sq, ← exp_add]
        have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 *
            Lambda13 (P.N : ℝ) + 2)
            = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
        rw [this, exp_add, exp_log hq0]
      linarith only [h1, h2]
    have h3 : (D : ℝ) * q ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      linarith only [hDup, hE2, mul_pos hq0 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4))]
    have h4 : (D : ℝ) * q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) * q := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 hq0
  have hqBe : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
    (exp_le_exp.2 hBl1).trans (le_of_eq (exp_log hB0))
  have hDy : (D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) := by
    refine hDexp.trans ?_
    calc exp (4 * Lambda13 (P.N : ℝ) + 4)
        ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * (0.99 * (3 / 10))) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 * (3 / 10) : ℝ) := by
          rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 * (3 / 10) : ℝ) :=
          Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul hB0.le] <;> norm_num
      _ ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
  have hgcd : (Nat.gcd z0 D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hDpos (Nat.gcd_dvd_right z0 D)) hDy
  have hyy0 : (0 : ℝ) < y := by linarith only [hy1]
  have hQAP : D ≤ QAP y u := by
    unfold QAP x1
    apply Nat.le_floor
    refine hDy.trans ?_
    have e : ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) =
        (y : ℝ) ^ ((u : ℝ) / 2 - 1 / 16) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hyy0.le,
        ← Real.rpow_add hyy0]
      congr 1; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith only [hu10])
  have hFb : ∀ f ∈ Fbad P.N y u, ¬ f ∣ D := by
    intro f hf hfd
    have hf1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hf).1).1
    have hfD : f ≤ D := Nat.le_of_dvd hDpos hfd
    have hDfl : D ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := by
      apply Nat.le_floor
      refine hDy.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    omega
  -- the window
  have hLq : 8 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
    have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
    exact_mod_cast this
  have hq1r : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hqqq : (8 : ℝ) ≤ (q : ℝ) * q * q := by
    have h2 : (4 : ℝ) ≤ q * q := by nlinarith only [hq1r]
    have := mul_le_mul h2 hq1r (by norm_num) (by positivity)
    linarith only [this]
  have hG2 : (q : ℝ) * q * q / 2 ≤ P.G := by linarith only [hGq, hG1]
  have hLG : 4 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * d := by
    have hqdr : (q : ℝ) * q * q ≤ d := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL19pos.le
    have h3 : 8 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL19pos.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    linarith only [h1, h4, h7, hq0]
  have hT4 : (4 : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q := by
    rw [le_div_iff₀ hEpos]; linarith only [hLG]
  have hTmin4 : (4 : ℝ) ≤ P.Tmin q := hT4.trans hTr0
  have hDT : (D : ℝ) * P.Tmin q ≤ e29 * X / 64 := by
    have h1 : (D : ℝ) * P.Tmin q * q ≤
        ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) := by
      have := mul_le_mul hDup hTr1 (Nat.cast_nonneg _) (by positivity)
      calc (D : ℝ) * P.Tmin q * q = (D * q) * P.Tmin q := by ring
        _ ≤ _ := this
    have h3 : ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) =
        L13 P.N (-0.19) * d * P.Efun q / 4 + (P.Efun q : ℝ) ^ 2 / 4 := by field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 4 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 4 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 4 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 4000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      linarith only [this]
    have h6 : (D : ℝ) * P.Tmin q * q ≤ e29 * X / 64 * q := by
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      have h7 : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEGX]
      linarith only [h1, h3, h4, h5, h7, mul_nonneg he29p.le (mul_nonneg hEpos.le hG0.le)]
    exact le_of_mul_le_mul_right h6 hq0
  have hTminN : 4 ≤ P.Tmin q := by exact_mod_cast hTmin4
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hHz : 2 * (D : ℝ) * R ≤ (z0 : ℝ) / 2 := by
    have h1 : 2 * (D : ℝ) * R ≤ D * P.Tmin q := by
      have := mul_le_mul_of_nonneg_left hRle hDposr.le
      linarith only [this]
    have h2 : (z0 : ℝ) ≥ X / 8 := by rw [hz0R]; exact hzcpos
    linarith only [h1, hDT, h2, mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hRT : (P.Tmin q : ℝ) / 4 ≤ R := by linarith only [hRge, hTmin4]
  -- `E²/q ≤ e^{4Λ+4}`
  have hE2q : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have h1 := pow_le_pow_left₀ hEpos.le hEle 2
    have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
        q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      rw [sq, ← exp_add]
      have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 *
          Lambda13 (P.N : ℝ) + 2)
          = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
      rw [this, exp_add, exp_log hq0]
    linarith only [h1, h2]
  have hy17 : exp (17 * Lambda13 (P.N : ℝ)) ≤ (y : ℝ) := by
    calc exp (17 * Lambda13 (P.N : ℝ)) ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * 0.99) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 : ℝ) := by rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ ≤ (y : ℝ) := hy3
  have hbigA : 72 * ((P.nG : ℝ) * exp (4 * Lambda13 (P.N : ℝ) + 4)) ≤
      (y : ℝ) * L13 P.N (-0.19) := by
    have h1 : (72 : ℝ) ≤ exp 100 := by have := add_one_le_exp (100 : ℝ); linarith only [this]
    have h2 : exp 100 * exp (30 * P.llN ^ 2 + 1) * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
        exp (17 * Lambda13 (P.N : ℝ)) * L13 P.N (-0.19) := by
      unfold L13
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by linarith only [sq_nonneg P.llN, hL.lam, hL.lamll,
                               hL.llN_ge])
    have h3 := mul_le_mul h1 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4)).le
    have h5 := mul_le_mul_of_nonneg_right hy17 hL19pos.le
    linarith only [h2, h4, h5]
  have h3z : 3 * (z0 : ℝ) ≤ y * R := by
    have hEE : (P.Efun q : ℝ) * R ≥ L13 P.N (-0.19) * d / 4 := by
      have h1 : L13 P.N (-0.19) * d ≤ P.Tmin q * P.Efun q := by
        have := mul_le_mul_of_nonneg_right hTr0 hEpos.le
        have e : L13 P.N (-0.19) * d / P.Efun q * P.Efun q = L13 P.N (-0.19) * d := by field_simp
        linarith only [this, e, hTr0]
      have := mul_le_mul_of_nonneg_left hRT hEpos.le
      linarith only [h1, this]
    have h2 : 3 * (z0 : ℝ) * P.Efun q ≤ y * R * P.Efun q := by
      have hz3 : (z0 : ℝ) ≤ 3 * X := by rw [hz0R]; exact hzcup
      have h4 : 3 * (z0 : ℝ) * P.Efun q ≤ 9 * X * P.Efun q := by
        have := mul_le_mul_of_nonneg_right hz3 hEpos.le
        linarith only [this]
      have h5 : 9 * X * P.Efun q ≤ 18 * P.nG * d * (P.Efun q ^ 2 / q) := by
        have hXE : X * P.Efun q = (P.Efun q : ℝ) ^ 2 * P.G / q := by rw [hX]; ring
        have : (P.Efun q : ℝ) ^ 2 * P.G / q ≤ 2 * P.nG * d * ((P.Efun q : ℝ) ^ 2 / q) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq0]
          have := mul_le_mul_of_nonneg_left hGnd (sq_nonneg (P.Efun q : ℝ))
          linarith only [this]
        linarith only [hXE, this]
      have h6 : (P.Efun q : ℝ) ^ 2 / q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [div_le_iff₀ hq0]; linarith only [hE2q]
      have h7 : 18 * (P.nG : ℝ) * d * ((P.Efun q : ℝ) ^ 2 / q) ≤
          18 * P.nG * d * exp (4 * Lambda13 (P.N : ℝ) + 4) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      have h8 : 18 * (P.nG : ℝ) * d * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
          y * (L13 P.N (-0.19) * d / 4) := by
        have := mul_le_mul_of_nonneg_right hbigA (Nat.cast_nonneg (α := ℝ) d)
        linarith only [this]
      have h9 : (y : ℝ) * (L13 P.N (-0.19) * d / 4) ≤ y * (R * P.Efun q) := by
        have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith only [hEE]) hy0
      linarith only [h4, h5, h7, h8, h9]
    exact le_of_mul_le_mul_right h2 hEpos
  have hy3' : (y : ℝ) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have hy100 : (2 : ℝ) ^ 100 ≤ y := by exact_mod_cast hybd
    have h8 : (8 : ℝ) ≤ y := le_trans (by norm_num) hy100
    have : (8 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith only [h8]
    have e : ((y : ℝ) / 2) ^ (2 + 1) = (y : ℝ) * ((y : ℝ) ^ 2 / 8) := by ring
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left this hy0
    rw [e]; linarith only [this]
  have h6c : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have e : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) = 3 * z0 / R := by
      field_simp; ring
    rw [e, div_le_iff₀ hRpos]
    have := mul_le_mul_of_nonneg_right hy3' hRpos.le
    linarith only [h3z, this]
  -- Lemma 3.5(4)(b)
  have hAP4 : AP4Hyp P y u z0 D := ⟨hAdm, hωD, hgcd, le_trans hlogc (by norm_num)⟩
  have hbk := hap y u z0 R D 2 hAP4 (by norm_num) (by omega) hR1
  have key : avgW y u z0 D R ≤ 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 * nu (z0 : ℝ) y u := hbk h6c hHz
  have hK4 : 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 = 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by
    push_cast; ring
  rw [hK4] at key
  have hcn := hcont y u hAdm (z0 : ℝ) hz0pos (le_trans hlogc (by norm_num)) zb hdist
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have hν0 : 0 ≤ nu (z0 : ℝ) y u := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu zb y u := nu_nonneg43 _ _ _
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) y u ≤ 2 * nu zb y u := by linarith only [hc1, hc2, f2, hν0, hνb]
  have hK40 : 0 ≤ 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by positivity
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW y u z0 D R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1' : (0 : ℝ) < 2 * R + 1 := by positivity
  have hterm : ∀ t : ℕ, (w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) /
      q =
      z - t * δ' := by
    intro t
    have e : w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1)) =
        q * (z - t * δ') := by
      rw [hδ']; linear_combination hz - (t : ℤ) * σ * hδ
    rw [e]; exact Int.mul_ediv_cancel_left _ hqne
  have hsum : ∑ t ∈ Finset.range (2 * R + 1),
      (wt y u ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) := by
    simp only [hterm]
    have := sum_range_AP (fun x : ℤ => (wt y u x : ℝ)) z δ' R
    rw [this, hδ'abs, hz0Z, hzcZ]
  have hnu : P.nuB q s w = nu zb y u := rfl
  have hcast : ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  show ∑ t ∈ Finset.range (2 * R + 1), _ ≤ _
  rw [hsum, hcast, hnu, hS]
  calc (2 * (R : ℝ) + 1) * avgW y u z0 D R
      ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * nu (z0 : ℝ) y u) :=
        mul_le_mul_of_nonneg_left key hR1'.le
    _ ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * (2 * nu zb y u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν0le hK40) hR1'.le
    _ = _ := by ring


open Classical in
/-- **L4.3 depth-3 leaf (interior fibres, `D < D_min`)** (PDF p. 33): for distinct
`(a₁, b₁), (a₂, b₂) ∈ B*` on one lattice with `D < D_min`, Lemma 3.5(4)(b) with `u' = 2` along
the lines `(g₀ + a₂ t, g₁ + b₂ t)` gives `E_I[1_{I∖I_bdry} Y_{a₁}Y_{a₂}] ≤ (ln N)⁴ ν_{a₁}ν_{a₂}/q₀`
(shift averaging, `pair_AP_small` and `rho_total`, as for `far_pair`; the common work is
`pair_of_AP`).
Generalised (2026-11-27, the unused hypothesis `pairD < Dmin` removed) — deviates from the
original statement; can be undone. -/
theorem small_pair (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuB q s w * P.nuB q s w' / q) := by
  classical
  have H := ((pair_AP_small hC).and (rho_total hC)).and ((mu_step_nu hC).and Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨hAP, hrho⟩, hnu, hL⟩ := hH
  intro q s hs w hw w' hw' hne hcr
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hwB := (Finset.mem_filter.1 hw).1
  set C : ℝ := 2 * (20 * Real.sqrt ((P.tbar q s w).1 : ℕ) * 3 *
    (9 * Real.log ((P.tbar q s w).2 : ℕ)) ^ 2) with hC'
  have hC0 : 0 ≤ C := by rw [hC']; positivity
  have hSfin := pair_of_AP hP hL hs0 hw hw' hcr C hC0
    (fun σ hσ g hg hv => hAP q s hs0 w hw w' hw' hcr hne σ hσ g hg hv) (hrho q s hs0 w' hw')
    (hnu q s hs0 w' hw')
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set ν : ℝ := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  set ν' : ℝ := P.nuB q s w' with hν'
  have hν'0 : 0 ≤ ν' := P.nuB_nonneg q s w'
  refine hSfin.trans ?_
  have hIr : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hX : 0 ≤ ν * ((P.subBlock s).card * (ν' / q)) :=
    mul_nonneg hν0 (mul_nonneg hIr (div_nonneg hν'0 hq0.le))
  -- the constant `C (1 + 9ε) ≤ (ln N)^4`
  obtain ⟨hTG, -, -, -, -, -⟩ := zbar_facts hP hL hs0 hwB
  obtain ⟨-, -, -, -, -, hy4, hu4, -, -⟩ := hTG
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  rw [← htb] at hy4 hu4
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  have hUps : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN := hL.logN
  have hUc : Ups (P.N : ℝ) ^ 3 ≤ Real.log (P.N : ℝ) :=
    Ups_cube_le (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hU0 : (0 : ℝ) ≤ Ups (P.N : ℝ) := by linarith
  have hU1 : (1 : ℝ) ≤ Ups (P.N : ℝ) ^ 2 := by have := hL.U; nlinarith only [this]
  have hUU : Ups (P.N : ℝ) ≤ Ups (P.N : ℝ) ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_left hU1 hU0]
  have hu_log : (((P.tbar q s w).1 : ℕ) : ℝ) ≤ Real.log (P.N : ℝ) := by
    linarith
  have hy0 : (0 : ℝ) < (((P.tbar q s w).2 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (((P.tbar q s w).2 : ℕ) : ℝ) := by
      have : 1 ≤ (P.tbar q s w).2 := le_trans Nat.one_le_two_pow hybd
      exact_mod_cast this
    linarith
  have hy_log : Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ≤ Real.log (P.N : ℝ) := by
    refine Real.log_le_log hy0 ?_
    have : (P.tbar q s w).2 ≤ P.N := hy4.trans Params.Q0_le_N
    exact_mod_cast this
  have hu0' : (0 : ℝ) ≤ (((P.tbar q s w).1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hylog0 : 0 ≤ Real.log (((P.tbar q s w).2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans Nat.one_le_two_pow hybd)
  set Lg := Real.log (P.N : ℝ) with hLg
  set r := Real.sqrt Lg with hrdef
  have hr : (100 : ℝ) ≤ r := by
    have h1 : Real.sqrt (100 ^ 2) ≤ Real.sqrt Lg :=
        Real.sqrt_le_sqrt (by norm_num; linarith only [hlogN])
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsq : r * r = Lg := Real.mul_self_sqrt (by linarith)
  have hsu : Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) ≤ r := Real.sqrt_le_sqrt hu_log
  have hlog2 : Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ^ 2 ≤ Lg ^ 2 :=
    pow_le_pow_left₀ hylog0 hy_log 2
  have hCle : C ≤ 9720 * r * Lg ^ 2 := by
    rw [hC']
    have h1 : 2 * (20 * Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) * 3 *
        (9 * Real.log (((P.tbar q s w).2 : ℕ) : ℝ)) ^ 2) =
        9720 * (Real.sqrt (((P.tbar q s w).1 : ℕ) : ℝ) *
          Real.log (((P.tbar q s w).2 : ℕ) : ℝ) ^ 2) := by
      ring
    rw [h1]
    have h2 := mul_le_mul hsu hlog2 (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h2]
  have hcoef : C * (1 + 9 * ε) ≤ Lg ^ 4 := by
    have hr0 : 0 ≤ r := by linarith
    have a : (100 : ℝ) * 100 ≤ r * r := mul_le_mul hr hr (by norm_num) hr0
    have b : (100 : ℝ) * 100 * 100 ≤ r * r * r := mul_le_mul a hr (by norm_num) (by positivity)
    have hr3 : (10 : ℝ) ^ 6 ≤ r * r * r := by norm_num at b ⊢; linarith
    have hpos : 0 ≤ 9720 * r * Lg ^ 2 := by positivity
    have h1 : C * (1 + 9 * ε) ≤ 9720 * r * Lg ^ 2 * (1 + 9 * ε) :=
      mul_le_mul_of_nonneg_right hCle (by linarith)
    have h2 : 9720 * r * Lg ^ 2 * (1 + 9 * ε) ≤ 9721 * r * Lg ^ 2 := by
      have := mul_le_mul_of_nonneg_left hε1 hpos
      nlinarith
    have h3 : 9721 * r * Lg ^ 2 ≤ Lg ^ 4 := by
      have hL0 : 0 ≤ Lg ^ 2 := sq_nonneg _
      have e : Lg ^ 4 = Lg ^ 2 * (r * (r * r * r)) := by
        have : Lg = r * r := hsq.symm
        rw [this]; ring
      rw [e]
      nlinarith only [mul_nonneg hL0 hr0, mul_le_mul_of_nonneg_left hr3 (mul_nonneg hL0 hr0)]
    linarith
  have e5 : C * ν * ((1 + 9 * ε) * (P.subBlock s).card * (ν' / q)) =
      (C * (1 + 9 * ε)) * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  have e6 : Lg ^ 4 * (P.subBlock s).card * (ν * ν' / q) =
      Lg ^ 4 * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  rw [e5, e6]
  exact mul_le_mul_of_nonneg_right hcoef hX

open Classical in
/-- **L4.3 depth-3 leaf (sharp first moment)** (PDF p. 33): `E_I[Y_{a,b}] =
(1 + O(e^{−27(ln ln N)²})) ν_{a,b}/q₀`, so `(1 − 6e^{−27(ln ln N)²}) ∑_{B*} ν_{a,b}/q₀ ≤ μ_rat`
(the sharpening of `mu_step_exp`, which has the constant `1/2`). -/
theorem far_total_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (1 - 6 * exp (-27 * P.llN ^ 2)) * ∑ w ∈ P.Bstar q s, P.nuB q s w / q ≤ P.μrat q s := by
  classical
  have H := (mu_exp_fibre_sharp hC).and Params.evLargeN
  refine H.mono fun P hP ⟨hfib, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hApos : 0 < (P.block s.1).card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).1⟩
  have hBpos : 0 < (P.block s.2).card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).2⟩
  have hIpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hAr : (0 : ℝ) < (P.block s.1).card := by exact_mod_cast hApos
  have hBr : (0 : ℝ) < (P.block s.2).card := by exact_mod_cast hBpos
  have hIr : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hIpos
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * (P.block s.2).card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have ht : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  -- the sharp ratio `ε ≤ e^{−26 t²}/200`
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  have hfibre : ∀ w ∈ P.Bstar q s, (1 - 6 * ε) * ((P.subBlock s).card * (P.nuB q s w / q)) ≤
      ∑ g ∈ P.subBlock s, P.Yab q s w g := by
    intro w hw
    obtain ⟨A', hA'sub, hA'card, hf⟩ := hfib q s hs w hw
    have hnn : ∀ g0 ∈ P.block s.1, 0 ≤ ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := fun g0 _ =>
      Finset.sum_nonneg fun g1 _ => (Params.Yab_mem hP hL hs hw (g0, g1)).1
    have hsumP : ∑ g ∈ P.subBlock s, P.Yab q s w g =
        ∑ g0 ∈ P.block s.1, ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
      unfold Params.subBlock; rw [Finset.sum_product]
    set ν := P.nuB q s w with hν
    have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
    set c : ℝ := (1 - 5 * ε) * ((P.block s.2).card : ℝ) * (ν / q) with hc
    have hc0 : 0 ≤ c := by
      have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
      have h5 : 0 ≤ 1 - 5 * ε := by linarith
      exact mul_nonneg (mul_nonneg h5 hBr.le) this
    have hge : (A'.card : ℝ) * c ≤ ∑ g0 ∈ P.block s.1, ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) :=
        by
      calc (A'.card : ℝ) * c = ∑ _g0 ∈ A', c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g0 ∈ A', ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := Finset.sum_le_sum (hf)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA'sub fun g0 hg0 _ => hnn g0 hg0
    have h2 := mul_le_mul_of_nonneg_right hA'card hc0
    rw [hsumP]
    rw [hI]
    have hν' : 0 ≤ (P.block s.1).card * (P.block s.2).card * (ν / q) := by
      have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
      positivity
    have hε2 : 0 ≤ ε * ε * ((P.block s.1).card * (P.block s.2).card * (ν / q)) :=
      mul_nonneg (mul_nonneg hε0.le hε0.le) hν'
    have e : (1 - ε) * ((P.block s.1).card : ℝ) * c =
        (1 - 6 * ε + 5 * ε * ε) * ((P.block s.1).card * (P.block s.2).card * (ν / q)) := by
      rw [hc]; ring
    nlinarith
  have hsum := Finset.sum_le_sum hfibre
  rw [← Finset.mul_sum] at hsum
  have hrot : ∑ w ∈ P.Bstar q s, ((P.subBlock s).card * (P.nuB q s w / q)) =
      (P.subBlock s).card * ∑ w ∈ P.Bstar q s, P.nuB q s w / q := by rw [Finset.mul_sum]
  have hY := sum_Yab_eq P q s hIpos
  rw [hrot, hY] at hsum
  set S := ∑ w ∈ P.Bstar q s, P.nuB q s w / q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have hmain : (1 - 6 * ε) * S ≤ P.μrat q s := by
    have h : ((P.subBlock s).card : ℝ) * ((1 - 6 * ε) * S) ≤ (P.subBlock s).card * P.μrat q s := by
      linarith
    exact le_of_mul_le_mul_left h hIr
  exact hmain

open Classical in
/-- **L4.3 depth-3 leaf (first moment, `1 + e^{−26(ln ln N)²}` form)**: `∑_{B*} ν_{a,b}/q₀ ≤
(1 + e^{−26(ln ln N)²}) μ_rat` (from `far_total_sharp`; `e^{−27 t²} ≤ e^{−26 t²}/200`). -/
theorem far_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, P.nuB q s w / q ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s := by
  classical
  refine ((far_total_sharp hC).and Params.evLargeN).mono fun P hP ⟨hsh, hL⟩ => ?_
  intro q s hs
  have hmain := hsh q s hs
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have h1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, h1]; linarith
  set S := ∑ w ∈ P.Bstar q s, P.nuB q s w / q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have he0 : 0 < exp (-26 * P.llN ^ 2) := exp_pos _
  have he1 : exp (-26 * P.llN ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hεe := mul_le_mul_of_nonneg_left he1 hε0.le
  have hk : 1 ≤ (1 + exp (-26 * P.llN ^ 2)) * (1 - 6 * ε) := by nlinarith
  calc S ≤ S * ((1 + exp (-26 * P.llN ^ 2)) * (1 - 6 * ε)) := le_mul_of_one_le_right hS0 hk
    _ = (1 + exp (-26 * P.llN ^ 2)) * ((1 - 6 * ε) * S) := by ring
    _ ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s :=
        mul_le_mul_of_nonneg_left hmain (by linarith)

end IntegerFactorization
