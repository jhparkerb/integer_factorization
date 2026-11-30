import IntegerFactorization.Sec6.LapSampler

/-!
# Lemma 4.2(2), the law of the sampler (PDF pp. 29–30)

`P_alg` is the law of the paper's zero-error Las Vegas sampler: the radii `R ∼ ∏ᵢ q̃(Rᵢ)`, then
`c̃` exactly uniform on `L̃_N ∩ B_R` (PDF p. 30: "Given independent `R₀, …, R_d ∼ q̃`, … To draw
exactly from `Unif(L̃_N ∩ B_R)` …"):
`P_alg(c̃) = ∑_R ∏ᵢ q̃(Rᵢ) · 1[c̃ ∈ L̃_N ∩ B_R] / |L̃_N ∩ B_R|`.

The capped sampler `lapSampler` (PDF p. 29: "Capping its inner LLL-box rejection loop …") returns
`none` on a timeout. Its law is `P_alg` up to the timeout mass: every `c̃` has probability
`≤ P_alg(c̃)` (`lapSampler_some_le`), the timeout has probability `≤ e^{−5(ln N)²}`
(`lapSampler_none_le`), and the probabilities sum to `1` (`lapSampler_mass`), so
`∑_{c̃} (P_alg(c̃) − Pr[c̃]) = Pr[timeout] ≤ e^{−5(ln N)²}`.

The paper's conclusion (PDF p. 30): "For every `c̃ ∈ L̃_N ∩ B̃`, telescoping
`∑_{R=m}^{W} π̂(R) = ζ̂^m` and using `(d+1) α_Lap W_cut ≤ L_N(2/3, −0.98)` gives
`P_alg(c̃) = N Ẑ₁^{−(d+1)} (1 + O(L_N(2/3, −0.98))) G_Lap(c̃)`, whence
`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`." (`Palg_near`, with the `O`-constant `1`; `Palg_tv`.)
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-- A computation returning a value on every coin sequence, with countably many possible outputs,
whose output has probability `0` off a finite set `s`: its output probabilities on `s` sum to `1`.
-/
theorem sum_outProb_eq_one [DecidableEq α] [Countable α] {c : Comp α} (hc : c.Meas)
    (hh : c.Returns) (s : Finset α) (h0 : ∀ v ∉ s, c.outProb (· = v) = 0) :
    ∑ v ∈ s, c.outProb (· = v) = 1 := by
  have hnull : coinMeasure {ω | ∀ v ∈ s, c.out ω ≠ some v} = 0 := by
    refine measure_mono_null (t := ⋃ v : α, {ω | v ∉ s ∧ c.out ω = some v}) ?_
      (measure_iUnion_null fun v => ?_)
    · intro ω hω
      obtain ⟨⟨v, k⟩, hv⟩ := Option.isSome_iff_exists.1 (hh ω)
      have ho : c.out ω = some v := by simp [out, hv]
      exact Set.mem_iUnion.2 ⟨v, fun hvs => hω v hvs ho, ho⟩
    · by_cases hv : v ∈ s
      · simp [hv]
      · refine measure_mono_null (fun ω hω => ?_)
          (show coinMeasure {ω | ∃ v', c.out ω = some v' ∧ v' = v} = 0 from h0 v hv)
        exact ⟨v, hω.2, rfl⟩
  have h := lintegral_out_eq_sum hc s hnull (fun _ => 1)
  simp only [one_mul] at h
  rw [← h]
  have : ∀ ω, (c.out ω).elim 0 (fun _ => (1 : ℝ≥0∞)) = 1 := fun ω => by
    obtain ⟨⟨v, k⟩, hv⟩ := Option.isSome_iff_exists.1 (hh ω)
    simp [out, hv]
  simp [this]

end Comp

namespace Params

/-- The numerical facts the law of the sampler uses (PDF p. 30), with `ε = L_N(2/3, −0.98)`:
`(d+1) W^{−2} ≤ ε/10`, `2(d+1) W^{−4} ≤ ε/10`, `L_N(2/3, −3.8) ≤ ε/10`,
`(d+1) α_Lap W_cut ≤ ε/2` (the paper's "`(d+1) α_Lap W_cut ≤ L_N(2/3, −0.98)`", with the
constant `1/2`), `ε ≤ 1/10` and `3ε ≤ L_N(2/3, −1/2)`. -/
def LawNum (P : Params) : Prop :=
  ((P.d : ℝ) + 1) * (1 / (P.W : ℝ) ^ 2) ≤ L23 P.N (-0.98) / 10 ∧
  ((P.d : ℝ) + 1) * (2 / (P.W : ℝ) ^ 4) ≤ L23 P.N (-0.98) / 10 ∧
  L23 P.N (-3.8) ≤ L23 P.N (-0.98) / 10 ∧
  ((P.d : ℝ) + 1) * (P.αL * P.Wcut) ≤ L23 P.N (-0.98) / 2 ∧
  L23 P.N (-0.98) ≤ 1 / 10 ∧ 3 * L23 P.N (-0.98) ≤ L23 P.N (-1 / 2)

end Params

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open Params

/-- The radii's range `{W_cut, …, W}^{d+1}` (PDF p. 30: "`Rᵢ ∈ {W_cut, …, W}`"). -/
def radBox : Finset (Fin (C.d + 1) → ℕ) := Fintype.piFinset fun _ => Finset.Icc C.P.Wcut C.P.W

/-- `∏ᵢ q̃(Rᵢ)`, the law of the radii (PDF p. 30: "independent `R₀, …, R_d ∼ q̃`"). -/
noncomputable def qR (R : Fin (C.d + 1) → ℕ) : ℝ := ∏ i, C.P.qTil C.P.zetaNum (R i)

open Classical in
/-- **`P_alg`** (Lemma 4.2(2), PDF pp. 29–30): the law of the zero-error Las Vegas sampler, the
radii `R ∼ ∏ᵢ q̃(Rᵢ)`, then `c̃ ∼ Unif(L̃_N ∩ B_R)` exactly:
`P_alg(c̃) = ∑_R ∏ᵢ q̃(Rᵢ) · 1[c̃ ∈ L̃_N ∩ B_R] / |L̃_N ∩ B_R|`. -/
noncomputable def Palg (c : C.Vec) : ℝ :=
  ∑ R ∈ C.radBox, C.qR R * if c ∈ C.LNR R then ((C.LNR R).card : ℝ)⁻¹ else 0

/-! ### The radii -/

section Radii

variable {C} (hR : RadiusParams C.P)
include hR

theorem qTil_pos {R : ℕ} (h1 : C.P.Wcut ≤ R) (h2 : R ≤ C.P.W) :
    0 < C.P.qTil C.P.zetaNum R := by
  unfold qTil
  have := hR.radiusGood.2 R h1 h2
  exact div_pos (Int.cast_pos.2 (sub_pos.2 this)) (by positivity)

theorem qR_nonneg {R : Fin (C.d + 1) → ℕ} (hRb : R ∈ C.radBox) : 0 ≤ C.qR R := by
  refine Finset.prod_nonneg fun i _ => ?_
  have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hRb i)
  exact (qTil_pos hR this.1 this.2).le

/-- **The radii's law** (PDF p. 30, "independent `R₀, …, R_d ∼ q̃`"):
`Pr[(R₀, …, R_d) = R] = ∏ᵢ q̃(Rᵢ)` on `{W_cut, …, W}^{d+1}`, `0` elsewhere. -/
theorem radii_law [StatedStepCosts prim.C] (R : Fin (C.d + 1) → ℕ) :
    (C.P.radiusSampler prim).outProb (· = R) =
      if R ∈ C.radBox then ENNReal.ofReal (C.qR R) else 0 := by
  rw [radiusSampler_law]
  simp only [C.P.radiusDraw_law prim hR.radiusGood]
  split_ifs with h
  · rw [qR, ENNReal.ofReal_prod_of_nonneg fun i _ => by
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h i)
      exact (qTil_pos hR this.1 this.2).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_left (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h i))]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (C.P.Wcut ≤ R i ∧ R i ≤ C.P.W) := by
      by_contra hc
      exact h (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (not_not.1 fun hi => hc ⟨i, hi⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Telescoping `q̃(R) = S̃(R) − S̃(R+1)`: `∑_{R=m}^{W} q̃(R) = S̃(m)`. -/
theorem sum_qTil_Icc {m : ℕ} (hm1 : C.P.Wcut ≤ m) (hm2 : m ≤ C.P.W + 1) :
    ∑ R ∈ Finset.Icc m C.P.W, C.P.qTil C.P.zetaNum R =
      (C.P.sTil C.P.zetaNum m : ℝ) / 2 ^ (4 * C.P.prec) := by
  have hWc := hR.radiusGood.1
  obtain ⟨k, rfl⟩ : ∃ k, m = C.P.W + 1 - k := ⟨C.P.W + 1 - m, by omega⟩
  induction k with
  | zero =>
    rw [Nat.sub_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sTil_W_succ _ _ hWc]
    simp
  | succ k ih =>
    by_cases hk : k < C.P.W + 1
    · rw [Params.Icc_eq_insert (by omega), Finset.sum_insert (by simp), qTil,
        show C.P.W + 1 - (k + 1) + 1 = C.P.W + 1 - k by omega, ih (by omega) (by omega)]
      push_cast
      ring
    · rw [show C.P.W + 1 - (k + 1) = C.P.W + 1 - k by omega]; exact ih (by omega) (by omega)

/-- `∑_{R=W_cut}^{W} q̃(R) = 1`. -/
theorem sum_qTil : ∑ R ∈ Finset.Icc C.P.Wcut C.P.W, C.P.qTil C.P.zetaNum R = 1 := by
  rw [sum_qTil_Icc hR le_rfl (by have := hR.radiusGood.1; omega), sTil_Wcut]
  push_cast
  exact div_self (by positivity)

/-- The radii's law has mass `1`: `∑_R ∏ᵢ q̃(Rᵢ) = 1`. -/
theorem sum_qR : ∑ R ∈ C.radBox, C.qR R = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin (C.d + 1) => Finset.Icc C.P.Wcut C.P.W)
    (fun _ j => C.P.qTil C.P.zetaNum j)
  rw [radBox]
  simp only [qR]
  rw [← h]
  simp [sum_qTil hR]

theorem radii_ae [StatedStepCosts prim.C] :
    coinMeasure {ω | ∀ v ∈ C.radBox, (C.P.radiusSampler prim).out ω ≠ some v} = 0 := by
  classical
  refine Comp.ae_mem_of_sum (C.P.meas_radiusSampler prim) _ ?_
  rw [Finset.sum_congr rfl fun R hRb => by rw [radii_law prim hR, ite_eq_left hRb],
    ← ENNReal.ofReal_sum_of_nonneg fun R hRb => qR_nonneg hR hRb, sum_qR hR, ENNReal.ofReal_one]

end Radii


theorem radBox_le {R : Fin (C.d + 1) → ℕ} (hRb : R ∈ C.radBox) :
    (∀ i, C.P.Wcut ≤ R i) ∧ ∀ i, R i ≤ C.P.W :=
  ⟨fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hRb i)).1,
    fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hRb i)).2⟩

theorem Palg_nonneg (hR : RadiusParams C.P) (c : C.Vec) : 0 ≤ C.Palg c :=
  Finset.sum_nonneg fun R hRb => mul_nonneg (qR_nonneg hR hRb) (by split_ifs <;> positivity)

/-- **`P_alg` lives on `L̃_N ∩ B̃`** (Lemma 4.2(2): "outputting `c̃ ∈ L̃_N ∩ B̃`"). -/
theorem Palg_out {c : C.Vec} (hc : c ∉ C.LNBt) : C.Palg c = 0 := by
  classical
  refine Finset.sum_eq_zero fun R hRb => ?_
  rw [ite_eq_right fun h => hc (C.LNR_subset_LNBt (C.radBox_le hRb).2 h), mul_zero]


/-! ### `P_alg(c̃) = N Ẑ₁^{−(d+1)} (1 + O(L_N(2/3, −0.98))) G_Lap(c̃)` -/

/-- One coordinate: with `mᵢ = max(|c̃ᵢ|, W_cut)` (the least radius `Rᵢ ≥ W_cut` with
`|c̃ᵢ| ≤ Rᵢ`), `ζ̂^{mᵢ}` is `e^{−α_Lap |c̃ᵢ|}` up to the factors `(1 − 2W^{−4}) e^{−α_Lap W_cut}`
and `e^{2W^{−4}}` (from `|ζ̂ − e^{−α_Lap}| ≤ W^{−5}`, PDF p. 30). -/
theorem zpow_bounds {P : Params} (hR : RadiusParams P) {a : ℕ} (ha : a ≤ P.W) :
    (1 - 2 / (P.W : ℝ) ^ 4) * exp (-(P.αL * P.Wcut)) * exp (-(P.αL * a)) ≤
        P.zq P.zetaNum ^ max a P.Wcut ∧
      P.zq P.zetaNum ^ max a P.Wcut ≤ exp (2 / (P.W : ℝ) ^ 4) * exp (-(P.αL * a)) := by
  obtain ⟨hW2, hWc, -, hα4, -⟩ := id hR
  obtain ⟨hz0, -, hz, -⟩ := hR.zeta_facts
  obtain ⟨hρ, -, -⟩ := hR.rho_facts
  obtain ⟨hα0, -, -⟩ := hR.αL_facts
  set z := P.zq P.zetaNum
  set e := exp (-P.αL)
  set m := max a P.Wcut
  have hW0 : (0 : ℝ) < P.W := by linarith
  have hm : (m : ℝ) ≤ P.W := by exact_mod_cast max_le ha hWc
  have hm1 : (a : ℝ) ≤ m := by exact_mod_cast le_max_left a P.Wcut
  have hm2 : (m : ℝ) ≤ a + P.Wcut := by
    have : m ≤ a + P.Wcut := max_le (by omega) (by omega)
    exact_mod_cast this
  -- `e ≥ 1/2`
  have he2 : (1 : ℝ) / 2 ≤ e := by
    have h1 : exp P.αL ≤ 1 + 2 * P.αL := exp_le_one_add_two hα0 (by linarith)
    have h2 : e * exp P.αL = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos P.αL]
  set δ := 2 / (P.W : ℝ) ^ 5
  have hW5 : (0 : ℝ) < (P.W : ℝ) ^ 5 := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one hW5]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW2 5]
  have hinvW : 1 / (P.W : ℝ) ^ 5 ≤ e * δ := by
    have : e * δ = 2 * e / (P.W : ℝ) ^ 5 := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hW5.le
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hzlo : e * (1 - δ) ≤ z := by nlinarith
  have hzhi : z ≤ e * (1 + δ) := by nlinarith
  have hmδ : (m : ℝ) * δ ≤ 2 / (P.W : ℝ) ^ 4 := by
    have : (m : ℝ) * δ = 2 * m / (P.W : ℝ) ^ 5 := by ring
    rw [this, div_le_div_iff₀ hW5 (by positivity)]
    have : (P.W : ℝ) ^ 5 = P.W * P.W ^ 4 := by ring
    rw [this]; nlinarith [pow_pos hW0 4]
  have hem : e ^ m = exp (-(P.αL * m)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hepos : 0 < e := exp_pos _
  constructor
  · have h1 : e ^ m * (1 - (m : ℝ) * δ) ≤ z ^ m := by
      calc e ^ m * (1 - (m : ℝ) * δ) ≤ e ^ m * (1 - δ) ^ m := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hepos.le _)
            have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) m
            rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
            linarith
        _ = (e * (1 - δ)) ^ m := (mul_pow _ _ _).symm
        _ ≤ z ^ m := pow_le_pow_left₀ (mul_nonneg hepos.le (by linarith)) hzlo m
    have h2 : exp (-(P.αL * P.Wcut)) * exp (-(P.αL * a)) ≤ e ^ m := by
      rw [hem, ← exp_add]; apply exp_le_exp.2; nlinarith
    have h3 : (0 : ℝ) ≤ 1 - 2 / (P.W : ℝ) ^ 4 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW2 4]
    calc (1 - 2 / (P.W : ℝ) ^ 4) * exp (-(P.αL * P.Wcut)) * exp (-(P.αL * a))
        = (1 - 2 / (P.W : ℝ) ^ 4) * (exp (-(P.αL * P.Wcut)) * exp (-(P.αL * a))) := by ring
      _ ≤ (1 - (m : ℝ) * δ) * e ^ m :=
          mul_le_mul (by linarith) h2 (by positivity) (by nlinarith)
      _ = e ^ m * (1 - (m : ℝ) * δ) := by ring
      _ ≤ z ^ m := h1
  · calc z ^ m ≤ (e * (1 + δ)) ^ m := pow_le_pow_left₀ hz0.le hzhi m
      _ = e ^ m * (1 + δ) ^ m := mul_pow _ _ _
      _ ≤ e ^ m * exp ((m : ℝ) * δ) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hepos.le _)
          calc (1 + δ) ^ m ≤ exp δ ^ m :=
                pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp δ]) m
            _ = exp ((m : ℝ) * δ) := (Real.exp_nat_mul _ _).symm
      _ ≤ exp (-(P.αL * a)) * exp (2 / (P.W : ℝ) ^ 4) := by
          rw [hem]
          exact mul_le_mul (exp_le_exp.2 (by nlinarith)) (exp_le_exp.2 hmδ) (exp_pos _).le
            (exp_pos _).le
      _ = exp (2 / (P.W : ℝ) ^ 4) * exp (-(P.αL * a)) := mul_comm _ _

/-- `mᵢ = max(|c̃ᵢ|, W_cut)`. -/
def mcut (c : C.Vec) (i : Fin (C.d + 1)) : ℕ := max (c i).natAbs C.P.Wcut

open Classical in
/-- **Telescoping over the radii** (PDF p. 30: "telescoping `∑_{R=m}^{W} π̂(R) = ζ̂^m`"):
`∑_{R ∈ {W_cut,…,W}^{d+1}, |c̃ᵢ| ≤ Rᵢ ∀i} ∏ᵢ π̂(Rᵢ) = ∏ᵢ ζ̂^{mᵢ}`. -/
theorem sum_box_piHat (hWc : C.P.Wcut ≤ C.P.W) (c : C.Vec) (hc : ∀ i, (c i).natAbs ≤ C.P.W) :
    ∑ R ∈ C.radBox, (if ∀ i, |c i| ≤ R i then ∏ i, C.P.piHat C.P.zetaNum (R i) else 0) =
      ∏ i, C.P.zq C.P.zetaNum ^ C.mcut c i := by
  rw [← Finset.sum_filter]
  have hset : C.radBox.filter (fun R => ∀ i, |c i| ≤ R i) =
      Fintype.piFinset fun i => Finset.Icc (C.mcut c i) C.P.W := by
    ext R
    simp only [radBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mcut, max_le_iff,
      Int.abs_eq_natAbs]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨⟨by exact_mod_cast h2 i, (h1 i).1⟩, (h1 i).2⟩
    · intro h
      exact ⟨fun i => ⟨(h i).1.2, (h i).2⟩, fun i => by exact_mod_cast (h i).1.1⟩
  rw [hset, ← Finset.prod_univ_sum (fun i => Finset.Icc (C.mcut c i) C.P.W)
    (fun _ R => C.P.piHat C.P.zetaNum R)]
  exact Finset.prod_congr rfl fun i _ =>
    C.P.sum_piHat_Icc C.P.zetaNum (max_le (hc i) hWc)


/-- `∏ᵢ ζ̂^{mᵢ}` is `G_Lap(c̃) = e^{−α_Lap ‖c̃‖₁}` up to `((1 − 2W^{−4}) e^{−α_Lap W_cut})^{d+1}`
and `e^{2(d+1)W^{−4}}`. -/
theorem prod_zpow_bounds (hR : RadiusParams C.P) (c : C.Vec) (hc : ∀ i, (c i).natAbs ≤ C.P.W) :
    ((1 - 2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * C.P.Wcut))) ^ (C.d + 1) *
        exp (-(C.P.αL * C.l1 c)) ≤ ∏ i, C.P.zq C.P.zetaNum ^ C.mcut c i ∧
      ∏ i, C.P.zq C.P.zetaNum ^ C.mcut c i ≤
        exp (2 / (C.P.W : ℝ) ^ 4) ^ (C.d + 1) * exp (-(C.P.αL * C.l1 c)) := by
  obtain ⟨hW2, -⟩ := id hR
  have hl1 : exp (-(C.P.αL * C.l1 c)) = ∏ i, exp (-(C.P.αL * (c i).natAbs)) := by
    rw [← Real.exp_sum]; congr 1
    simp only [l1, Nat.cast_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  have h3 : (0 : ℝ) ≤ 1 - 2 / (C.P.W : ℝ) ^ 4 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW2 4]
  have hlo : ((1 - 2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * C.P.Wcut))) ^ (C.d + 1) *
      exp (-(C.P.αL * C.l1 c)) = ∏ i, (1 - 2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * C.P.Wcut)) *
        exp (-(C.P.αL * (c i).natAbs)) := by
    rw [hl1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhi : exp (2 / (C.P.W : ℝ) ^ 4) ^ (C.d + 1) * exp (-(C.P.αL * C.l1 c)) =
      ∏ i, exp (2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * (c i).natAbs)) := by
    rw [hl1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hlo, hhi]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (zpow_bounds hR (hc i)).1,
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg hR.zeta_facts.1.le _)
      fun i _ => (zpow_bounds hR (hc i)).2⟩

/-- The numerical step: `1 − ε ≤ (1 − w)^k (1 + L)^{−1} ((1 − b) e^{−x})^k` and
`(1 + w)^k (1 − L)^{−1} e^{bk} ≤ 1 + ε` when `kw, kb, L ≤ ε/10`, `kx ≤ ε/2`, `ε ≤ 1/10`. -/
theorem num_bounds {k : ℕ} {w b L x ε : ℝ} (hk : 1 ≤ k) (hw : 0 ≤ w) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hx : 0 ≤ x) (hkw : k * w ≤ ε / 10) (hkb : k * b ≤ ε / 10) (hLε : L ≤ ε / 10)
    (hkx : k * x ≤ ε / 2) (hε : ε ≤ 1 / 10) :
    1 - ε ≤ (1 - w) ^ k / (1 + L) * ((1 - b) * exp (-x)) ^ k ∧
      (1 + w) ^ k / (1 - L) * exp b ^ k ≤ 1 + ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw1 : w ≤ ε / 10 := le_trans (le_mul_of_one_le_left hw hk') hkw
  have hb1 : b ≤ ε / 10 := le_trans (le_mul_of_one_le_left hb hk') hkb
  constructor
  · have h1 : 1 - k * w ≤ (1 - w) ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -w by linarith) k
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this; exact this
    have h2 : 1 - k * b ≤ (1 - b) ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -b by linarith) k
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this; exact this
    have h3 : 1 - k * x ≤ exp (-x) ^ k := by
      rw [← Real.exp_nat_mul]; have := add_one_le_exp (k * -x); linarith
    have h4 : 1 - L ≤ 1 / (1 + L) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have e : (1 - w) ^ k / (1 + L) * ((1 - b) * exp (-x)) ^ k =
        (1 - w) ^ k * (1 / (1 + L)) * ((1 - b) ^ k * exp (-x) ^ k) := by
      rw [mul_pow]; ring
    rw [e]
    have a1 : 0 ≤ 1 - k * w := by linarith
    have a2 : 0 ≤ 1 - k * b := by linarith
    have a3 : 0 ≤ 1 - k * x := by linarith
    have a4 : 0 ≤ 1 - L := by linarith
    calc 1 - ε ≤ (1 - k * w) * (1 - L) * ((1 - k * b) * (1 - k * x)) := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) hw) hL,
            mul_nonneg (mul_nonneg a1 a4)
            (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) hb) (mul_nonneg (by linarith :
              (0:ℝ) ≤ k) hx)), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) hw) hL,
            mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) hb) (mul_nonneg (by linarith :
              (0:ℝ) ≤ k) hx), mul_nonneg a1 a4]
      _ ≤ (1 - w) ^ k * (1 / (1 + L)) * ((1 - b) ^ k * exp (-x) ^ k) :=
          mul_le_mul (mul_le_mul h1 h4 a4 (le_trans a1 h1)) (mul_le_mul h2 h3 a3 (le_trans a2 h2))
            (mul_nonneg a2 a3) (mul_nonneg (le_trans a1 h1) (by positivity))
  · have h1 : (1 + w) ^ k ≤ exp (k * w) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp w]) k
    have h2 : 1 / (1 - L) ≤ exp (2 * L) := by
      rw [div_le_iff₀ (by linarith)]
      have := add_one_le_exp (2 * L)
      nlinarith [exp_pos (2 * L)]
    have h3 : exp b ^ k = exp (k * b) := (Real.exp_nat_mul _ _).symm
    have e : (1 + w) ^ k / (1 - L) * exp b ^ k = (1 + w) ^ k * (1 / (1 - L)) * exp b ^ k := by ring
    rw [e, h3]
    calc (1 + w) ^ k * (1 / (1 - L)) * exp (k * b) ≤ exp (k * w) * exp (2 * L) * exp (k * b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by
            have : 0 < 1 - L := by linarith
            positivity) (exp_pos _).le) (exp_pos _).le
      _ = exp (k * w + 2 * L + k * b) := by rw [← exp_add, ← exp_add]
      _ ≤ 1 + 2 * (k * w + 2 * L + k * b) :=
          exp_le_one_add_two (by positivity) (by linarith)
      _ ≤ 1 + ε := by linarith

/-! ### The capped sampler's law -/

section Capped

variable {C} (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp) (hR : RadiusParams C.P)

include hP hL hH in
/-- `L̃_N ∩ B_R ≠ ∅` for radii `Rᵢ ≥ W_cut` (`latCount`). -/
theorem LNR_card_pos {R : Fin (C.d + 1) → ℕ} (hRw : ∀ i, C.P.Wcut ≤ R i) :
    0 < (C.LNR R).card := by
  have hc := abs_le.1 (Params.latCount C hP hL hH.1 R hRw)
  have hLc := (Params.latLarge hP hL).Lc_le
  have hpos : 0 < ∏ i, (2 * (R i : ℝ) + 1) := Finset.prod_pos fun i _ => by positivity
  by_contra h
  have h0 : (C.LNR R).card = 0 := by omega
  rw [h0, Nat.cast_zero, mul_zero] at hc
  nlinarith [hc.1]

include hP hL hH hR in
/-- **`P_alg` has mass `1`** on `L̃_N ∩ B̃`. -/
theorem sum_Palg : ∑ c ∈ C.LNBt, C.Palg c = 1 := by
  classical
  unfold Palg
  rw [Finset.sum_comm]
  rw [← sum_qR hR]
  refine Finset.sum_congr rfl fun R hRb => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.2
    (C.LNR_subset_LNBt (C.radBox_le hRb).2), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast (LNR_card_pos hP hL hH (C.radBox_le hRb).1).ne'), mul_one]

include hP hL hH in
/-- `N ≠ 0`, `gcd(g₁, N) = 1`, `gcd(3 g₁^d, N) = 1` (Definition 4.1). -/
theorem ctx_facts : C.N ≠ 0 ∧ Nat.Coprime C.g₁ C.N ∧ Nat.Coprime (3 * C.g₁ ^ C.d) C.N := by
  obtain ⟨hBH, -, -, -, -, -, hg⟩ := hH.1
  have hB := Params.B_ge hP hL
  have hN : C.N ≠ 0 := by have := hP.four_le_N; show C.P.N ≠ 0; omega
  have hg1 : Nat.Coprime C.g₁ C.N := Nat.Coprime.coprime_mul_left hg
  have h3 : Nat.Coprime 3 C.N := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have := hBH 3 Nat.prime_three h
    have : 2 ^ 100 < 3 := lt_of_le_of_lt hB this
    norm_num at this
  exact ⟨hN, hg1, Nat.coprime_mul_iff_left.2 ⟨h3, Nat.Coprime.pow_left _ hg1⟩⟩

include hP hL hH hR in
/-- **The sampler's law is the mixture over the radii** (PDF p. 30): for any event `Q`,
`Pr_{lapSampler}[Q] = ∑_R ∏ᵢ q̃(Rᵢ) · Pr_{latDraw(R)}[Q]`. -/
theorem lapSampler_outProb [StatedStepCosts prim.C] (Q : Option C.Vec → Prop) :
    (C.lapSampler prim).outProb Q = ∑ R ∈ C.radBox,
      ENNReal.ofReal (C.qR R) * (Params.latDraw prim C.P C.mN C.rN R).outProb Q := by
  classical
  obtain ⟨hN, hc1, hc3⟩ := ctx_facts hP hL hH
  rw [lapSampler, Comp.outProb_bind_out (C.P.meas_radiusSampler prim) fun R =>
    Comp.meas_bind (C.meas_mNC prim) fun _ => Comp.meas_bind (C.meas_rNC prim) fun _ =>
      Params.meas_latDraw prim C.P _ _ _]
  have hinner : ∀ R, (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDraw prim C.P m r R).outProb Q = (Params.latDraw prim C.P C.mN C.rN R).outProb Q :=
    fun R => by
      rw [Comp.outProb_det_bind (C.meas_mNC prim) (C.out_mNC prim hN hc1) (fun _ =>
        Comp.meas_bind (C.meas_rNC prim) fun _ => Params.meas_latDraw prim C.P _ _ _),
        Comp.outProb_det_bind (C.meas_rNC prim) (C.out_rNC prim hN hc3) (fun _ =>
          Params.meas_latDraw prim C.P _ _ _)]
  simp only [hinner]
  rw [Comp.lintegral_out_eq_sum (C.P.meas_radiusSampler prim) C.radBox (radii_ae prim hR)]
  exact Finset.sum_congr rfl fun R hRb => by rw [radii_law prim hR, ite_eq_left hRb, mul_comm]

include hP hL hH in
/-- **One lattice draw: uniform on `L̃_N ∩ B_R` given acceptance, mass `1`** (PDF p. 30): every
`c̃ ∈ L̃_N ∩ B_R` has the same probability `κ`, every other `c̃` probability `0`, and
`|L̃_N ∩ B_R| κ + Pr[timeout] = 1`. -/
theorem latDraw_mass [StatedStepCosts prim.C] (R : Fin (C.d + 1) → ℕ) :
    ∃ κ : ℝ≥0∞, (∀ c, (Params.latDraw prim C.P C.mN C.rN R).outProb (· = some c) =
        if c ∈ C.LNR R then κ else 0) ∧
      (C.LNR R).card * κ + (Params.latDraw prim C.P C.mN C.rN R).outProb (· = none) = 1 := by
  classical
  obtain ⟨κ, h1, h2⟩ := latDraw_some prim C hP hL hH.1 R
  have hval : ∀ c, (Params.latDraw prim C.P C.mN C.rN R).outProb (· = some c) =
      if c ∈ C.LNR R then κ else 0 := by
    intro c
    split_ifs with h
    · exact h1 c (C.mem_LNR.1 h).1 (C.mem_LNR.1 h).2
    · exact h2 c fun h' => h (C.mem_LNR.2 h')
  refine ⟨κ, hval, ?_⟩
  have hm := Comp.sum_outProb_eq_one (Params.meas_latDraw prim C.P C.mN C.rN R)
    (Params.returns_latDraw prim C.P C.mN C.rN R) (insert none ((C.LNR R).image some))
    (fun v hv => by
      rcases v with _ | c
      · exact absurd (Finset.mem_insert_self _ _) hv
      · rw [hval, ite_eq_right fun h =>
          hv (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))])
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hm
  rw [← hm, add_comm]
  congr 1
  rw [Finset.sum_congr rfl fun c hc => by rw [hval, ite_eq_left hc], Finset.sum_const, nsmul_eq_mul]


include hP hL hH in
/-- One lattice draw gives `c̃` with probability `≤ 1[c̃ ∈ L̃_N ∩ B_R] / |L̃_N ∩ B_R|`. -/
theorem latDraw_some_le [StatedStepCosts prim.C] (R : Fin (C.d + 1) → ℕ) (c : C.Vec) :
    (Params.latDraw prim C.P C.mN C.rN R).outProb (· = some c) ≤
      ENNReal.ofReal (if c ∈ C.LNR R then ((C.LNR R).card : ℝ)⁻¹ else 0) := by
  obtain ⟨κ, hv, hm⟩ := latDraw_mass prim hP hL hH R
  rw [hv c]
  split_ifs with h
  · have hn : (0 : ℝ) < (C.LNR R).card := by exact_mod_cast Finset.card_pos.2 ⟨c, h⟩
    rw [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast, ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hm ▸ le_self_add
  · exact zero_le

include hP hL hH in
/-- One lattice draw with radii in `{W_cut, …, W}`: timeout plus the outputs in `L̃_N ∩ B̃`
have probability `1`. -/
theorem latDraw_mass_LNBt [StatedStepCosts prim.C] {R : Fin (C.d + 1) → ℕ} (hRb : R ∈ C.radBox) :
    (Params.latDraw prim C.P C.mN C.rN R).outProb (· = none) +
      ∑ c ∈ C.LNBt, (Params.latDraw prim C.P C.mN C.rN R).outProb (· = some c) = 1 := by
  classical
  obtain ⟨κ, hv, hm⟩ := latDraw_mass prim hP hL hH R
  rw [Finset.sum_congr rfl fun c _ => hv c, Finset.sum_ite_mem, Finset.inter_eq_right.2
    (C.LNR_subset_LNBt (C.radBox_le hRb).2), Finset.sum_const, nsmul_eq_mul, add_comm]
  exact hm

include hP hL hH hR in
/-- **The capped sampler gives `c̃` with probability at most `P_alg(c̃)`.** -/
theorem lapSampler_some_le [StatedStepCosts prim.C] (c : C.Vec) :
    (C.lapSampler prim).outProb (· = some c) ≤ ENNReal.ofReal (C.Palg c) := by
  classical
  rw [lapSampler_outProb prim hP hL hH hR, Palg, ENNReal.ofReal_sum_of_nonneg fun R hRb =>
    mul_nonneg (qR_nonneg hR hRb) (by split_ifs <;> positivity)]
  refine Finset.sum_le_sum fun R hRb => ?_
  rw [ENNReal.ofReal_mul (qR_nonneg hR hRb)]
  gcongr
  exact latDraw_some_le prim hP hL hH R c

include hP hL hH hR in
/-- **The capped timeout** (Lemma 4.2(2), PDF p. 29: "fails with probability
`≤ e^{−5(ln N)²}`"). -/
theorem lapSampler_none_le [StatedStepCosts prim.C] :
    (C.lapSampler prim).outProb (· = none) ≤ ENNReal.ofReal (exp (-5 * log C.N ^ 2)) := by
  rw [lapSampler_outProb prim hP hL hH hR]
  calc ∑ R ∈ C.radBox, ENNReal.ofReal (C.qR R) *
        (Params.latDraw prim C.P C.mN C.rN R).outProb (· = none)
      ≤ ∑ R ∈ C.radBox, ENNReal.ofReal (C.qR R) * ENNReal.ofReal (exp (-5 * log C.N ^ 2)) :=
        Finset.sum_le_sum fun R hRb => by
          gcongr
          obtain ⟨h1, h2⟩ := Params.latDraw_none_le prim C hP hL hH.1 R (C.radBox_le hRb).1
          exact h1.trans (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (exp (-5 * log C.N ^ 2)) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun R hRb => qR_nonneg hR hRb,
          sum_qR hR, ENNReal.ofReal_one, one_mul]

include hP hL hH hR in
/-- **The capped sampler's outcomes have probability `1`**: timeout, or some `c̃ ∈ L̃_N ∩ B̃`. -/
theorem lapSampler_mass [StatedStepCosts prim.C] :
    (C.lapSampler prim).outProb (· = none) +
      ∑ c ∈ C.LNBt, (C.lapSampler prim).outProb (· = some c) = 1 := by
  simp only [lapSampler_outProb prim hP hL hH hR]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  calc ∑ R ∈ C.radBox, (ENNReal.ofReal (C.qR R) *
        (Params.latDraw prim C.P C.mN C.rN R).outProb (· = none) + ∑ c ∈ C.LNBt,
          ENNReal.ofReal (C.qR R) * (Params.latDraw prim C.P C.mN C.rN R).outProb (· = some c))
      = ∑ R ∈ C.radBox, ENNReal.ofReal (C.qR R) := Finset.sum_congr rfl fun R hRb => by
        rw [← Finset.mul_sum, ← mul_add, latDraw_mass_LNBt prim hP hL hH hRb, mul_one]
    _ = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun R hRb => qR_nonneg hR hRb, sum_qR hR,
          ENNReal.ofReal_one]

include hP hL hH hR in
/-- **The capped sampler outputs only points of `L̃_N ∩ B̃`.** -/
theorem lapSampler_some_out [StatedStepCosts prim.C] {c : C.Vec} (hc : c ∉ C.LNBt) :
    (C.lapSampler prim).outProb (· = some c) = 0 :=
  le_antisymm ((lapSampler_some_le prim hP hL hH hR c).trans
    (by rw [C.Palg_out hc, ENNReal.ofReal_zero])) zero_le

include hP hL hH hR in
/-- **One radius vector's term** (PDF p. 30): with `q̃ = (1 ± W^{−2}) q̂`,
`q̂(R) = (2R+1) π̂(R)/Ẑ₁` and `|L̃_N ∩ B_R| = (1/N) ∏(2Rᵢ+1)(1 ± L_N(2/3, −3.8))`,
`∏ᵢ q̃(Rᵢ)/|L̃_N ∩ B_R|` is `N Ẑ₁^{−(d+1)} ∏ᵢ π̂(Rᵢ)` up to the factors
`(1 − W^{−2})^{d+1}/(1 + L_N(2/3, −3.8))` and `(1 + W^{−2})^{d+1}/(1 − L_N(2/3, −3.8))`. -/
theorem term_bounds {R : Fin (C.d + 1) → ℕ} (hRb : R ∈ C.radBox) :
    (1 - 1 / (C.P.W : ℝ) ^ 2) ^ (C.d + 1) / (1 + L23 C.N (-3.8)) *
        ((C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * ∏ i, C.P.piHat C.P.zetaNum (R i)) ≤
      C.qR R * ((C.LNR R).card : ℝ)⁻¹ ∧
    C.qR R * ((C.LNR R).card : ℝ)⁻¹ ≤
      (1 + 1 / (C.P.W : ℝ) ^ 2) ^ (C.d + 1) / (1 - L23 C.N (-3.8)) *
        ((C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * ∏ i, C.P.piHat C.P.zetaNum (R i)) := by
  obtain ⟨hRw, hRW⟩ := C.radBox_le hRb
  obtain ⟨hW2, hWc, -⟩ := id hR
  obtain ⟨hz0, hz1, -, -⟩ := hR.zeta_facts
  have hZ0 := (Params.Z1hat_pos_le C.P.zetaNum hz0 hz1 hWc).1
  have hl := Params.latLarge hP hL
  have hL1 := hl.Lc_le
  have hL0 := hl.Lc_pos
  have hc := abs_le.1 (Params.latCount C hP hL hH.1 R hRw)
  set Z := C.P.Z1hat C.P.zetaNum
  set L := L23 (C.N : ℝ) (-3.8)
  set w := 1 / (C.P.W : ℝ) ^ 2
  set Pp := ∏ i, (2 * (R i : ℝ) + 1)
  set Pi' := ∏ i, C.P.piHat C.P.zetaNum (R i)
  set n := ((C.LNR R).card : ℝ)
  have hPp : 0 < Pp := Finset.prod_pos fun i _ => by positivity
  have hn : 0 < n := Nat.cast_pos.2 (LNR_card_pos hP hL hH hRw)
  have hN0 : (0 : ℝ) < C.N := by have := hP.four_le_N; exact_mod_cast (show 0 < C.P.N by omega)
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hqh : ∀ i, 0 ≤ C.P.qHat C.P.zetaNum (R i) := fun i =>
    le_trans (by positivity) (hR.qHat_ge (hRW i))
  have hnear : ∀ i, |C.P.qTil C.P.zetaNum (R i) - C.P.qHat C.P.zetaNum (R i)| ≤
      w * C.P.qHat C.P.zetaNum (R i) := fun i => by
    have := hR.qTil_near (hRw i) (hRW i)
    have e : C.P.qHat C.P.zetaNum (R i) / (C.P.W : ℝ) ^ 2 = w * C.P.qHat C.P.zetaNum (R i) := by
      simp only [w]; ring
    rwa [e] at this
  have hQ : ∏ i, C.P.qHat C.P.zetaNum (R i) = Pp * Pi' / Z ^ (C.d + 1) := by
    simp only [qHat, Pp, Pi', Z]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hlo : (1 - w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i) ≤ C.qR R := by
    calc (1 - w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i)
        = ∏ i, ((1 - w) * C.P.qHat C.P.zetaNum (R i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ C.qR R := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (hqh i))
          fun i _ => by have := abs_le.1 (hnear i); linarith
  have hhi : C.qR R ≤ (1 + w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i) := by
    calc C.qR R ≤ ∏ i, ((1 + w) * C.P.qHat C.P.zetaNum (R i)) :=
          Finset.prod_le_prod₀ (fun i _ => (qTil_pos hR (hRw i) (hRW i)).le)
            fun i _ => by have := abs_le.1 (hnear i); linarith
      _ = (1 + w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ0 : 0 ≤ ∏ i, C.P.qHat C.P.zetaNum (R i) := Finset.prod_nonneg fun i _ => hqh i
  have hqR0 : 0 ≤ C.qR R := qR_nonneg hR hRb
  have hL' : 0 < 1 - L := by linarith
  constructor
  · have hdiv : (C.N : ℝ) / ((1 + L) * Pp) ≤ n⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc (C.N : ℝ) = n⁻¹ * (C.N * n) := by field_simp
        _ ≤ n⁻¹ * ((1 + L) * Pp) :=
            mul_le_mul_of_nonneg_left (by linarith [hc.2]) (inv_nonneg.2 hn.le)
    calc (1 - w) ^ (C.d + 1) / (1 + L) * ((C.N : ℝ) / Z ^ (C.d + 1) * Pi')
        = ((1 - w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i)) *
            ((C.N : ℝ) / ((1 + L) * Pp)) := by
          rw [hQ]; field_simp
      _ ≤ C.qR R * ((C.N : ℝ) / ((1 + L) * Pp)) :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
      _ ≤ C.qR R * n⁻¹ := mul_le_mul_of_nonneg_left hdiv hqR0
  · have hdiv : n⁻¹ ≤ (C.N : ℝ) / ((1 - L) * Pp) := by
      rw [le_div_iff₀ (by positivity)]
      calc n⁻¹ * ((1 - L) * Pp) ≤ n⁻¹ * (C.N * n) :=
            mul_le_mul_of_nonneg_left (by linarith [hc.1]) (inv_nonneg.2 hn.le)
        _ = C.N := by field_simp
    calc C.qR R * n⁻¹ ≤ ((1 + w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i)) * n⁻¹ :=
          mul_le_mul_of_nonneg_right hhi (inv_nonneg.2 hn.le)
      _ ≤ ((1 + w) ^ (C.d + 1) * ∏ i, C.P.qHat C.P.zetaNum (R i)) *
            ((C.N : ℝ) / ((1 - L) * Pp)) :=
          mul_le_mul_of_nonneg_left hdiv (mul_nonneg (by positivity) hQ0)
      _ = (1 + w) ^ (C.d + 1) / (1 - L) * ((C.N : ℝ) / Z ^ (C.d + 1) * Pi') := by
          rw [hQ]; field_simp

include hP hL hH hR in
/-- **`P_alg(c̃) = N Ẑ₁^{−(d+1)} (1 + O(L_N(2/3, −0.98))) G_Lap(c̃)`** for `c̃ ∈ L̃_N ∩ B̃`
(PDF p. 30: "For every `c̃ ∈ L̃_N ∩ B̃`, telescoping `∑_{R=m}^{W} π̂(R) = ζ̂^m` and using
`(d+1) α_Lap W_cut ≤ L_N(2/3, −0.98)` gives `P_alg(c̃) = N Ẑ₁^{−(d+1)}
(1 + O(L_N(2/3, −0.98))) G_Lap(c̃)`"), with the `O`-constant `1`. -/
theorem Palg_near (hN : Params.LawNum C.P) {c : C.Vec} (hc : c ∈ C.LNBt) :
    |C.Palg c - (C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * C.GLap c| ≤
      L23 C.N (-0.98) * ((C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * C.GLap c) := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := hN
  obtain ⟨hW2, hWc, -⟩ := id hR
  obtain ⟨hz0, hz1, -, -⟩ := hR.zeta_facts
  have hZ0 := (Params.Z1hat_pos_le C.P.zetaNum hz0 hz1 hWc).1
  have hl := Params.latLarge hP hL
  have hL1 := hl.Lc_le
  have hL0 := hl.Lc_pos
  obtain ⟨hcB, hcL⟩ := Finset.mem_filter.1 hc
  have hcW : ∀ i, (c i).natAbs ≤ C.P.W := fun i => by
    have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hcB i)
    have : ((c i).natAbs : ℤ) ≤ C.P.W := by rw [← Int.abs_eq_natAbs]; exact abs_le.2 h
    exact_mod_cast this
  have hmem : ∀ R, c ∈ C.LNR R ↔ ∀ i, |c i| ≤ R i := fun R =>
    C.mem_LNR.trans ⟨fun h => h.2, fun h => ⟨hcL, h⟩⟩
  set Z := C.P.Z1hat C.P.zetaNum
  set A := (C.N : ℝ) / Z ^ (C.d + 1)
  set L := L23 (C.N : ℝ) (-3.8)
  set ε := L23 (C.N : ℝ) (-0.98)
  set lo := (1 - 1 / (C.P.W : ℝ) ^ 2) ^ (C.d + 1) / (1 + L)
  set hi := (1 + 1 / (C.P.W : ℝ) ^ 2) ^ (C.d + 1) / (1 - L)
  set B := ∏ i, C.P.zq C.P.zetaNum ^ C.mcut c i
  have hN0 : (0 : ℝ) < C.N := by have := hP.four_le_N; exact_mod_cast (show 0 < C.P.N by omega)
  have hA : 0 ≤ A := by positivity
  have hsum : _ = B := C.sum_box_piHat hWc c hcW
  have hPalg : C.Palg c = ∑ R ∈ C.radBox,
      if ∀ i, |c i| ≤ R i then C.qR R * ((C.LNR R).card : ℝ)⁻¹ else 0 := by
    unfold Palg
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases h : ∀ i, |c i| ≤ R i
    · rw [ite_eq_left ((hmem R).2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((hmem R).1 h'), ite_eq_right h, mul_zero]
  have hlow : lo * A * B ≤ C.Palg c := by
    rw [hPalg, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun R hRb => ?_
    by_cases h : ∀ i, |c i| ≤ R i
    · rw [ite_eq_left h, ite_eq_left h, mul_assoc]
      exact (term_bounds hP hL hH hR hRb).1
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hupp : C.Palg c ≤ hi * A * B := by
    rw [hPalg, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun R hRb => ?_
    by_cases h : ∀ i, |c i| ≤ R i
    · rw [ite_eq_left h, ite_eq_left h, mul_assoc]
      exact (term_bounds hP hL hH hR hRb).2
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hG : C.GLap c = exp (-(C.P.αL * C.l1 c)) := by
    rw [GLap, ite_eq_left hcB, neg_mul]; rfl
  obtain ⟨hB1, hB2⟩ := C.prod_zpow_bounds hR c hcW
  rw [← hG] at hB1 hB2
  have hG0 := C.GLap_nonneg c
  obtain ⟨hα0, -, -⟩ := hR.αL_facts
  obtain ⟨hn1, hn2⟩ := num_bounds (k := C.d + 1) (w := 1 / (C.P.W : ℝ) ^ 2)
    (b := 2 / (C.P.W : ℝ) ^ 4) (L := L) (x := C.P.αL * C.P.Wcut) (ε := ε) (by omega)
    (by positivity) (by positivity) hL0.le (by positivity) (by push_cast; exact n1)
    (by push_cast; exact n2) n3 (by push_cast; exact n4) n5
  have hlo0 : 0 ≤ lo := by
    have : (0 : ℝ) ≤ 1 - 1 / (C.P.W : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    positivity
  have hhi0 : 0 ≤ hi := by
    have : 0 < 1 - L := by linarith
    positivity
  rw [abs_le]
  constructor
  · -- `(1 − ε) A G ≤ lo · lo' · A G ≤ lo · A · B ≤ P_alg`
    have : (1 - ε) * (A * C.GLap c) ≤ lo * A * B := by
      calc (1 - ε) * (A * C.GLap c)
          ≤ (lo * ((1 - 2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * C.P.Wcut))) ^ (C.d + 1)) *
              (A * C.GLap c) := mul_le_mul_of_nonneg_right hn1 (mul_nonneg hA hG0)
        _ = lo * A * (((1 - 2 / (C.P.W : ℝ) ^ 4) * exp (-(C.P.αL * C.P.Wcut))) ^ (C.d + 1) *
              C.GLap c) := by ring
        _ ≤ lo * A * B := mul_le_mul_of_nonneg_left hB1 (mul_nonneg hlo0 hA)
    linarith
  · -- `P_alg ≤ hi · A · B ≤ hi · hi' · A G ≤ (1 + ε) A G`
    have : hi * A * B ≤ (1 + ε) * (A * C.GLap c) := by
      calc hi * A * B ≤ hi * A * (exp (2 / (C.P.W : ℝ) ^ 4) ^ (C.d + 1) * C.GLap c) :=
            mul_le_mul_of_nonneg_left hB2 (mul_nonneg hhi0 hA)
        _ = (hi * exp (2 / (C.P.W : ℝ) ^ 4) ^ (C.d + 1)) * (A * C.GLap c) := by ring
        _ ≤ (1 + ε) * (A * C.GLap c) := mul_le_mul_of_nonneg_right hn2 (mul_nonneg hA hG0)
    linarith

include hP hL hH hR in
/-- **`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`** (Lemma 4.2(2), PDF p. 29; PDF p. 30: "whence
`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`"): both laws live on `L̃_N ∩ B̃` (`Palg_out`), and for
every event `S ⊆ L̃_N ∩ B̃`, `|P_alg(S) − P_Lap(S)| ≤ L_N(2/3, −1/2)`, where
`P_Lap(S) = P₀(S | L̃_N ∩ B̃)` (Definition 4.1(3)). -/
theorem Palg_tv (hN : Params.LawNum C.P) (S : Finset C.Vec) (hS : S ⊆ C.LNBt) :
    |∑ c ∈ S, C.Palg c - C.P0 C.LNBt S| ≤ L23 C.N (-1 / 2) := by
  obtain ⟨-, -, -, -, n5, n6⟩ := id hN
  set Z := C.P.Z1hat C.P.zetaNum
  set A := (C.N : ℝ) / Z ^ (C.d + 1)
  set ε := L23 (C.N : ℝ) (-0.98)
  have hε0 : 0 ≤ ε := (exp_pos _).le
  obtain ⟨hW2, hWc, -⟩ := id hR
  obtain ⟨hz0, hz1, -, -⟩ := hR.zeta_facts
  have hZ0 := (Params.Z1hat_pos_le C.P.zetaNum hz0 hz1 hWc).1
  have hN0 : (0 : ℝ) < C.N := by have := hP.four_le_N; exact_mod_cast (show 0 < C.P.N by omega)
  have hA : 0 ≤ A := by positivity
  have hsum : ∀ T ⊆ C.LNBt, |∑ c ∈ T, C.Palg c - A * ∑ c ∈ T, C.GLap c| ≤
      ε * (A * ∑ c ∈ T, C.GLap c) := fun T hT => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun c hc => Palg_near hP hL hH hR hN (hT hc)
  have hT := hsum C.LNBt subset_rfl
  rw [sum_Palg hP hL hH hR] at hT
  have hZdef : C.Z0 C.LNBt = ∑ c ∈ C.LNBt, C.GLap c := rfl
  rw [← hZdef] at hT
  set Zl := C.Z0 C.LNBt
  have hAZ := abs_le.1 hT
  have hAZ0 : 0 < A * Zl := by nlinarith
  have hZl : 0 < Zl := by
    by_contra h
    have h0 : Zl = 0 := le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun c _ => C.GLap_nonneg c)
    rw [h0, mul_zero] at hAZ0
    exact lt_irrefl 0 hAZ0
  have hAZ1 : A * Zl ≤ 10 / 9 := by nlinarith
  have hS' := hsum S hS
  set GS := ∑ c ∈ S, C.GLap c
  have hGS0 : 0 ≤ GS := Finset.sum_nonneg fun c _ => C.GLap_nonneg c
  have hGS : GS ≤ Zl := Finset.sum_le_sum_of_subset_of_nonneg hS fun c _ _ => C.GLap_nonneg c
  have hP0 : C.P0 C.LNBt S = GS / Zl := by
    unfold P0; rw [Finset.inter_eq_right.2 hS]; rfl
  rw [hP0]
  have h2 : |A * GS - GS / Zl| ≤ ε * (A * GS) := by
    have e : A * GS - GS / Zl = GS / Zl * (A * Zl - 1) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (div_nonneg hGS0 hZl.le)]
    calc GS / Zl * |A * Zl - 1| ≤ GS / Zl * (ε * (A * Zl)) :=
          mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hT) (div_nonneg hGS0 hZl.le)
      _ = ε * (A * GS) := by field_simp
  have h3 : A * GS ≤ A * Zl := mul_le_mul_of_nonneg_left hGS hA
  calc |∑ c ∈ S, C.Palg c - GS / Zl|
      ≤ |∑ c ∈ S, C.Palg c - A * GS| + |A * GS - GS / Zl| := abs_sub_le _ _ _
    _ ≤ ε * (A * GS) + ε * (A * GS) := add_le_add hS' h2
    _ ≤ 3 * ε := by nlinarith
    _ ≤ L23 C.N (-1 / 2) := n6

end Capped

end PolyCtx

namespace Params

/-- `K m³ e^{−a m} ≤ e^{−b m}` when `K ≤ 1000`, `b + 0.02 ≤ a` and `1000 m³ ≤ e^{0.02 m}`. -/
theorem small_of_cube {m a b K x : ℝ} (hm : 1 ≤ m) (h1000 : 1000 * m ^ 3 ≤ exp (0.02 * m))
    (hab : b + 0.02 ≤ a) (hK : K ≤ 1000) (hx : x ≤ K * m ^ 3 * exp (-a * m)) :
    x ≤ exp (-b * m) := by
  have hm3 : 0 ≤ m ^ 3 := by positivity
  calc x ≤ K * m ^ 3 * exp (-a * m) := hx
    _ ≤ 1000 * m ^ 3 * exp (-a * m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hm3) (exp_pos _).le
    _ ≤ exp (0.02 * m) * exp (-a * m) := mul_le_mul_of_nonneg_right h1000 (exp_pos _).le
    _ = exp ((0.02 - a) * m) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-b * m) := exp_le_exp.2 (by nlinarith)

/-- **`LawNum` holds for every sufficiently large `N`** (Lemma 2.8(2), Definition 4.1:
`W ≥ e^{7.995 Λ_{2/3}}`, `W_cut ≈ W e^{−Λ̂_{2/3}}`, `Λ₀ ≤ Λ_{2/3}`, `d + 1 ≤ ln N`). -/
theorem lawNum : EvParams LawNum := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  obtain ⟨hm, -, hlogN, hmU⟩ := Params.m_facts hP hL
  have hW := Params.W_ge hP hL
  have hl := latLarge hP hL
  have hd := hl.dlog
  have hΛ0 := Lam0_le hP hL
  have hΛ := abs_le.1 hP.Λ23h_near
  obtain ⟨-, hWc2⟩ := Params.expWin_bounds hP.Wcut_win
  have hU := hL.U
  set m := Lambda23 (P.N : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hd2 : (P.d : ℝ) + 1 ≤ m ^ 3 := by
    have : log (P.N : ℝ) ≤ m ^ 2 := by rw [hlogN]; nlinarith
    nlinarith
  -- `1000 m³ ≤ e^{0.02 m}`
  have h1000 : 1000 * m ^ 3 ≤ exp (0.02 * m) := by
    set t := m / 300
    have ht0 : 0 ≤ t := by positivity
    have ht : t ≤ exp t := by linarith [add_one_le_exp t]
    have h6 : t ^ 6 ≤ exp (0.02 * m) := by
      calc t ^ 6 ≤ exp t ^ 6 := pow_le_pow_left₀ ht0 ht 6
        _ = exp (0.02 * m) := by rw [← Real.exp_nat_mul]; congr 1; simp only [t]; ring
    have hm3 : (10 : ℝ) ^ 24 ≤ m ^ 3 := by
      calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 8) ^ 3 := by norm_num
        _ ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm 3
    have : 1000 * m ^ 3 ≤ t ^ 6 := by
      have e : t ^ 6 = m ^ 3 * (m ^ 3 / 300 ^ 6) := by simp only [t]; ring
      rw [e]
      have : (1000 : ℝ) ≤ m ^ 3 / 300 ^ 6 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      nlinarith
    linarith
  have hW0 : (0 : ℝ) < P.W := lt_of_lt_of_le (exp_pos _) hW
  -- `1/W ≤ e^{−7.995 m}`
  have hWinv : 1 / (P.W : ℝ) ≤ exp (-7.995 * m) := by
    rw [div_le_iff₀ hW0]
    calc (1 : ℝ) = exp (-7.995 * m) * exp (7.995 * m) := by rw [← exp_add]; ring_nf; simp
      _ ≤ exp (-7.995 * m) * P.W := mul_le_mul_of_nonneg_left hW (exp_pos _).le
  have hWinv0 : 0 ≤ 1 / (P.W : ℝ) := by positivity
  have hd0 : (0 : ℝ) ≤ (P.d : ℝ) + 1 := by positivity
  have hL23 : ∀ c : ℝ, L23 (P.N : ℝ) c = exp (c * m) := fun c => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(d+1) W^{−2} ≤ ε/10`
    rw [hL23, le_div_iff₀ (by norm_num)]
    refine small_of_cube (a := 15.99) (K := 10) hm1 h1000 (by norm_num) (by norm_num) ?_
    have h2 : 1 / (P.W : ℝ) ^ 2 ≤ exp (-15.99 * m) := by
      rw [show 1 / (P.W : ℝ) ^ 2 = (1 / (P.W : ℝ)) ^ 2 by ring]
      calc (1 / (P.W : ℝ)) ^ 2 ≤ exp (-7.995 * m) ^ 2 := pow_le_pow_left₀ hWinv0 hWinv 2
        _ = exp (-15.99 * m) := by rw [← Real.exp_nat_mul]; ring_nf
    have := mul_le_mul hd2 h2 (by positivity) (by positivity)
    nlinarith
  · -- `2(d+1) W^{−4} ≤ ε/10`
    rw [hL23, le_div_iff₀ (by norm_num)]
    refine small_of_cube (a := 31.98) (K := 20) hm1 h1000 (by norm_num) (by norm_num) ?_
    have h4 : 1 / (P.W : ℝ) ^ 4 ≤ exp (-31.98 * m) := by
      rw [show 1 / (P.W : ℝ) ^ 4 = (1 / (P.W : ℝ)) ^ 4 by ring]
      calc (1 / (P.W : ℝ)) ^ 4 ≤ exp (-7.995 * m) ^ 4 := pow_le_pow_left₀ hWinv0 hWinv 4
        _ = exp (-31.98 * m) := by rw [← Real.exp_nat_mul]; ring_nf
    have := mul_le_mul hd2 h4 (by positivity) (by positivity)
    have e : ((P.d : ℝ) + 1) * (2 / (P.W : ℝ) ^ 4) =
        2 * (((P.d : ℝ) + 1) * (1 / (P.W : ℝ) ^ 4)) := by ring
    rw [e]; nlinarith
  · -- `L_N(2/3, −3.8) ≤ ε/10`
    rw [hL23, hL23, le_div_iff₀ (by norm_num)]
    refine small_of_cube (a := 3.8) (K := 10) hm1 h1000 (by norm_num) (by norm_num) ?_
    have : (1 : ℝ) ≤ m ^ 3 := one_le_pow₀ hm1
    nlinarith [exp_pos (-3.8 * m)]
  · -- `(d+1) α_Lap W_cut ≤ ε/2` (PDF p. 30)
    rw [hL23, le_div_iff₀ (by norm_num)]
    refine small_of_cube (a := 1) (K := 14) hm1 h1000 (by norm_num) (by norm_num) ?_
    have hΛ0' : (0 : ℝ) ≤ P.Λ0 := by positivity
    have hexp : exp (log (P.W : ℝ) - P.Λ23h) = P.W / exp (P.Λ23h : ℝ) := by
      rw [exp_sub, exp_log hW0]
    rw [hexp] at hWc2
    have he3 : exp (m - 1) ≤ exp (P.Λ23h : ℝ) := exp_le_exp.2 (by linarith)
    have he1 : exp (m - 1) = exp m * exp (-1) := by rw [← exp_add]; ring_nf
    have hem1 : (1 : ℝ) / 3 ≤ exp (-1) := by
      have h := Real.exp_one_lt_d9
      have h2 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-1 : ℝ)]
    have hE : 2 / exp (P.Λ23h : ℝ) ≤ 6 * exp (-1 * m) := by
      rw [div_le_iff₀ (exp_pos _)]
      have : exp (-1 * m) * exp m = 1 := by rw [← exp_add]; ring_nf; simp
      nlinarith [exp_pos m, exp_pos (-1 * m)]
    have hWm : 1 / (P.W : ℝ) ≤ exp (-1 * m) :=
      hWinv.trans (exp_le_exp.2 (by nlinarith))
    have hratio : (P.Wcut : ℝ) / P.W ≤ 7 * exp (-1 * m) := by
      calc (P.Wcut : ℝ) / P.W ≤ (2 * (P.W / exp (P.Λ23h : ℝ)) + 1) / P.W :=
            div_le_div_of_nonneg_right hWc2 hW0.le
        _ = 2 / exp (P.Λ23h : ℝ) + 1 / P.W := by field_simp
        _ ≤ 7 * exp (-1 * m) := by linarith
    have hαW : P.αL * P.Wcut = P.Λ0 * ((P.Wcut : ℝ) / P.W) := by unfold αL; ring
    rw [hαW]
    have h1 : (P.Λ0 : ℝ) * ((P.Wcut : ℝ) / P.W) ≤ m * (7 * exp (-1 * m)) :=
      mul_le_mul hΛ0 hratio (by positivity) (by linarith)
    have h2 : ((P.d : ℝ) + 1) * (P.Λ0 * ((P.Wcut : ℝ) / P.W)) ≤ m ^ 2 * (m * (7 * exp (-1 * m))) :=
      mul_le_mul (by nlinarith) h1 (by positivity) (by positivity)
    nlinarith [exp_pos (-1 * m)]
  · -- `ε ≤ 1/10`
    rw [hL23]
    have : exp (0.98 * m) * exp (-0.98 * m) = 1 := by rw [← exp_add]; ring_nf; simp
    have h10 : (10 : ℝ) ≤ exp (0.98 * m) := by linarith [add_one_le_exp (0.98 * m)]
    nlinarith [exp_pos (-0.98 * m)]
  · -- `3ε ≤ L_N(2/3, −1/2)`
    rw [hL23, hL23, show (-1 / 2 : ℝ) * m = -(1 / 2) * m by ring]
    refine small_of_cube (a := 0.98) (b := 1 / 2) (K := 3) hm1 h1000 (by norm_num) (by norm_num)
      ?_
    have : (1 : ℝ) ≤ m ^ 3 := one_le_pow₀ hm1
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

end Params

/-- **Lemma 4.2(2), the sampler and its law** (PDF pp. 29–30), for every sufficiently large `N`
and every `(g₀, g₁, h₀)` satisfying Definition 4.1:
* the capped sampler is measurable and returns a value on every coin sequence;
* it outputs `c̃` with probability at most `P_alg(c̃)`, times out with probability
  `≤ e^{−5(ln N)²}` ("Capping … fails with probability `≤ e^{−5(ln N)²}`"), and timeout plus the
  outputs in `L̃_N ∩ B̃` have probability `1`;
* `P_alg` is a probability law on `L̃_N ∩ B̃`;
* `P_alg(c̃) = N Ẑ₁^{−(d+1)} (1 + O(L_N(2/3, −0.98))) G_Lap(c̃)` (with `O`-constant `1`);
* `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`. -/
theorem lemma_4_2_2 : EvParams fun P => ∀ (prim : Primitives) [StatedStepCosts prim.C]
  (C : PolyCtx), C.P = P → C.Hyp →
    (C.lapSampler prim).Meas ∧ (C.lapSampler prim).Returns ∧
    (∀ c, (C.lapSampler prim).outProb (· = some c) ≤ ENNReal.ofReal (C.Palg c)) ∧
    (C.lapSampler prim).outProb (· = none) ≤ ENNReal.ofReal (Real.exp (-5 * Real.log C.N ^ 2)) ∧
    (C.lapSampler prim).outProb (· = none) +
      ∑ c ∈ C.LNBt, (C.lapSampler prim).outProb (· = some c) = 1 ∧
    (∀ c, 0 ≤ C.Palg c) ∧ (∀ c, c ∉ C.LNBt → C.Palg c = 0) ∧ ∑ c ∈ C.LNBt, C.Palg c = 1 ∧
    (∀ c ∈ C.LNBt, |C.Palg c - (C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * C.GLap c| ≤
      L23 C.N (-0.98) * ((C.N : ℝ) / C.P.Z1hat C.P.zetaNum ^ (C.d + 1) * C.GLap c)) ∧
    ∀ S ⊆ C.LNBt, |∑ c ∈ S, C.Palg c - C.P0 C.LNBt S| ≤ L23 C.N (-1 / 2) :=
  ((Params.radius_params.and Params.evLargeN).and Params.lawNum).mono
    fun P hP ⟨⟨hR, hL⟩, hN⟩ prim _ C hCP hH => by
      subst hCP
      exact ⟨C.meas_lapSampler prim, C.returns_lapSampler prim,
        PolyCtx.lapSampler_some_le prim hP hL hH hR, PolyCtx.lapSampler_none_le prim hP hL hH hR,
        PolyCtx.lapSampler_mass prim hP hL hH hR, C.Palg_nonneg hR, fun _ hc => C.Palg_out hc,
        PolyCtx.sum_Palg hP hL hH hR, fun _ hc => PolyCtx.Palg_near hP hL hH hR hN hc,
        fun S hS => PolyCtx.Palg_tv hP hL hH hR hN S hS⟩

end IntegerFactorization

