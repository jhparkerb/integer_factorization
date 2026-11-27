import Mathlib

/-!
# Proposition 2.4 — equidistribution of discrete homogeneous linear forms
(`paper.txt:525–565`, proof `4228–4324`, PDF pp. 51–52) — item P2.4

Proof plan (paper's proof, mirrored): we peel off the coordinate `i = 0`, so
`S_{k+1}(t, v) = t·(−b)^{k+1} + a·S_k(v)`, and we assume `|b| ≤ |a| = C` (the paper assumes
`|b| = C` and peels the last coordinate; reversing `i ↔ n − i` swaps the two, `body_symm`).
* `dens k` is the density `q̃_k` (recursive convolution formula), `pmf k` the point masses `q_k`.
* "First": `dens_nonneg`, `dens_even`, `dens_antitoneOn`, `dens_eq_zero`, `dens_zero_le`,
  `dens_continuous`; density property `density_set` (from `lintegral_S`).
* "Second": `pmf_dens_err` (`|q_k(z) − q̃_k(z)| ≤ ε_k/(W C^k)`), from `pmf_succ`, `dens_tform`,
  `ap_sum` (the AP of solutions), `riemann_unimodal`; numerics `eps_le`.
* "Third": `Ef_eq`, `abel_even`, `final_numeric`, `sum_parts_le`.
-/

namespace IntegerFactorization

open Finset MeasureTheory Set

/-- The conclusion of P2.4 (verbatim the body of `prop_2_4`). -/
def P24Body (n : ℕ) (a b : ℤ) (W₀ : ℕ) : Prop :=
    let C : ℤ := max |a| |b|
    let coef : Fin (n + 1) → ℤ := fun i => a ^ (i : ℕ) * (-b) ^ (n - i)
    let Rn : ℕ := W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat
    let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Icc (-(W₀ : ℤ)) W₀
    let Ef : (ℤ → ℝ) → ℝ := fun f =>
      (∑ w ∈ box, f (∑ i, w i * coef i)) / ((2 * W₀ + 1 : ℝ) ^ (n + 1))
    ∃ q : ℝ → ℝ,
      (∀ s : Set ℝ, MeasurableSet s →
        (volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
          ∑ i, u i * coef i ∈ s}).toReal / (2 * W₀ : ℝ) ^ (n + 1) = ∫ x in s, q x) ∧
      Continuous q ∧ (∀ x : ℝ, q (-x) = q x) ∧ AntitoneOn q (Set.Ici 0) ∧
      (∀ x : ℝ, Rn < |x| → q x = 0) ∧ (∀ x : ℝ, q x ≤ q 0) ∧ q 0 ≤ 1 / (2 * W₀ * (C : ℝ) ^ n) ∧
      (∀ f : ℤ → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
        |Ef f - ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, f z| ≤
          9 * n * (n + 1) * C / W₀) ∧
      |∑ R ∈ range (Rn + 1), (2 * R + 1) * (q R - q (R + 1)) - 1| ≤ 9 * n * (n + 1) * C / W₀ ∧
      ∀ R₀ : ℕ, 1 ≤ R₀ →
        ∑ R ∈ range R₀, (2 * R + 1) * (q R - q (R + 1)) ≤ R₀ / (W₀ * (C : ℝ) ^ n)

namespace P24

/-- `coef a b k i = aⁱ(−b)^{k−i}` (`paper.txt:529`). -/
def coef (a b : ℤ) (k : ℕ) (i : Fin (k + 1)) : ℤ := a ^ (i : ℕ) * (-b) ^ (k - i)

/-- `S_k(w) = ∑ wᵢ aⁱ(−b)^{k−i}`. -/
def S (a b : ℤ) (k : ℕ) (w : Fin (k + 1) → ℤ) : ℤ := ∑ i, w i * coef a b k i

/-- The box `([−W, W] ∩ ℤ)^{k+1}`. -/
def box (W k : ℕ) : Finset (Fin (k + 1) → ℤ) := Fintype.piFinset fun _ => Icc (-(W : ℤ)) W

/-- `q_k(z) = Pr_w[S_k(w) = z]`. -/
noncomputable def pmf (a b : ℤ) (W k : ℕ) (z : ℤ) : ℝ :=
  (((box W k).filter (fun w => S a b k w = z)).card : ℝ) / ((2 * W + 1 : ℝ) ^ (k + 1))

/-- The density `q̃_k` of `∑ Uᵢ aⁱ(−b)^{k−i}`: `q̃_0 = (2W)⁻¹ 1_{[−W,W]}`, and `q̃_{k+1}` is the
convolution of the density `u ↦ q̃_k(u/a)/|a|` of `a·S_k` with the uniform density on
`[−|b|^{k+1}W, |b|^{k+1}W]` of `(−b)^{k+1} U` (`paper.txt:4232–4240`). -/
noncomputable def dens (a b : ℤ) (W : ℕ) : ℕ → ℝ → ℝ
  | 0, x => if |x| ≤ W then 1 / (2 * W) else 0
  | k + 1, x => 1 / (2 * W * |(b : ℝ)| ^ (k + 1) * |(a : ℝ)|) *
      ∫ u in (x - |(b : ℝ)| ^ (k + 1) * W)..(x + |(b : ℝ)| ^ (k + 1) * W), dens a b W k (u / a)

/-- `R_k = W ∑ |a|ⁱ|b|^{k−i}`. -/
def Rk (a b : ℤ) (W k : ℕ) : ℕ := W * ∑ i ∈ range (k + 1), (|a| ^ i * |b| ^ (k - i)).toNat

/-- `ε_0 = 1/(4W)`, `ε_{k+1} = (1 + C/(2W)) ε_k + 2C/W` (`paper.txt:4244–4262`). -/
noncomputable def eps (C W : ℝ) : ℕ → ℝ
  | 0 => 1 / (4 * W)
  | k + 1 => (1 + C / (2 * W)) * eps C W k + 2 * C / W

/-- The uniform (unnormalized) measure on the box `[−W, W]^{k+1}`. -/
noncomputable def boxMeasure (W k : ℕ) : Measure (Fin (k + 1) → ℝ) :=
  Measure.pi fun _ => volume.restrict (Icc (-(W : ℝ)) W)

/-! ### First part: shape of `q̃_k` -/

lemma dens_nonneg (a b : ℤ) (W k : ℕ) (x : ℝ) : 0 ≤ dens a b W k x := by
  induction k generalizing x with
  | zero => simp only [dens]; split_ifs <;> positivity
  | succ k ih =>
    simp only [dens]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ?_ fun u _ => ih _)
    have : 0 ≤ |(b : ℝ)| ^ (k + 1) * W := by positivity
    linarith

lemma dens_even (a b : ℤ) (W k : ℕ) (x : ℝ) : dens a b W k (-x) = dens a b W k x := by
  induction k generalizing x with
  | zero => simp only [dens, abs_neg]
  | succ k ih =>
    simp only [dens]
    congr 1
    have h : ∀ u : ℝ, dens a b W k (-u / a) = dens a b W k (u / a) := fun u => by
      rw [neg_div, ih]
    have e := intervalIntegral.integral_comp_neg (a := x - |(b : ℝ)| ^ (k + 1) * W)
      (b := x + |(b : ℝ)| ^ (k + 1) * W) (fun u => dens a b W k (u / a))
    simp only [h] at e
    rw [e]; congr 1 <;> ring

/-- `‖q̃_k‖_∞ ≤ (2W|a|^k)⁻¹` (`paper.txt:4238`). -/
lemma dens_le_bound (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (x : ℝ) :
    dens a b W k x ≤ 1 / (2 * W * |(a : ℝ)| ^ k) := by
  induction k generalizing x with
  | zero =>
    simp only [dens, pow_zero, mul_one]
    split_ifs
    · exact le_rfl
    · positivity
  | succ k ih =>
    simp only [dens]
    set L := |(b : ℝ)| ^ (k + 1) * W with hL
    have hL0 : 0 ≤ L := by positivity
    have hI : ∫ u in (x - L)..(x + L), dens a b W k (u / a) ≤
        1 / (2 * W * |(a : ℝ)| ^ k) * (2 * L) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - L) (b := x + L)
        (f := fun u => dens a b W k (u / a)) (C := 1 / (2 * W * |(a : ℝ)| ^ k))
        (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg _ _ _ _ _)]; exact ih _)
      rw [Real.norm_eq_abs, show x + L - (x - L) = 2 * L by ring,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * L by linarith)] at this
      exact (le_abs_self _).trans this
    have hpre : 0 ≤ 1 / (2 * W * |(b : ℝ)| ^ (k + 1) * |(a : ℝ)|) := by positivity
    calc _ ≤ 1 / (2 * W * |(b : ℝ)| ^ (k + 1) * |(a : ℝ)|) *
          (1 / (2 * W * |(a : ℝ)| ^ k) * (2 * L)) := mul_le_mul_of_nonneg_left hI hpre
      _ ≤ 1 / (2 * W * |(a : ℝ)| ^ (k + 1)) := by
          rcases eq_or_lt_of_le hL0 with h0 | h0
          · rw [← h0, mul_zero, mul_zero, mul_zero]; positivity
          · have hW : (0 : ℝ) < W := by
              rcases eq_or_lt_of_le (Nat.cast_nonneg W : (0 : ℝ) ≤ W) with h | h
              · rw [hL, ← h, mul_zero] at h0; exact absurd h0 (lt_irrefl _)
              · exact h
            have hB : (0 : ℝ) < |(b : ℝ)| ^ (k + 1) := by
              rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ |(b : ℝ)| ^ (k + 1)) with h | h
              · rw [hL, ← h, zero_mul] at h0; exact absurd h0 (lt_irrefl _)
              · exact h
            have hA : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 ha)
            apply le_of_eq
            rw [hL]; field_simp; ring

lemma dens_zero_le (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) :
    dens a b W k 0 ≤ 1 / (2 * W * |(a : ℝ)| ^ k) := dens_le_bound a b W k ha 0

lemma dens_intervalIntegrable (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hm : Measurable (dens a b W k))
    (α β : ℝ) : IntervalIntegrable (fun u => dens a b W k (u / a)) volume α β := by
  refine (intervalIntegrable_const (c := 1 / (2 * W * |(a : ℝ)| ^ k))).mono_fun' ?_
    (ae_of_all _ fun u => ?_)
  · exact (hm.comp (measurable_id.div_const _)).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg _ _ _ _ _)]
    exact dens_le_bound a b W k ha _

lemma dens_succ_continuous (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hm : Measurable (dens a b W k)) :
    Continuous (dens a b W (k + 1)) := by
  have hint := dens_intervalIntegrable a b W k ha hm
  have e : (dens a b W (k + 1)) = fun x => 1 / (2 * W * |(b : ℝ)| ^ (k + 1) * |(a : ℝ)|) *
      ((∫ u in (0 : ℝ)..(x + |(b : ℝ)| ^ (k + 1) * W), dens a b W k (u / a)) -
        ∫ u in (0 : ℝ)..(x - |(b : ℝ)| ^ (k + 1) * W), dens a b W k (u / a)) := by
    funext x; simp only [dens]
    rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  rw [e]
  have hp := intervalIntegral.continuous_primitive (μ := volume) hint 0
  exact continuous_const.mul ((hp.comp (continuous_id.add continuous_const)).sub
    (hp.comp (continuous_id.sub continuous_const)))

lemma dens_measurable (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) : Measurable (dens a b W k) := by
  induction k with
  | zero =>
    have e : dens a b W 0 = fun x : ℝ => if |x| ≤ W then 1 / (2 * (W : ℝ)) else 0 := by
      funext x; rfl
    rw [e]
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  | succ k ih => exact (dens_succ_continuous a b W k ha ih).measurable

lemma dens_continuous (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hk : 1 ≤ k) :
    Continuous (dens a b W k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact dens_succ_continuous a b W j ha (dens_measurable a b W j ha)

/-- Even unimodal densities are closed under convolution with a centred uniform density
(`paper.txt:4236–4238`, direct version). -/
lemma dens_antitoneOn (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) : AntitoneOn (dens a b W k) (Ici 0) := by
  induction k with
  | zero =>
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    simp only [dens]
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans' hxy) h2
    · positivity
    · exact le_rfl
  | succ k ih =>
    have e : ∀ s t : ℝ, |s| ≤ |t| → dens a b W k t ≤ dens a b W k s := by
      have e0 : ∀ x, dens a b W k x = dens a b W k |x| := fun x => by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx, dens_even]
      intro s t h; rw [e0 s, e0 t]; exact ih (abs_nonneg s) (abs_nonneg t) h
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have hint := dens_intervalIntegrable a b W k ha (dens_measurable a b W k ha)
    simp only [dens]
    set L := |(b : ℝ)| ^ (k + 1) * W with hL
    have hL0 : 0 ≤ L := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (x - L) (y - L))
      (hint (y - L) (x + L))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (y - L) (x + L))
      (hint (x + L) (y + L))
    have h3 : ∫ u in (x + L)..(y + L), dens a b W k (u / a) =
        ∫ u in (x - L)..(y - L), dens a b W k ((u + 2 * L) / a) := by
      have := intervalIntegral.integral_comp_add_right (fun u => dens a b W k (u / a)) (2 * L)
        (a := x - L) (b := y - L)
      rw [this]; congr 1 <;> ring
    have h4 : ∫ u in (x - L)..(y - L), dens a b W k ((u + 2 * L) / a) ≤
        ∫ u in (x - L)..(y - L), dens a b W k (u / a) := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · have := (hint (x + L) (y + L)).comp_add_right (2 * L)
        rwa [show x + L - 2 * L = x - L by ring, show y + L - 2 * L = y - L by ring] at this
      · exact hint _ _
      · intro u hu
        apply e
        rw [abs_div, abs_div]
        apply div_le_div_of_nonneg_right _ (abs_nonneg _)
        rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ u + 2 * L)]
        exact abs_le.2 ⟨by linarith [hu.1], by linarith⟩
    linarith

lemma dens_le_zero (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (x : ℝ) :
    dens a b W k x ≤ dens a b W k 0 := by
  rcases le_total 0 x with hx | hx
  · exact dens_antitoneOn a b W k ha (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  · rw [← dens_even]
    exact dens_antitoneOn a b W k ha (mem_Ici.2 le_rfl) (mem_Ici.2 (neg_nonneg.2 hx))
      (neg_nonneg.2 hx)

lemma Rk_cast (a b : ℤ) (W k : ℕ) :
    (Rk a b W k : ℝ) = W * ∑ i ∈ range (k + 1), |(a : ℝ)| ^ i * |(b : ℝ)| ^ (k - i) := by
  unfold Rk; rw [Nat.cast_mul, Nat.cast_sum]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]; push_cast; ring

lemma Rk_succ (a b : ℤ) (W k : ℕ) :
    (Rk a b W (k + 1) : ℝ) = |(a : ℝ)| * Rk a b W k + |(b : ℝ)| ^ (k + 1) * W := by
  rw [Rk_cast, Rk_cast, sum_range_succ']
  have : ∑ i ∈ range (k + 1), |(a : ℝ)| ^ (i + 1) * |(b : ℝ)| ^ (k + 1 - (i + 1)) =
      |(a : ℝ)| * ∑ i ∈ range (k + 1), |(a : ℝ)| ^ i * |(b : ℝ)| ^ (k - i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Nat.succ_sub_succ, pow_succ]; ring
  rw [this]; simp only [pow_zero, one_mul, Nat.sub_zero]; ring

/-- Support in `[−R_k, R_k]`. -/
lemma dens_eq_zero (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (x : ℝ) (hx : (Rk a b W k : ℝ) < |x|) :
    dens a b W k x = 0 := by
  induction k generalizing x with
  | zero =>
    have : (Rk a b W 0 : ℝ) = W := by rw [Rk_cast]; simp
    rw [this] at hx; simp only [dens]; split_ifs with h
    · exact absurd h (not_le.2 hx)
    · rfl
  | succ k ih =>
    simp only [dens]
    have hL : 0 ≤ |(b : ℝ)| ^ (k + 1) * W := by positivity
    have hI : ∫ u in (x - |(b : ℝ)| ^ (k + 1) * W)..(x + |(b : ℝ)| ^ (k + 1) * W),
        dens a b W k (u / a) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      intro u hu
      apply ih
      rw [Rk_succ] at hx
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hxu : |x - u| ≤ |(b : ℝ)| ^ (k + 1) * W :=
        abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have := abs_sub_abs_le_abs_sub x u
      have hu' : (Rk a b W k : ℝ) * |(a : ℝ)| < |u| := by linarith
      rw [abs_div, lt_div_iff₀ (abs_pos.2 (Int.cast_ne_zero.2 ha))]; exact hu'
    rw [hI, mul_zero]

/-- The convolution formula in the paper's variable `t`:
`q̃_{k+1}(x) = (2W|a|)⁻¹ ∫_{−W}^{W} q̃_k((x − (−b)^{k+1} t)/a) dt`. -/
lemma dens_tform (a b : ℤ) (W k : ℕ) (hb : b ≠ 0) (x : ℝ) :
    dens a b W (k + 1) x = 1 / (2 * W * |(a : ℝ)|) *
      ∫ t in (-(W : ℝ))..W, dens a b W k ((x - (((-b) ^ (k + 1) : ℤ) : ℝ) * t) / a) := by
  set c : ℝ := (((-b) ^ (k + 1) : ℤ) : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast pow_ne_zero _ (neg_ne_zero.2 hb)
  have habs : |c| = |(b : ℝ)| ^ (k + 1) := by rw [hc]; push_cast; rw [abs_pow, abs_neg]
  have key : ∫ t in (-(W : ℝ))..W, dens a b W k ((x - c * t) / a) =
      |c|⁻¹ * ∫ u in (x - |c| * W)..(x + |c| * W), dens a b W k (u / a) := by
    have := intervalIntegral.integral_comp_sub_mul (fun u => dens a b W k (u / a)) hc0 x
      (a := -(W : ℝ)) (b := W)
    rw [this, smul_eq_mul]
    rcases lt_or_gt_of_ne hc0 with h | h
    · rw [abs_of_neg h, show x - c * -(W : ℝ) = x + c * W by ring,
        show x - -c * W = x + c * W by ring, show x + -c * W = x - c * W by ring,
        intervalIntegral.integral_symm (x + c * W) (x - c * W)]
      ring
    · rw [abs_of_pos h, show x - c * -(W : ℝ) = x + c * W by ring]
  simp only [dens]; rw [key, habs]; ring

/-- Density property in integral form, by induction with Tonelli. -/
lemma lintegral_S (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < W)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ u, f (∑ i, u i * (coef a b k i : ℝ)) ∂(boxMeasure W k) =
      ENNReal.ofReal ((2 * W : ℝ) ^ (k + 1)) * ∫⁻ x, f x * ENNReal.ofReal (dens a b W k x) := by
  sorry

/-- `q̃_k` is the density of `∑ Uᵢ aⁱ(−b)^{k−i}`. -/
lemma density_set (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < W)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (volume {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W : ℝ)) W) ∧
        ∑ i, u i * (coef a b k i : ℝ) ∈ s}).toReal / (2 * W : ℝ) ^ (k + 1) =
      ∫ x in s, dens a b W k x := by
  sorry

/-! ### Second part: `|q_k − q̃_k| ≤ ε_k/(W C^k)` -/

lemma pmf_zero (a b : ℤ) (W : ℕ) (z : ℤ) :
    pmf a b W 0 z = if |z| ≤ W then (1 / (2 * W + 1) : ℝ) else 0 := by
  unfold pmf
  have hS : ∀ w : Fin 1 → ℤ, S a b 0 w = w 0 := by intro w; simp [S, coef]
  have hf : (box W 0).filter (fun w => S a b 0 w = z) =
      if |z| ≤ W then {fun _ => z} else ∅ := by
    ext w
    simp only [mem_filter, box, Fintype.mem_piFinset, Finset.mem_Icc, hS]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; funext i; rw [Fin.fin_one_eq_zero i]
      · rintro rfl; exact ⟨fun _ => abs_le.1 h, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro h1 rfl; exact h (abs_le.2 (h1 0))
  rw [hf]; split_ifs <;> simp

/-- `q_{k+1}(z) = (2W+1)⁻¹ ∑_{t ∈ [−W,W], a ∣ z − (−b)^{k+1}t} q_k((z − (−b)^{k+1}t)/a)`. -/
lemma pmf_succ (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (z : ℤ) :
    pmf a b W (k + 1) z = (∑ t ∈ Icc (-(W : ℤ)) W,
      if a ∣ z - (-b) ^ (k + 1) * t then pmf a b W k ((z - (-b) ^ (k + 1) * t) / a) else 0) /
        (2 * W + 1) := by
  sorry

/-- The solutions `t ∈ [−W, W]` of `ct ≡ z (mod |a|)` (`gcd(c, a) = 1`) form an arithmetic
progression `t₀ + m|a|`, `m < M`, with `t₀ + W < |a|` and `W − t_{M−1} < |a|`
(`paper.txt:4248–4252`). -/
lemma ap_sum (a c z : ℤ) (W : ℕ) (ha : a ≠ 0) (hac : IsCoprime c a) (hW : |a| ≤ W)
    (F : ℤ → ℝ) :
    ∃ t₀ : ℤ, ∃ M : ℕ, 1 ≤ M ∧ -(W : ℤ) ≤ t₀ ∧ t₀ < -W + |a| ∧
      W - |a| < t₀ + (M - 1) * |a| ∧ t₀ + (M - 1) * |a| ≤ W ∧
      ∑ t ∈ Icc (-(W : ℤ)) W, (if a ∣ z - c * t then F t else 0) =
        ∑ m ∈ range M, F (t₀ + m * |a|) := by
  sorry

/-- Riemann sums of a unimodal function on an arithmetic progression of step `C`
(`paper.txt:4254–4258`). Proof idea: `g = g(min(·,p)) + g(max(·,p)) − g(p)`, and a monotone
function with values in `[0, G]` has Riemann error in `[−2CG, 2CG]`. -/
lemma riemann_unimodal (g : ℝ → ℝ) (G C W t₀ p : ℝ) (M : ℕ) (hC : 0 < C) (hM : 1 ≤ M)
    (hg0 : ∀ t, 0 ≤ g t) (hgG : ∀ t, g t ≤ G) (hmono : MonotoneOn g (Iic p))
    (hanti : AntitoneOn g (Ici p)) (h1 : -W ≤ t₀) (h2 : t₀ ≤ -W + C)
    (h3 : W - C ≤ t₀ + ((M : ℝ) - 1) * C) (h4 : t₀ + ((M : ℝ) - 1) * C ≤ W) :
    |(∫ t in (-W)..W, g t) - C * ∑ m ∈ range M, g (t₀ + m * C)| ≤ 5 * C * G := by
  sorry

/-- The induction of "Second" (`paper.txt:4244–4262`). -/
lemma pmf_dens_err (a b : ℤ) (W : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hba : |b| ≤ |a|)
    (hab : IsCoprime a b) (hW : 4 * |a| ≤ W) (k : ℕ) (z : ℤ) :
    |pmf a b W k z - dens a b W k z| ≤ eps |(a : ℝ)| W k / (W * |(a : ℝ)| ^ k) := by
  sorry

lemma eps_le_aux (C W : ℝ) (hC : 0 ≤ C) (hW : 0 < W) (k : ℕ) :
    eps C W k ≤ (1 + C / (2 * W)) ^ k * (1 / (4 * W) + 2 * k * C / W) := by
  induction k with
  | zero => simp [eps]
  | succ k ih =>
    have hx : 0 ≤ C / (2 * W) := by positivity
    have h1 : 1 ≤ (1 + C / (2 * W)) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ 2 * C / W := by positivity
    simp only [eps]
    calc (1 + C / (2 * W)) * eps C W k + 2 * C / W
        ≤ (1 + C / (2 * W)) * ((1 + C / (2 * W)) ^ k * (1 / (4 * W) + 2 * k * C / W)) +
            (1 + C / (2 * W)) ^ (k + 1) * (2 * C / W) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) (le_mul_of_one_le_left h2 h1)
      _ = (1 + C / (2 * W)) ^ (k + 1) * (1 / (4 * W) + 2 * ((k + 1 : ℕ) : ℝ) * C / W) := by
          push_cast; ring

lemma one_add_pow_le (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx2 : x ≤ 1) (hnx : n * x < 1) :
    (1 + x) ^ n ≤ 1 / (1 - n * x) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : 1 + n * (-x) ≤ (1 + -x) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : ((1 + x) * (1 + -x)) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at h2
  have h3 : 0 ≤ (1 + x) ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

/-- `ε_n ≤ 4nC/W` (`paper.txt:4262`). -/
lemma eps_le (C W : ℝ) (n : ℕ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hW : 4 * n * C ≤ W) :
    eps C W n ≤ 4 * n * C / W := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW0 : 0 < W := by nlinarith
  have hx : 0 ≤ C / (2 * W) := by positivity
  have hnx : n * (C / (2 * W)) ≤ 1 / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hx2 : C / (2 * W) ≤ 1 := by nlinarith
  have hp : (1 + C / (2 * W)) ^ n ≤ 8 / 7 := by
    refine (one_add_pow_le _ n hx hx2 (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hA : 0 ≤ 1 / (4 * W) + 2 * n * C / W := by positivity
  refine (eps_le_aux C W (by linarith) hW0 n).trans ?_
  calc (1 + C / (2 * W)) ^ n * (1 / (4 * W) + 2 * n * C / W)
      ≤ 8 / 7 * (1 / (4 * W) + 2 * n * C / W) := mul_le_mul_of_nonneg_right hp hA
    _ = (8 / 7 * (1 / 4 + 2 * n * C)) / W := by field_simp
    _ ≤ (4 * n * C) / W := by
        apply div_le_div_of_nonneg_right _ hW0.le
        nlinarith
    _ = 4 * n * C / W := rfl

/-! ### Third part: layer cake and summation by parts -/

lemma S_abs_le (a b : ℤ) (W k : ℕ) (w : Fin (k + 1) → ℤ) (hw : w ∈ box W k) :
    |S a b k w| ≤ Rk a b W k := by
  have hRk : ((Rk a b W k : ℕ) : ℤ) = W * ∑ i ∈ range (k + 1), |a| ^ i * |b| ^ (k - i) := by
    unfold Rk; push_cast; congr 1
    exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (by positivity)
  rw [hRk]; unfold S
  calc |∑ i, w i * coef a b k i| ≤ ∑ i, |w i * coef a b k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), (W : ℤ) * (|a| ^ (i : ℕ) * |b| ^ (k - i)) := by
        gcongr with i
        have := Fintype.mem_piFinset.1 hw i; rw [Finset.mem_Icc] at this
        rw [abs_mul]; unfold coef; rw [abs_mul, abs_pow, abs_pow, abs_neg]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨this.1, this.2⟩) (by positivity)
    _ = W * ∑ i ∈ range (k + 1), |a| ^ i * |b| ^ (k - i) := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => |a| ^ i * |b| ^ (k - i))]

lemma Ef_eq (a b : ℤ) (W n : ℕ) (f : ℤ → ℝ) :
    (∑ w ∈ box W n, f (S a b n w)) / ((2 * W + 1 : ℝ) ^ (n + 1)) =
      ∑ z ∈ Icc (-(Rk a b W n : ℤ)) (Rk a b W n), pmf a b W n z * f z := by
  sorry

lemma sumIcc_succ (F : ℤ → ℝ) (N : ℕ) :
    ∑ z ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), F z =
      ∑ z ∈ Finset.Icc (-(N : ℤ)) N, F z + F (N + 1) + F (-(N + 1)) := by
  have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-(N : ℤ) - 1) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
    rw [Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.insert_Icc_left_eq_Icc_sub_one (by omega)]
    push_cast; congr 1; ring
  rw [h1, sum_insert (by simp; omega), sum_insert (by simp)]
  rw [show -(N : ℤ) - 1 = -((N : ℤ) + 1) by ring]; ring

/-- Layer-cake identity (Abel summation) for an even weight (`paper.txt:4264–4266`). -/
lemma abel_even (Q : ℕ → ℝ) (F : ℤ → ℝ) (N : ℕ) :
    ∑ z ∈ Icc (-(N : ℤ)) N, Q z.natAbs * F z =
      ∑ R ∈ range (N + 1), (Q R - Q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, F z +
        Q (N + 1) * ∑ z ∈ Icc (-(N : ℤ)) N, F z := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [sumIcc_succ (fun z => Q z.natAbs * F z), ih, Finset.sum_range_succ _ (N + 1), sumIcc_succ F]
    have h1 : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    have h2 : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    simp only [h1, h2]; ring

/-- Summation by parts (`paper.txt:4270–4276`). -/
lemma sum_parts_le (Q : ℕ → ℝ) (hQ : Antitone Q) (h0 : ∀ R, 0 ≤ Q R) (R₀ : ℕ) (h : 1 ≤ R₀) :
    ∑ R ∈ range R₀, (2 * (R : ℝ) + 1) * (Q R - Q (R + 1)) ≤ (2 * R₀ - 1) * Q 0 := by
  suffices H : ∀ R₀, 1 ≤ R₀ → ∑ R ∈ range R₀, (2 * (R : ℝ) + 1) * (Q R - Q (R + 1)) +
      (2 * R₀ - 1) * Q R₀ ≤ (2 * R₀ - 1) * Q 0 by
    have := H R₀ h
    have h1 : (0 : ℝ) ≤ (2 * R₀ - 1) * Q R₀ :=
      mul_nonneg (by have : (1 : ℝ) ≤ R₀ := (by exact_mod_cast h); linarith) (h0 _)
    linarith
  intro R₀ h
  induction R₀, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_range_succ]
    have := hQ (Nat.zero_le m)
    push_cast
    nlinarith

lemma Rk_le (a b : ℤ) (W k : ℕ) (hba : |b| ≤ |a|) :
    (Rk a b W k : ℝ) ≤ (k + 1) * W * |(a : ℝ)| ^ k := by
  have hab' : |(b : ℝ)| ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hba
  unfold Rk; rw [Nat.cast_mul, Nat.cast_sum]
  have h : ∀ i ∈ range (k + 1), (((|a| ^ i * |b| ^ (k - i)).toNat : ℕ) : ℝ) ≤ |(a : ℝ)| ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show (((|a| ^ i * |b| ^ (k - i)).toNat : ℕ) : ℝ) = ((|a| ^ i * |b| ^ (k - i) : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]]
    push_cast
    calc |(a : ℝ)| ^ i * |(b : ℝ)| ^ (k - i) ≤ |(a : ℝ)| ^ i * |(a : ℝ)| ^ (k - i) := by
          gcongr
      _ = |(a : ℝ)| ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
  calc (W : ℝ) * ∑ i ∈ range (k + 1), (((|a| ^ i * |b| ^ (k - i)).toNat : ℕ) : ℝ)
      ≤ W * ∑ i ∈ range (k + 1), |(a : ℝ)| ^ k := by gcongr with i hi; exact h i hi
    _ = (k + 1) * W * |(a : ℝ)| ^ k := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `(2R_n + 1)·4n/(W²C^{n−1}) ≤ 9n(n+1)C/W` (`paper.txt:4266–4268`). -/
lemma final_numeric (n : ℕ) (C W Rn : ℝ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hW : 4 * n * C ≤ W)
    (hR : Rn ≤ (n + 1) * W * C ^ n) :
    (2 * Rn + 1) * (4 * n * C / W / (W * C ^ n)) ≤ 9 * n * (n + 1) * C / W := by
  have hC0 : 0 < C := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW4 : 4 ≤ W := by nlinarith
  have hCn : 1 ≤ C ^ n := one_le_pow₀ hC
  have hD : 0 < W * C ^ n := by positivity
  have hWC : 4 ≤ W * C ^ n := by nlinarith
  have h1 : (2 * Rn + 1) / (W * C ^ n) ≤ 9 * (n + 1) / 4 := by
    rw [div_le_iff₀ hD]; nlinarith
  rw [show (2 * Rn + 1) * (4 * n * C / W / (W * C ^ n)) =
      (2 * Rn + 1) / (W * C ^ n) * (4 * n * C / W) by ring]
  calc (2 * Rn + 1) / (W * C ^ n) * (4 * n * C / W) ≤ 9 * (n + 1) / 4 * (4 * n * C / W) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 9 * n * (n + 1) * C / W := by ring

/-! ### Assembly -/

/-- P2.4 under `|b| ≤ |a|`. -/
theorem core (n : ℕ) (a b : ℤ) (W₀ : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Int.gcd a b = 1) (hW : 4 * n * max |a| |b| ≤ W₀) (hba : |b| ≤ |a|) :
    P24Body n a b W₀ := by
  unfold P24Body
  intro C coef Rn box Ef
  have hC : C = |a| := max_eq_left hba
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have hCa : (C : ℝ) = |(a : ℝ)| := by rw [hC, Int.cast_abs]
  have hW' : 4 * n * |a| ≤ (W₀ : ℤ) := by rwa [max_eq_left hba] at hW
  have hWa : 4 * |a| ≤ (W₀ : ℤ) := by
    have : (4 : ℤ) * |a| ≤ 4 * n * |a| := by
      have := abs_pos.2 ha; nlinarith [show (1 : ℤ) ≤ n by exact_mod_cast hn]
    exact this.trans hW'
  have hWR : 4 * n * |(a : ℝ)| ≤ W₀ := by rw [← Int.cast_abs]; exact_mod_cast hW'
  have hW0 : 0 < W₀ := by
    have : (0 : ℤ) < W₀ := lt_of_lt_of_le (by have := abs_pos.2 ha; linarith) hWa
    exact_mod_cast this
  have hW0R : (0 : ℝ) < W₀ := by exact_mod_cast hW0
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hab
  set q := dens a b W₀ n with hq
  have hRn : Rn = Rk a b W₀ n := rfl
  -- `q` at integers is `Q ∘ natAbs`
  set Q : ℕ → ℝ := fun m => q m with hQ
  have hQz : ∀ z : ℤ, Q z.natAbs = q z := by
    intro z
    simp only [hQ]
    rw [show ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    rcases le_total 0 (z : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hq, dens_even]
  have hQ0 : Q (Rn + 1) = 0 := by
    simp only [hQ]
    apply dens_eq_zero a b W₀ n ha
    show (Rk a b W₀ n : ℝ) < |((Rk a b W₀ n + 1 : ℕ) : ℝ)|
    rw [abs_of_nonneg (by positivity)]; push_cast; linarith
  have habel : ∀ F : ℤ → ℝ, ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) *
      ∑ z ∈ Icc (-(R : ℤ)) R, F z = ∑ z ∈ Icc (-(Rn : ℤ)) Rn, q z * F z := by
    intro F
    have := abel_even Q F Rn
    rw [hQ0, zero_mul, add_zero] at this
    simp only [hQ, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    exact sum_congr rfl fun z _ => by rw [← hQz]
  -- the error bound with `f ∈ [0,1]`
  have herr : ∀ f : ℤ → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
      |Ef f - ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, f z| ≤
        9 * n * (n + 1) * C / W₀ := by
    intro f hf
    have hEf : Ef f = ∑ z ∈ Icc (-(Rn : ℤ)) Rn, pmf a b W₀ n z * f z := Ef_eq a b W₀ n f
    rw [hEf, habel, ← sum_sub_distrib]
    have hpt : ∀ z, |pmf a b W₀ n z - q z| ≤ 4 * n * |(a : ℝ)| / W₀ / (W₀ * |(a : ℝ)| ^ n) := by
      intro z
      refine (pmf_dens_err a b W₀ ha hb hba hcop hWa n z).trans ?_
      gcongr
      exact eps_le _ _ n hn ha1 hWR
    calc |∑ z ∈ Icc (-(Rn : ℤ)) Rn, (pmf a b W₀ n z * f z - q z * f z)|
        ≤ ∑ z ∈ Icc (-(Rn : ℤ)) Rn, |pmf a b W₀ n z * f z - q z * f z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Icc (-(Rn : ℤ)) Rn, 4 * n * |(a : ℝ)| / W₀ / (W₀ * |(a : ℝ)| ^ n) := by
          refine sum_le_sum fun z _ => ?_
          rw [← sub_mul, abs_mul]
          have h1 := hf z
          rw [abs_of_nonneg h1.1]
          exact (mul_le_of_le_one_right (abs_nonneg _) h1.2).trans (hpt z)
      _ = (2 * Rn + 1) * (4 * n * |(a : ℝ)| / W₀ / (W₀ * |(a : ℝ)| ^ n)) := by
          rw [sum_const, Int.card_Icc, nsmul_eq_mul]
          congr 1
          rw [show (Rn : ℤ) + 1 - -(Rn : ℤ) = ((2 * Rn + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          push_cast; ring
      _ ≤ 9 * n * (n + 1) * C / W₀ := by
          rw [hCa]
          exact final_numeric n _ _ _ hn ha1 hWR (Rk_le a b W₀ n hba)
  refine ⟨q, fun s hs => density_set a b W₀ n ha hb hW0 s hs, dens_continuous a b W₀ n ha hn,
    dens_even a b W₀ n, dens_antitoneOn a b W₀ n ha, fun x hx => dens_eq_zero a b W₀ n ha x hx,
    dens_le_zero a b W₀ n ha, ?_, herr, ?_, ?_⟩
  · rw [hCa]; exact dens_zero_le a b W₀ n ha
  · have h1 := herr (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hE1 : Ef (fun _ => 1) = 1 := by
      show (∑ w ∈ box, (1 : ℝ)) / ((2 * W₀ + 1 : ℝ) ^ (n + 1)) = 1
      rw [sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, prod_const, Finset.card_univ,
        Fintype.card_fin, Int.card_Icc,
        show (W₀ : ℤ) + 1 - -(W₀ : ℤ) = ((2 * W₀ + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
      have : (0 : ℝ) < (2 * W₀ + 1) ^ (n + 1) := by positivity
      push_cast
      exact div_self this.ne'
    rw [hE1] at h1
    have hs : ∑ R ∈ range (Rn + 1), (2 * (R : ℝ) + 1) * (q R - q (R + 1)) =
        ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, (1 : ℝ) := by
      refine sum_congr rfl fun R _ => ?_
      rw [sum_const, Int.card_Icc,
        show (R : ℤ) + 1 - -(R : ℤ) = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hs, abs_sub_comm]; exact h1
  · intro R₀ hR₀
    have hanti : Antitone Q := fun x y hxy =>
      dens_antitoneOn a b W₀ n ha (mem_Ici.2 (Nat.cast_nonneg x)) (mem_Ici.2 (Nat.cast_nonneg y))
        (Nat.cast_le.2 hxy)
    have h := sum_parts_le Q hanti (fun R => dens_nonneg _ _ _ _ _) R₀ hR₀
    simp only [hQ, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    refine h.trans ?_
    have hq0 := dens_zero_le a b W₀ n ha
    rw [← hq] at hq0
    have hR : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
    have hpos : 0 < (W₀ : ℝ) * (C : ℝ) ^ n := by rw [hCa]; positivity
    calc (2 * (R₀ : ℝ) - 1) * q 0 ≤ (2 * R₀ - 1) * (1 / (2 * W₀ * |(a : ℝ)| ^ n)) :=
          mul_le_mul_of_nonneg_left hq0 (by linarith)
      _ ≤ R₀ / (W₀ * (C : ℝ) ^ n) := by
          rw [hCa] at hpos ⊢
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos]
          nlinarith

/-- Reversing `i ↔ n − i` swaps `(a, −b)` with `(−b, a)` (`paper.txt:4228`). -/
theorem body_symm (n : ℕ) (a b : ℤ) (W₀ : ℕ) (h : P24Body n (-b) (-a) W₀) :
    P24Body n a b W₀ := by
  sorry

end P24

/-- **P2.4** For `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`, `w ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`, the density
`q̃_n` of the continuous analogue is continuous, even, nonincreasing on `[0,∞)`, supported on
`[−R_n, R_n]`, bounded by `q̃_n(0) ≤ (2W₀Cⁿ)⁻¹`, and the layer-cake comparison holds with
`Δq̃_n(R) = q̃_n(R) − q̃_n(R+1)`. -/
theorem prop_2_4 (n : ℕ) (a b : ℤ) (W₀ : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Int.gcd a b = 1) (hW : 4 * n * max |a| |b| ≤ W₀) :
    let C : ℤ := max |a| |b|
    let coef : Fin (n + 1) → ℤ := fun i => a ^ (i : ℕ) * (-b) ^ (n - i)
    let Rn : ℕ := W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat
    let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Icc (-(W₀ : ℤ)) W₀
    let Ef : (ℤ → ℝ) → ℝ := fun f =>
      (∑ w ∈ box, f (∑ i, w i * coef i)) / ((2 * W₀ + 1 : ℝ) ^ (n + 1))
    ∃ q : ℝ → ℝ,
      -- `q` is the density of `∑ Uᵢ coefᵢ`, `Uᵢ ∼ Unif[−W₀, W₀]` i.i.d.
      (∀ s : Set ℝ, MeasurableSet s →
        (volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
          ∑ i, u i * coef i ∈ s}).toReal / (2 * W₀ : ℝ) ^ (n + 1) = ∫ x in s, q x) ∧
      Continuous q ∧ (∀ x : ℝ, q (-x) = q x) ∧ AntitoneOn q (Set.Ici 0) ∧
      (∀ x : ℝ, Rn < |x| → q x = 0) ∧ (∀ x : ℝ, q x ≤ q 0) ∧ q 0 ≤ 1 / (2 * W₀ * (C : ℝ) ^ n) ∧
      (∀ f : ℤ → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
        |Ef f - ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, f z| ≤
          9 * n * (n + 1) * C / W₀) ∧
      |∑ R ∈ range (Rn + 1), (2 * R + 1) * (q R - q (R + 1)) - 1| ≤ 9 * n * (n + 1) * C / W₀ ∧
      ∀ R₀ : ℕ, 1 ≤ R₀ →
        ∑ R ∈ range R₀, (2 * R + 1) * (q R - q (R + 1)) ≤ R₀ / (W₀ * (C : ℝ) ^ n) := by
  show P24Body n a b W₀
  rcases le_total |b| |a| with h | h
  · exact P24.core n a b W₀ hn ha hb hab hW h
  · refine P24.body_symm n a b W₀ (P24.core n (-b) (-a) W₀ hn (neg_ne_zero.2 hb)
      (neg_ne_zero.2 ha) ?_ ?_ (by simpa using h))
    · rw [Int.gcd_neg, Int.neg_gcd, Int.gcd_comm, hab]
    · simpa [abs_neg, max_comm] using hW

end IntegerFactorization
