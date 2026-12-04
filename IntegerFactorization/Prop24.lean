module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Proposition 2.4 — equidistribution of discrete homogeneous linear forms
(PDF p. 9, proof pp. 51–52) — item P2.4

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
def LinearFormEquidist (n : ℕ) (a b : ℤ) (W₀ : ℕ) : Prop :=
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

namespace LinearFormSum

/-- `coef a b k i = aⁱ(−b)^{k−i}` (PDF p. 9). -/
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
`[−|b|^{k+1}W, |b|^{k+1}W]` of `(−b)^{k+1} U` (PDF p. 51). -/
noncomputable def dens (a b : ℤ) (W : ℕ) : ℕ → ℝ → ℝ
  | 0, x => if |x| ≤ W then 1 / (2 * W) else 0
  | k + 1, x => 1 / (2 * W * |(b : ℝ)| ^ (k + 1) * |(a : ℝ)|) *
      ∫ u in (x - |(b : ℝ)| ^ (k + 1) * W)..(x + |(b : ℝ)| ^ (k + 1) * W), dens a b W k (u / a)

/-- `R_k = W ∑ |a|ⁱ|b|^{k−i}`. -/
def Rk (a b : ℤ) (W k : ℕ) : ℕ := W * ∑ i ∈ range (k + 1), (|a| ^ i * |b| ^ (k - i)).toNat

/-- `ε_0 = 1/(4W)`, `ε_{k+1} = (1 + C/(2W)) ε_k + 2C/W` (PDF pp. 51–52). -/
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

/-- `‖q̃_k‖_∞ ≤ (2W|a|^k)⁻¹` (PDF p. 51). -/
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
(PDF p. 51, direct version). -/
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

lemma dens_abs (a b : ℤ) (W k : ℕ) (x : ℝ) : dens a b W k |x| = dens a b W k x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, dens_even]

lemma dens_le_of_abs_le (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) {s t : ℝ} (h : |s| ≤ |t|) :
    dens a b W k t ≤ dens a b W k s := by
  rw [← dens_abs a b W k s, ← dens_abs a b W k t]
  exact dens_antitoneOn a b W k ha (abs_nonneg s) (abs_nonneg t) h

lemma Rk_cast
 (a b : ℤ) (W k : ℕ) :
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

instance (W k : ℕ) : SigmaFinite (boxMeasure W k) := by unfold boxMeasure; infer_instance

lemma lintegral_affine (α c : ℝ) (hα : α ≠ 0) (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ y, g (c + α * y) = ENNReal.ofReal |α⁻¹| * ∫⁻ x, g x := by
  have h1 : ∫⁻ y, g (c + α * y) = ∫⁻ x, g (c + x) ∂(Measure.map (α * ·) volume) := by
    rw [lintegral_map (f := fun x => g (c + x)) (hg.comp (measurable_const_add c))
      (measurable_const_mul α)]
  rw [h1, Real.map_volume_mul_left hα, lintegral_smul_measure, lintegral_add_left_eq_self,
    smul_eq_mul]

lemma lintegral_Icc_dens (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < W) (x : ℝ) :
    ∫⁻ t in Icc (-(W : ℝ)) W, ENNReal.ofReal (dens a b W k ((x - (((-b) ^ (k + 1) : ℤ) : ℝ) * t) /
        a)) =
      ENNReal.ofReal (2 * W * |(a : ℝ)| * dens a b W (k + 1) x) := by
  have hm : Measurable (fun t : ℝ => dens a b W k ((x - (((-b) ^ (k + 1) : ℤ) : ℝ) * t) / a)) :=
    (dens_measurable a b W k ha).comp
      ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _)
  have hint : IntegrableOn (fun t : ℝ => dens a b W k ((x - (((-b) ^ (k + 1) : ℤ) : ℝ) * t) / a))
      (Icc (-(W : ℝ)) W) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * W * |(a : ℝ)| ^ k))
      measure_Icc_lt_top.ne hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg _ _ _ _ _)]
    exact dens_le_bound a b W k ha _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => dens_nonneg _ _ _ _ _)]
  congr 1
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hA : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 ha)
  rw [dens_tform a b W k hb x, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]
  field_simp

lemma sum_cons_real (a b : ℤ) (k : ℕ) (t : ℝ) (v : Fin (k + 1) → ℝ) :
    ∑ i, (Fin.cons t v : Fin (k + 2) → ℝ) i * (coef a b (k + 1) i : ℝ) =
      (((-b) ^ (k + 1) : ℤ) : ℝ) * t + a * ∑ i, v i * (coef a b k i : ℝ) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  · simp [coef]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coef, Fin.val_succ]
    rw [Nat.succ_sub_succ, pow_succ]; push_cast; ring

/-- Density property in integral form, by induction with Tonelli. -/
lemma lintegral_S (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < W)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ u, f (∑ i, u i * (coef a b k i : ℝ)) ∂(boxMeasure W k) =
      ENNReal.ofReal ((2 * W : ℝ) ^ (k + 1)) * ∫⁻ x, f x * ENNReal.ofReal (dens a b W k x) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  induction k generalizing f with
  | zero =>
    have hmp := measurePreserving_piUnique (fun _ : Fin 1 => volume.restrict (Icc (-(W : ℝ)) W))
    have hS : (fun u : Fin 1 → ℝ => f (∑ i, u i * (coef a b 0 i : ℝ))) =
        fun u => f (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ) u) := by
      funext u; simp [coef, MeasurableEquiv.piUnique]
    unfold boxMeasure
    rw [hS, hmp.lintegral_comp hf]
    have hind : ∀ x, f x * ENNReal.ofReal (dens a b W 0 x) =
        (Icc (-(W : ℝ)) W).indicator (fun x => f x * ENNReal.ofReal (1 / (2 * W))) x := by
      intro x
      by_cases hx : x ∈ Icc (-(W : ℝ)) W
      · rw [Set.indicator_of_mem hx]; simp only [dens]; rw [ite_eq_left (abs_le.2 hx)]
      · rw [Set.indicator_of_notMem hx]; simp only [dens]
        rw [ite_eq_right (fun h => hx (abs_le.1 h))]; simp
    simp_rw [hind]
    rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ hf, mul_comm, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * (W : ℝ)) * (2 * W) ^ (0 + 1) = 1 := by rw [zero_add, pow_one]; field_simp
    rw [this, ENNReal.ofReal_one, mul_one]
  | succ k ih =>
    set c : ℝ := (((-b) ^ (k + 1) : ℤ) : ℝ) with hc
    have hA : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 ha)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 2) => volume.restrict (Icc (-(W : ℝ)) W)) 0
    have hF : Measurable (fun u : Fin (k + 2) → ℝ => f (∑ i, u i * (coef a b (k + 1) i : ℝ))) :=
      by fun_prop
    have h1 : ∫⁻ u, f (∑ i, u i * (coef a b (k + 1) i : ℝ)) ∂(boxMeasure W (k + 1)) =
        ∫⁻ p : ℝ × (Fin (k + 1) → ℝ), f (c * p.1 + a * ∑ i, p.2 i * (coef a b k i : ℝ))
          ∂((volume.restrict (Icc (-(W : ℝ)) W)).prod (boxMeasure W k)) := by
      unfold boxMeasure
      rw [← (MeasurePreserving.symm _ hmp).lintegral_comp hF]
      congr 1; funext p
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_apply]
      rw [sum_cons_real]
    have hG : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        f (c * p.1 + a * ∑ i, p.2 i * (coef a b k i : ℝ))) :=
      by fun_prop
    rw [h1, lintegral_prod _ hG.aemeasurable]
    have h2 : ∀ t : ℝ, ∫⁻ v, f (c * t + a * ∑ i, v i * (coef a b k i : ℝ)) ∂(boxMeasure W k) =
        ENNReal.ofReal ((2 * W : ℝ) ^ (k + 1)) * (ENNReal.ofReal |(a : ℝ)⁻¹| *
          ∫⁻ x, f x * ENNReal.ofReal (dens a b W k ((x - c * t) / a))) := by
      intro t
      rw [ih (fun y => f (c * t + a * y)) (hf.comp (measurable_const.add
        (measurable_const.mul measurable_id)))]
      congr 1
      have hgm : Measurable (fun x => f x * ENNReal.ofReal (dens a b W k ((x - c * t) / a))) :=
        hf.mul (ENNReal.measurable_ofReal.comp ((dens_measurable a b W k ha).comp
          ((measurable_id.sub measurable_const).div_const _)))
      rw [← lintegral_affine (a : ℝ) (c * t) (Int.cast_ne_zero.2 ha) _ hgm]
      congr 1; funext y
      congr 3
      field_simp; ring
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hjoint : Measurable (Function.uncurry fun (t x : ℝ) =>
        f x * ENNReal.ofReal (dens a b W k ((x - c * t) / a))) :=
      (hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
        ((dens_measurable a b W k ha).comp
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).div_const _)))
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have h3 : ∀ x, ∫⁻ t in Icc (-(W : ℝ)) W, f x * ENNReal.ofReal (dens a b W k ((x - c * t) / a)) =
        ENNReal.ofReal (2 * W * |(a : ℝ)|) * (f x * ENNReal.ofReal (dens a b W (k + 1) x)) := by
      intro x
      have hmt : Measurable (fun t : ℝ => ENNReal.ofReal (dens a b W k ((x - c * t) / a))) :=
        ENNReal.measurable_ofReal.comp ((dens_measurable a b W k ha).comp
          ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _))
      rw [lintegral_const_mul _ hmt, hc, lintegral_Icc_dens a b W k ha hb hW x,
        ENNReal.ofReal_mul (by positivity)]
      ring
    simp_rw [h3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [abs_inv]; field_simp; ring

lemma density_set (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hW : 0 < W)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (volume {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W : ℝ)) W) ∧
        ∑ i, u i * (coef a b k i : ℝ) ∈ s}).toReal / (2 * W : ℝ) ^ (k + 1) =
      ∫ x in s, dens a b W k x := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  set S : (Fin (k + 1) → ℝ) → ℝ := fun u => ∑ i, u i * (coef a b k i : ℝ) with hSdef
  have hSm : Measurable S := by fun_prop
  have hset : {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W : ℝ)) W) ∧ S u ∈ s} =
      (Set.univ.pi fun _ => Icc (-(W : ℝ)) W) ∩ S ⁻¹' s := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_preimage]
  have hvol : volume {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W : ℝ)) W) ∧ S u ∈ s} =
      boxMeasure W k (S ⁻¹' s) := by
    rw [hset, boxMeasure, ← Measure.restrict_pi_pi, Measure.restrict_apply (hSm hs),
      ← volume_pi, Set.inter_comm]
  have hl := lintegral_S a b W k ha hb hW (s.indicator 1) (measurable_one.indicator hs)
  have h2 : ∫⁻ u, s.indicator 1 (S u) ∂(boxMeasure W k) = boxMeasure W k (S ⁻¹' s) := by
    have : (fun u => s.indicator (1 : ℝ → ENNReal) (S u)) = (S ⁻¹' s).indicator 1 := by
      funext u; by_cases h : S u ∈ s <;> simp [Set.indicator, h]
    rw [this, lintegral_indicator_one (hSm hs)]
  have h3 : ∫⁻ x, s.indicator 1 x * ENNReal.ofReal (dens a b W k x) =
      ∫⁻ x in s, ENNReal.ofReal (dens a b W k x) := by
    rw [← lintegral_indicator hs]; congr 1; funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hvol, ← h2, hl, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => dens_nonneg _ _ _ _ _)
      (dens_measurable a b W k ha).aestronglyMeasurable]
  field_simp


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


/-- The solutions `t ∈ [−W, W]` of `ct ≡ z (mod |a|)` (`gcd(c, a) = 1`) form an arithmetic
progression `t₀ + m|a|`, `m < M`, with `t₀ + W < |a|` and `W − t_{M−1} < |a|`
(PDF p. 52). -/
lemma ap_sum (a c z : ℤ) (W : ℕ) (ha : a ≠ 0) (hac : IsCoprime c a) (hW : |a| ≤ W)
    (F : ℤ → ℝ) :
    ∃ t₀ : ℤ, ∃ M : ℕ, 1 ≤ M ∧ -(W : ℤ) ≤ t₀ ∧ t₀ < -W + |a| ∧
      W - |a| < t₀ + (M - 1) * |a| ∧ t₀ + (M - 1) * |a| ≤ W ∧
      (∀ m < M, a ∣ z - c * (t₀ + m * |a|)) ∧
      ∑ t ∈ Finset.Icc (-(W : ℤ)) W, (if a ∣ z - c * t then F t else 0) =
        ∑ m ∈ range M, F (t₀ + m * |a|) := by
  set A := |a| with hA
  have hA0 : 0 < A := abs_pos.2 ha
  have hAa : A ∣ a := (abs_dvd_self a)
  obtain ⟨u, v, huv⟩ := hac
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℤ, t₀ = -(W : ℤ) + (u * z + W) % A := ⟨_, rfl⟩
  have hmod0 := Int.emod_nonneg (u * z + W) hA0.ne'
  have hmod1 := Int.emod_lt_of_pos (u * z + W) hA0
  have ht₀' : t₀ = u * z - A * ((u * z + W) / A) := by rw [ht₀, Int.emod_def]; ring
  have hdiv : ∀ t, a ∣ z - c * t ↔ A ∣ t - t₀ := by
    intro t
    rw [← abs_dvd (a := a)]
    constructor
    · intro h
      have e : t - t₀ = -u * (z - c * t) + a * (v * t) + A * ((u * z + W) / A) := by
        rw [ht₀']; linear_combination (-t) * huv
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hAa _))
        (dvd_mul_right _ _)
    · intro h
      have e : z - c * t = -c * (t - t₀) + a * (v * z) + c * (A * ((u * z + W) / A)) := by
        rw [ht₀']; linear_combination (-z) * huv
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hAa _))
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hlo : -(W : ℤ) ≤ t₀ := by rw [ht₀]; linarith
  have hhi : t₀ < -W + A := by rw [ht₀]; linarith
  set q := (W - t₀) / A with hq
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by linarith) hA0.le
  have hdq := Int.mul_ediv_add_emod ((W : ℤ) - t₀) A
  have hr0 := Int.emod_nonneg ((W : ℤ) - t₀) hA0.ne'
  have hr1 := Int.emod_lt_of_pos ((W : ℤ) - t₀) hA0
  rw [← hq] at hdq
  have hqM : (((q.toNat + 1 : ℕ) : ℤ) - 1) = q := by
    push_cast; rw [Int.toNat_of_nonneg hq0]; ring
  have hset : (Finset.Icc (-(W : ℤ)) W).filter (fun t => a ∣ z - c * t) =
      (range (q.toNat + 1)).image (fun m : ℕ => t₀ + m * A) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, hdiv]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, hm⟩⟩
      have hm0 : 0 ≤ m := by
        by_contra hneg
        push Not at hneg
        have : A * m ≤ -A := by nlinarith
        linarith
      have hmq : m ≤ q := by
        by_contra hgt
        push Not at hgt
        have : A * (q + 1) ≤ A * m := mul_le_mul_of_nonneg_left (by linarith) hA0.le
        linarith
      refine ⟨m.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg hm0]
      linarith [mul_comm m A]
    · rintro ⟨m, hm, rfl⟩
      have hmq : (m : ℤ) ≤ q := by omega
      refine ⟨⟨?_, ?_⟩, ⟨m, by ring⟩⟩
      · have : (0 : ℤ) ≤ m * A := by positivity
        linarith
      · have : (m : ℤ) * A ≤ q * A := mul_le_mul_of_nonneg_right hmq hA0.le
        linarith [mul_comm q A]
  refine ⟨t₀, q.toNat + 1, by omega, hlo, hhi, ?_, ?_, ?_, ?_⟩
  · rw [hqM]; linarith [mul_comm q A]
  · rw [hqM]; linarith [mul_comm q A]
  · intro m hm
    have : t₀ + m * A ∈ (Finset.Icc (-(W : ℤ)) W).filter (fun t => a ∣ z - c * t) := by
      rw [hset]; exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩
    exact (Finset.mem_filter.1 this).2
  · rw [← Finset.sum_filter, hset, Finset.sum_image]
    intro m _ m' _ h
    have h' : (m : ℤ) * A = m' * A := by simp only at h; linarith
    exact_mod_cast mul_right_cancel₀ hA0.ne' h'

lemma riemann_mono (h : ℝ → ℝ) (G C W t₀ : ℝ) (N : ℕ) (hC : 0 < C) (hm : Monotone h)
    (h0 : ∀ t, 0 ≤ h t) (hG : ∀ t, h t ≤ G) (h1 : -W ≤ t₀) (h2 : t₀ ≤ -W + C)
    (h3 : W - C ≤ t₀ + N * C) (h4 : t₀ + N * C ≤ W) :
    -(C * G) ≤ (∫ t in (-W)..W, h t) - C * ∑ m ∈ range (N + 1), h (t₀ + m * C) ∧
    (∫ t in (-W)..W, h t) - C * ∑ m ∈ range (N + 1), h (t₀ + m * C) ≤ 2 * (C * G) := by
  have hint : ∀ α β, IntervalIntegrable h volume α β := fun α β => hm.intervalIntegrable
  have hsplit : (∫ t in (-W)..W, h t) = (∫ t in (-W)..t₀, h t) +
      (∑ m ∈ range N, ∫ t in (t₀ + m * C)..(t₀ + ((m + 1 : ℕ) : ℝ) * C), h t) +
      ∫ t in (t₀ + N * C)..W, h t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => t₀ + m * C)
      (fun k _ => hint _ _)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hpiece : ∀ m : ℕ, C * h (t₀ + m * C) ≤
      ∫ t in (t₀ + m * C)..(t₀ + ((m + 1 : ℕ) : ℝ) * C), h t ∧
      ∫ t in (t₀ + m * C)..(t₀ + ((m + 1 : ℕ) : ℝ) * C), h t ≤
        C * h (t₀ + ((m + 1 : ℕ) : ℝ) * C) := by
    intro m
    have hTT : t₀ + ((m + 1 : ℕ) : ℝ) * C = (t₀ + m * C) + C := by push_cast; ring
    have hle : t₀ + m * C ≤ t₀ + ((m + 1 : ℕ) : ℝ) * C := by rw [hTT]; linarith
    rw [hTT] at hle ⊢
    constructor
    · have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint _ _)
        (fun t ht => hm ht.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
    · have := intervalIntegral.integral_mono_on hle (hint _ _) intervalIntegrable_const
        (fun t ht => hm ht.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
  have hlo : C * ∑ m ∈ range N, h (t₀ + m * C) ≤
      ∑ m ∈ range N, ∫ t in (t₀ + m * C)..(t₀ + ((m + 1 : ℕ) : ℝ) * C), h t := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (hpiece m).1
  have hhi : ∑ m ∈ range N, ∫ t in (t₀ + m * C)..(t₀ + ((m + 1 : ℕ) : ℝ) * C), h t ≤
      C * ∑ m ∈ range N, h (t₀ + ((m + 1 : ℕ) : ℝ) * C) := by
    rw [mul_sum]; exact sum_le_sum fun m _ => (hpiece m).2
  have hs1 : C * ∑ m ∈ range (N + 1), h (t₀ + m * C) =
      C * ∑ m ∈ range N, h (t₀ + m * C) + C * h (t₀ + N * C) := by
    rw [sum_range_succ, mul_add]
  have hs2 : C * ∑ m ∈ range (N + 1), h (t₀ + m * C) =
      C * ∑ m ∈ range N, h (t₀ + ((m + 1 : ℕ) : ℝ) * C) + C * h t₀ := by
    rw [sum_range_succ', mul_add]; simp
  have hG0 : 0 ≤ G := (h0 0).trans (hG 0)
  have hA0 : 0 ≤ ∫ t in (-W)..t₀, h t := intervalIntegral.integral_nonneg h1 (fun t _ => h0 t)
  have hA1 : ∫ t in (-W)..t₀, h t ≤ C * G := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -W) (b := t₀) (f := h)
      (C := G) (fun t _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hG t)
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ t₀ - -W by linarith)] at this
    have h5 : G * (t₀ - -W) ≤ G * C := mul_le_mul_of_nonneg_left (by linarith) hG0
    linarith [le_abs_self (∫ t in (-W)..t₀, h t)]
  have hB0 : 0 ≤ ∫ t in (t₀ + N * C)..W, h t :=
    intervalIntegral.integral_nonneg h4 (fun t _ => h0 t)
  have hB1 : ∫ t in (t₀ + N * C)..W, h t ≤ C * G := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ + N * C) (b := W)
      (f := h) (C := G) (fun t _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hG t)
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ W - (t₀ + N * C) by linarith)] at this
    have h5 : G * (W - (t₀ + N * C)) ≤ G * C := mul_le_mul_of_nonneg_left (by linarith) hG0
    linarith [le_abs_self (∫ t in (t₀ + N * C)..W, h t)]
  have hN1 : C * h (t₀ + N * C) ≤ C * G := mul_le_mul_of_nonneg_left (hG _) hC.le
  have hN2 : 0 ≤ C * h t₀ := mul_nonneg hC.le (h0 _)
  rw [hsplit]
  constructor <;> linarith

/-- Riemann sums of a unimodal function on an arithmetic progression of step `C`
(PDF p. 52). Proof: `g = g(min(·,p)) − (g(p) − g(max(·,p)))`, a difference of two
monotone functions with values in `[0, G]`, each with Riemann error in `[−CG, 2CG]`. -/
lemma riemann_unimodal (g : ℝ → ℝ) (G C W t₀ p : ℝ) (M : ℕ) (hC : 0 < C) (hM : 1 ≤ M)
    (hg0 : ∀ t, 0 ≤ g t) (hgG : ∀ t, g t ≤ G) (hmono : MonotoneOn g (Iic p))
    (hanti : AntitoneOn g (Ici p)) (h1 : -W ≤ t₀) (h2 : t₀ ≤ -W + C)
    (h3 : W - C ≤ t₀ + ((M : ℝ) - 1) * C) (h4 : t₀ + ((M : ℝ) - 1) * C ≤ W) :
    |(∫ t in (-W)..W, g t) - C * ∑ m ∈ range M, g (t₀ + m * C)| ≤ 5 * C * G := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hMN : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
  rw [hMN] at h3 h4
  have hG0 : 0 ≤ G := (hg0 0).trans (hgG 0)
  have hgp : ∀ t, g t ≤ g p := fun t => by
    rcases le_total t p with h | h
    · exact hmono (Set.mem_Iic.2 h) (Set.mem_Iic.2 le_rfl) h
    · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  have m1 : Monotone (fun t => g (min t p)) := fun s t hst =>
    hmono (Set.mem_Iic.2 (min_le_right _ _)) (Set.mem_Iic.2 (min_le_right _ _))
      (min_le_min_right _ hst)
  have m2 : Monotone (fun t => g p - g (max t p)) := fun s t hst => by
    have := hanti (Set.mem_Ici.2 (le_max_right s p)) (Set.mem_Ici.2 (le_max_right t p))
      (max_le_max_right _ hst)
    simp only; linarith
  have hsplit : ∀ t, g t = g (min t p) - (g p - g (max t p)) := fun t => by
    rcases le_total t p with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  have r1 := riemann_mono _ G C W t₀ N hC m1 (fun t => hg0 _) (fun t => hgG _) h1 h2 h3 h4
  have r2 := riemann_mono _ G C W t₀ N hC m2 (fun t => by linarith [hgp (max t p)])
    (fun t => by linarith [hg0 (max t p), hgG p]) h1 h2 h3 h4
  have hI : ∫ t in (-W)..W, g t =
      (∫ t in (-W)..W, g (min t p)) - ∫ t in (-W)..W, (g p - g (max t p)) := by
    rw [← intervalIntegral.integral_sub m1.intervalIntegrable m2.intervalIntegrable]
    exact intervalIntegral.integral_congr fun t _ => hsplit t
  have hS : ∑ m ∈ range (N + 1), g (t₀ + m * C) =
      ∑ m ∈ range (N + 1), g (min (t₀ + m * C) p) -
        ∑ m ∈ range (N + 1), (g p - g (max (t₀ + m * C) p)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun m _ => hsplit _
  have hCG : 0 ≤ C * G := mul_nonneg hC.le hG0
  rw [hI, hS, abs_le]
  constructor <;> nlinarith [r1.1, r1.2, r2.1, r2.2]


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

/-- `ε_n ≤ 4nC/W` (PDF p. 52). -/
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

lemma S_cons (a b : ℤ) (k : ℕ) (t : ℤ) (v : Fin (k + 1) → ℤ) :
    S a b (k + 1) (Fin.cons t v) = (-b) ^ (k + 1) * t + a * S a b k v := by
  unfold S
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  · simp [coef]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coef, Fin.val_succ]
    rw [Nat.succ_sub_succ, pow_succ]; ring

lemma box_sum_succ (W k : ℕ) (f : (Fin (k + 2) → ℤ) → ℝ) :
    ∑ w ∈ box W (k + 1), f w =
      ∑ t ∈ Finset.Icc (-(W : ℤ)) W, ∑ v ∈ box W k, f (Fin.cons t v) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun w => (w 0, Fin.tail w)) (fun p => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [box, Fintype.mem_piFinset, Finset.mem_product, Fin.tail] at hw ⊢
    exact ⟨hw 0, fun i => hw _⟩
  · intro p hp
    simp only [box, Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro w _; exact Fin.cons_self_tail w
  · intro p _; simp
  · intro w _; rw [Fin.cons_self_tail]

/-- `q_{k+1}(z) = (2W+1)⁻¹ ∑_{t ∈ [−W,W], a ∣ z − (−b)^{k+1}t} q_k((z − (−b)^{k+1}t)/a)`. -/
lemma pmf_succ (a b : ℤ) (W k : ℕ) (ha : a ≠ 0) (z : ℤ) :
    pmf a b W (k + 1) z = (∑ t ∈ Icc (-(W : ℤ)) W,
      if a ∣ z - (-b) ^ (k + 1) * t then pmf a b W k ((z - (-b) ^ (k + 1) * t) / a) else 0) /
        (2 * W + 1) := by
  have key : ∀ t, (∑ v ∈ box W k, if S a b (k + 1) (Fin.cons t v) = z then (1 : ℝ) else 0) =
      if a ∣ z - (-b) ^ (k + 1) * t then
        ((((box W k).filter (fun v => S a b k v = (z - (-b) ^ (k + 1) * t) / a)).card : ℕ) : ℝ)
      else 0 := by
    intro t
    simp only [S_cons]
    split_ifs with hd
    · obtain ⟨s, hs⟩ := hd
      have hq : (z - (-b) ^ (k + 1) * t) / a = s := by rw [hs, Int.mul_ediv_cancel_left _ ha]
      rw [hq, Finset.card_filter, Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      have e : ((-b) ^ (k + 1) * t + a * S a b k v = z) ↔ (S a b k v = s) := by
        constructor
        · intro h; apply mul_left_cancel₀ ha; linarith
        · intro h; rw [h]; linarith
      by_cases h : S a b k v = s
      · rw [ite_eq_left (e.2 h), ite_eq_left h]; simp
      · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h]; simp
    · refine sum_eq_zero fun v _ => ?_
      rw [ite_eq_right]
      intro h; exact hd ⟨S a b k v, by linarith⟩
  unfold pmf
  have hL : ((((box W (k + 1)).filter (fun w => S a b (k + 1) w = z)).card : ℕ) : ℝ) =
      ∑ t ∈ Icc (-(W : ℤ)) W, ∑ v ∈ box W k,
        if S a b (k + 1) (Fin.cons t v) = z then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum,
      box_sum_succ W k (fun w => (((if S a b (k + 1) w = z then 1 else 0 : ℕ)) : ℝ))]
    push_cast; rfl
  rw [hL, sum_div, sum_div, pow_succ (2 * (W : ℝ) + 1) (k + 1)]
  refine sum_congr rfl fun t _ => ?_
  rw [key t]
  split_ifs
  · rw [div_div]
  · simp

lemma Ef_eq (a b : ℤ) (W n : ℕ) (f : ℤ → ℝ) :
    (∑ w ∈ box W n, f (S a b n w)) / ((2 * W + 1 : ℝ) ^ (n + 1)) =
      ∑ z ∈ Icc (-(Rk a b W n : ℤ)) (Rk a b W n), pmf a b W n z * f z := by
  have hmaps : ∀ w ∈ box W n, S a b n w ∈ Finset.Icc (-(Rk a b W n : ℤ)) (Rk a b W n) :=
    fun w hw => Finset.mem_Icc.2 (abs_le.1 (S_abs_le a b W n w hw))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  have h : ∀ w ∈ (box W n).filter (fun w => S a b n w = z), f (S a b n w) = f z :=
    fun w hw => by rw [(Finset.mem_filter.1 hw).2]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, pmf]; ring

/-- The numerics of one induction step of "Second" (PDF p. 52). -/
lemma step_numeric (W C P M Gb ε Gs Es I : ℝ) (hC : 1 ≤ C) (hWC : 4 * C ≤ W) (hP : 0 < P)
    (_hM0 : 0 ≤ M) (hM : M * C ≤ 2 * W + C) (hε : 0 ≤ ε) (hGb : Gb = 1 / (2 * W * P))
    (hGs0 : 0 ≤ Gs) (hGs : Gs ≤ M * Gb) (hEs : |Es| ≤ M * (ε / (W * P)))
    (hR : |I - C * Gs| ≤ 5 * C * Gb) :
    |(Gs + Es) / (2 * W + 1) - 1 / (2 * W * C) * I| ≤
      ((1 + C / (2 * W)) * ε + 2 * C / W) / (W * (P * C)) := by
  have hW : 0 < W := by linarith
  have hC0 : 0 < C := by linarith
  have hY : 0 < W * (P * C) := by positivity
  have e : (Gs + Es) / (2 * W + 1) - 1 / (2 * W * C) * I =
      -(Gs / (2 * W * (2 * W + 1))) + (C * Gs - I) / (2 * W * C) + Es / (2 * W + 1) := by
    field_simp; ring
  rw [e]
  have t1 : Gs / (2 * W * (2 * W + 1)) ≤ (3 / (8 * W)) / (W * (P * C)) := by
    rw [div_le_div_iff₀ (by positivity) hY]
    have h1 : Gs * (W * (P * C)) ≤ M * C / 2 := by
      rw [hGb] at hGs
      calc Gs * (W * (P * C)) ≤ M * (1 / (2 * W * P)) * (W * (P * C)) :=
            mul_le_mul_of_nonneg_right hGs hY.le
        _ = M * C / 2 := by field_simp
    have h2 : 3 / (8 * W) * (2 * W * (2 * W + 1)) = 3 * (2 * W + 1) / 4 := by field_simp; ring
    rw [h2]; nlinarith
  have t2 : |C * Gs - I| / (2 * W * C) ≤ (5 * C / (4 * W)) / (W * (P * C)) := by
    rw [abs_sub_comm] at hR
    calc |C * Gs - I| / (2 * W * C) ≤ 5 * C * Gb / (2 * W * C) :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = (5 * C / (4 * W)) / (W * (P * C)) := by rw [hGb]; field_simp; ring
  have t3 : |Es| / (2 * W + 1) ≤ ((1 + C / (2 * W)) * ε) / (W * (P * C)) := by
    rw [div_le_div_iff₀ (by positivity) hY]
    have h1 : |Es| * (W * (P * C)) ≤ M * C * ε := by
      calc |Es| * (W * (P * C)) ≤ M * (ε / (W * P)) * (W * (P * C)) :=
            mul_le_mul_of_nonneg_right hEs hY.le
        _ = M * C * ε := by field_simp
    have h2 : M * C * ε ≤ (2 * W + C) * ε := mul_le_mul_of_nonneg_right hM hε
    have h3 : (2 * W + C) * ε ≤ (1 + C / (2 * W)) * ε * (2 * W + 1) := by
      have : (1 + C / (2 * W)) * ε * (2 * W + 1) = (2 * W + C) * ε * ((2 * W + 1) / (2 * W)) := by
        field_simp
      rw [this]
      apply le_mul_of_one_le_right (by positivity)
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hsum : 3 / (8 * W) + 5 * C / (4 * W) ≤ 2 * C / W := by
    have : 2 * C / W - (3 / (8 * W) + 5 * C / (4 * W)) = (6 * C - 3) / (8 * W) := by
      field_simp; ring
    have h0 : 0 ≤ (6 * C - 3) / (8 * W) := div_nonneg (by linarith) (by positivity)
    linarith
  have a1 := abs_add_le (-(Gs / (2 * W * (2 * W + 1))) + (C * Gs - I) / (2 * W * C))
    (Es / (2 * W + 1))
  have a2 := abs_add_le (-(Gs / (2 * W * (2 * W + 1)))) ((C * Gs - I) / (2 * W * C))
  have b1 : |-(Gs / (2 * W * (2 * W + 1)))| = Gs / (2 * W * (2 * W + 1)) := by
    rw [abs_neg]; exact abs_of_nonneg (div_nonneg hGs0 (by positivity))
  have b2 : |(C * Gs - I) / (2 * W * C)| = |C * Gs - I| / (2 * W * C) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * W * C)]
  have b3 : |Es / (2 * W + 1)| = |Es| / (2 * W + 1) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * W + 1)]
  have c : (3 / (8 * W)) / (W * (P * C)) + (5 * C / (4 * W)) / (W * (P * C)) +
      ((1 + C / (2 * W)) * ε) / (W * (P * C)) ≤
        ((1 + C / (2 * W)) * ε + 2 * C / W) / (W * (P * C)) := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hY.le
    linarith
  linarith

/-- The induction of "Second" (PDF pp. 51–52). -/
lemma pmf_dens_err (a b : ℤ) (W : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (_hba : |b| ≤ |a|)
    (hab : IsCoprime a b) (hW : 4 * |a| ≤ W) (k : ℕ) (z : ℤ) :
    |pmf a b W k z - dens a b W k z| ≤ eps |(a : ℝ)| W k / (W * |(a : ℝ)| ^ k) := by
  have hA : (0 : ℝ) < |(a : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 ha)
  have hA1 : (1 : ℝ) ≤ |(a : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have hWa : 4 * |(a : ℝ)| ≤ W := by rw [← Int.cast_abs]; exact_mod_cast hW
  have hW0 : (0 : ℝ) < W := by linarith
  have heps : ∀ j, 0 ≤ eps |(a : ℝ)| W j := by
    intro j; induction j with
    | zero => simp only [eps]; positivity
    | succ j ih =>
      simp only [eps]
      exact add_nonneg (mul_nonneg (by positivity) ih) (by positivity)
  induction k generalizing z with
  | zero =>
    rw [pmf_zero]; simp only [dens, eps, pow_zero, mul_one]
    have hz : |(z : ℝ)| ≤ W ↔ |z| ≤ (W : ℤ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le]
    by_cases h1 : |z| ≤ (W : ℤ)
    · rw [ite_eq_left h1, ite_eq_left (hz.2 h1)]
      have e : 1 / (2 * (W : ℝ) + 1) - 1 / (2 * W) = -(1 / (2 * W * (2 * W + 1))) := by
        field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity), div_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hz.1 h))]
      simp only [sub_self, abs_zero]; positivity
  | succ k ih =>
    have hcop : IsCoprime ((-b) ^ (k + 1)) a := hab.symm.neg_left.pow_left
    have hWA : |a| ≤ (W : ℤ) := by linarith [abs_nonneg a]
    obtain ⟨t₀, M, hM1, h1, h2, h3, h4, hdvd, hsum⟩ := ap_sum a ((-b) ^ (k + 1)) z W ha hcop
      hWA (fun t => pmf a b W k ((z - (-b) ^ (k + 1) * t) / a))
    rw [pmf_succ a b W k ha z, hsum, dens_tform a b W k hb z]
    set C := |(a : ℝ)| with hC
    set cR : ℝ := (((-b) ^ (k + 1) : ℤ) : ℝ) with hcR
    set g : ℝ → ℝ := fun t => dens a b W k ((z - cR * t) / a) with hg
    have hcast : ∀ m < M, ((((z - (-b) ^ (k + 1) * (t₀ + m * |a|)) / a : ℤ)) : ℝ) =
        ((z : ℝ) - cR * ((t₀ : ℝ) + m * C)) / a := by
      intro m hm
      obtain ⟨s, hs⟩ := hdvd m hm
      rw [hs, Int.mul_ediv_cancel_left _ ha]
      have := congrArg (Int.cast : ℤ → ℝ) hs
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_abs]
        at this
      rw [← hcR, ← hC] at this
      rw [eq_div_iff (Int.cast_ne_zero.2 ha)]; linarith
    -- the pieces
    set Gs := ∑ m ∈ range M, g (t₀ + m * C) with hGs
    set Es := ∑ m ∈ range M, (pmf a b W k ((z - (-b) ^ (k + 1) * (t₀ + m * |a|)) / a) -
      g (t₀ + m * C)) with hEs
    have hsplit : ∑ m ∈ range M, pmf a b W k ((z - (-b) ^ (k + 1) * (t₀ + m * |a|)) / a) =
        Gs + Es := by
      rw [hGs, hEs, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
    rw [hsplit]
    have hgb : ∀ t, g t ≤ 1 / (2 * W * C ^ k) := fun t => dens_le_bound a b W k ha _
    have hg0 : ∀ t, 0 ≤ g t := fun t => dens_nonneg a b W k _
    have hGs0 : 0 ≤ Gs := sum_nonneg fun m _ => hg0 _
    have hGsle : Gs ≤ M * (1 / (2 * W * C ^ k)) := by
      calc Gs ≤ ∑ m ∈ range M, 1 / (2 * W * C ^ k) := sum_le_sum fun m _ => hgb _
        _ = M * (1 / (2 * W * C ^ k)) := by rw [sum_const, card_range, nsmul_eq_mul]
    have hEsle : |Es| ≤ M * (eps C W k / (W * C ^ k)) := by
      calc |Es| ≤ ∑ m ∈ range M, |pmf a b W k ((z - (-b) ^ (k + 1) * (t₀ + m * |a|)) / a) -
            g (t₀ + m * C)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range M, eps C W k / (W * C ^ k) := by
            refine sum_le_sum fun m hm => ?_
            have := ih ((z - (-b) ^ (k + 1) * (t₀ + m * |a|)) / a)
            rwa [hcast m (Finset.mem_range.1 hm)] at this
        _ = M * (eps C W k / (W * C ^ k)) := by rw [sum_const, card_range, nsmul_eq_mul]
    -- reals versions of the AP facts
    have hAC : ((|a| : ℤ) : ℝ) = C := by rw [hC, Int.cast_abs]
    have r1 : -(W : ℝ) ≤ t₀ := by exact_mod_cast h1
    have r2 : (t₀ : ℝ) ≤ -W + C := by
      have : (t₀ : ℝ) < -W + ((|a| : ℤ) : ℝ) := by exact_mod_cast h2
      rw [hAC] at this; linarith
    have r3 : (W : ℝ) - C ≤ t₀ + ((M : ℝ) - 1) * C := by
      have : ((W : ℤ) : ℝ) - ((|a| : ℤ) : ℝ) < ((t₀ + (M - 1) * |a| : ℤ) : ℝ) := by
        exact_mod_cast h3
      push_cast at this; rw [← Int.cast_abs, hAC] at this; linarith
    have r4 : (t₀ : ℝ) + ((M : ℝ) - 1) * C ≤ W := by
      have : ((t₀ + (M - 1) * |a| : ℤ) : ℝ) ≤ ((W : ℤ) : ℝ) := by exact_mod_cast h4
      push_cast at this; rw [← Int.cast_abs, hAC] at this; linarith
    have hMC : (M : ℝ) * C ≤ 2 * W + C := by nlinarith
    -- unimodality of `g` around `p = z / cR`
    have hcR0 : cR ≠ 0 := by rw [hcR]; exact_mod_cast pow_ne_zero _ (neg_ne_zero.2 hb)
    set p := (z : ℝ) / cR with hp
    have hgabs : ∀ t, g t = dens a b W k (|cR| * |t - p| / C) := by
      intro t
      have e : cR * (t - p) = -((z : ℝ) - cR * t) := by rw [hp]; field_simp; ring
      simp only [hg]
      rw [← abs_mul, e, abs_neg, ← dens_abs a b W k ((↑z - cR * t) / ↑a), abs_div, ← hC]
    have hmono : MonotoneOn g (Iic p) := by
      intro s hs t ht hst
      rw [hgabs, hgabs]
      apply dens_le_of_abs_le a b W k ha
      rw [Set.mem_Iic] at hs ht
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.le),
        abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.le),
        abs_of_nonpos (by linarith : t - p ≤ 0), abs_of_nonpos (by linarith : s - p ≤ 0)]
      apply div_le_div_of_nonneg_right _ hA.le
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hanti : AntitoneOn g (Ici p) := by
      intro s hs t ht hst
      rw [hgabs, hgabs]
      apply dens_le_of_abs_le a b W k ha
      rw [Set.mem_Ici] at hs ht
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.le),
        abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.le),
        abs_of_nonneg (by linarith : 0 ≤ t - p), abs_of_nonneg (by linarith : 0 ≤ s - p)]
      apply div_le_div_of_nonneg_right _ hA.le
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hR := riemann_unimodal g (1 / (2 * W * C ^ k)) C W t₀ p M hA hM1 hg0 hgb hmono hanti
      r1 r2 r3 r4
    have hstep := step_numeric W C (C ^ k) M (1 / (2 * W * C ^ k)) (eps C W k) Gs Es
      (∫ t in (-(W : ℝ))..W, g t) hA1 hWa (by positivity) (Nat.cast_nonneg M) hMC (heps k) rfl
      hGs0 hGsle hEsle hR
    simp only [eps]
    rw [pow_succ]
    exact hstep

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


/-- Layer-cake identity (Abel summation) for an even weight (PDF p. 52). -/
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

/-- Summation by parts (PDF p. 52). -/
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

/-- `(2R_n + 1)·4n/(W²C^{n−1}) ≤ 9n(n+1)C/W` (PDF p. 52). -/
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
    LinearFormEquidist n a b W₀ := by
  unfold LinearFormEquidist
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

/-- Reversing `i ↔ n − i` swaps `(a, −b)` with `(−b, a)` (PDF p. 51). -/
theorem body_symm (n : ℕ) (a b : ℤ) (W₀ : ℕ) (h : LinearFormEquidist n (-b) (-a) W₀) :
    LinearFormEquidist n a b W₀ := by
  have hC : max |-b| |-a| = max |a| |b| := by rw [abs_neg, abs_neg, max_comm]
  have hR : W₀ * ∑ i ∈ range (n + 1), (|-b| ^ i * |-a| ^ (n - i)).toNat =
      W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat := by
    rw [abs_neg, abs_neg]; congr 1
    rw [← Finset.sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi', mul_comm]
  have hcoef : ∀ i : Fin (n + 1), (-b) ^ (i : ℕ) * (-(-a)) ^ (n - (i : ℕ)) =
      a ^ ((Fin.rev i : Fin (n + 1)) : ℕ) * (-b) ^ (n - ((Fin.rev i : Fin (n + 1)) : ℕ)) := by
    intro i
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
    rw [Fin.val_rev, neg_neg, show n + 1 - ((i : ℕ) + 1) = n - i by omega,
      Nat.sub_sub_self hi, mul_comm]
  have hsumZ : ∀ w : Fin (n + 1) → ℤ, ∑ i, w i * ((-b) ^ (i : ℕ) * (-(-a)) ^ (n - (i : ℕ))) =
      ∑ i, w (Fin.rev i) * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))) := by
    intro w
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by
      rw [Fin.revPerm_apply, Fin.rev_rev, hcoef]
  have hsumR : ∀ u : Fin (n + 1) → ℝ,
      ∑ i, u i * (((-b) ^ (i : ℕ) * (-(-a)) ^ (n - (i : ℕ)) : ℤ) : ℝ) =
        ∑ i, u (Fin.rev i) * ((a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ)) : ℤ) : ℝ) := by
    intro u
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by
      rw [Fin.revPerm_apply, Fin.rev_rev, hcoef]
  have hE : ∀ f : ℤ → ℝ,
      (∑ w ∈ (Fintype.piFinset fun _ => Finset.Icc (-(W₀ : ℤ)) W₀ :
          Finset (Fin (n + 1) → ℤ)), f (∑ i, w i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) =
        ∑ w ∈ (Fintype.piFinset fun _ => Finset.Icc (-(W₀ : ℤ)) W₀ :
          Finset (Fin (n + 1) → ℤ)), f (∑ i, w i * ((-b) ^ (i : ℕ) * (-(-a)) ^ (n - (i : ℕ)))) := by
    intro f
    refine Finset.sum_nbij' (fun w => w ∘ Fin.rev) (fun w => w ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hw ⊢
      exact fun i => hw _
    · intro w hw
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hw ⊢
      exact fun i => hw _
    · intro w _; funext i; simp
    · intro w _; funext i; simp
    · intro w _
      rw [hsumZ (w ∘ Fin.rev)]
      simp only [Function.comp_apply, Fin.rev_rev]
  have hvol : ∀ s : Set ℝ, volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
        ∑ i, u i * ((a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ)) : ℤ) : ℝ) ∈ s} =
      volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
        ∑ i, u i * (((-b) ^ (i : ℕ) * (-(-a)) ^ (n - (i : ℕ)) : ℤ) : ℝ) ∈ s} := by
    intro s
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ)
      (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
    have hφ : ∀ (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)),
        MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) Fin.revPerm u j = u (Fin.rev j) := by
      intro u j
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => ℝ)
        (Fin.revPerm : Equiv.Perm (Fin (n + 1))) u (Fin.rev j)
      simpa using this
    rw [← hmp.measure_preimage_equiv]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hφ, hsumR u]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by simpa using h1 (Fin.rev i), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 _, h2⟩
  unfold LinearFormEquidist at h ⊢
  obtain ⟨q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  beta_reduce at h1 h8
  intro C coef Rn box Ef
  refine ⟨q, ?_, h2, h3, h4, ?_, h6, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← h1 s hs]
    show (volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
        ∑ i, u i * ((a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ)) : ℤ) : ℝ) ∈ s}).toReal /
          (2 * W₀ : ℝ) ^ (n + 1) = _
    rw [hvol s]
  · intro x hx
    apply h5 x
    rw [hR]; exact hx
  · rw [hC] at h7; exact h7
  · intro f hf
    have := h8 f hf
    rw [hR, hC, ← hE f] at this
    exact this
  · rw [hR, hC] at h9; exact h9
  · rw [hC] at h10; exact h10

end LinearFormSum

/-- `R_n = W₀ ∑ |a|ⁱ|b|^{n−i} ≤ (n + 1) W₀ Cⁿ` with `C = max(|a|, |b|)`. -/
theorem Rn_le_succ_mul_pow (n : ℕ) (a b : ℤ) (W₀ : ℕ) :
    ((W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat : ℕ) : ℝ) ≤
      (n + 1) * W₀ * ((max |a| |b| : ℤ) : ℝ) ^ n := by
  have hterm : ∀ i ∈ range (n + 1),
      (((|a| ^ i * |b| ^ (n - i)).toNat : ℕ) : ℝ) ≤ ((max |a| |b| : ℤ) : ℝ) ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h0 : 0 ≤ |a| ^ i * |b| ^ (n - i) := by positivity
    have hcast : (((|a| ^ i * |b| ^ (n - i)).toNat : ℕ) : ℝ) =
        ((|a| ^ i * |b| ^ (n - i) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hle : |a| ^ i * |b| ^ (n - i) ≤ (max |a| |b|) ^ n := by
      calc |a| ^ i * |b| ^ (n - i) ≤ (max |a| |b|) ^ i * (max |a| |b|) ^ (n - i) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [hcast]
    exact_mod_cast hle
  rw [Nat.cast_mul, Nat.cast_sum]
  calc (W₀ : ℝ) * ∑ i ∈ range (n + 1), (((|a| ^ i * |b| ^ (n - i)).toNat : ℕ) : ℝ)
      ≤ W₀ * ∑ _i ∈ range (n + 1), ((max |a| |b| : ℤ) : ℝ) ^ n := by
        gcongr with i hi; exact hterm i hi
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **P2.4** For `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`, `w ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`:
`R_n ≤ (n + 1) W₀ Cⁿ`; the density `q̃_n` of the continuous analogue is continuous, even,
nonincreasing on `[0,∞)`, supported on `[−R_n, R_n]`, bounded by `q̃_n(0) ≤ (2W₀Cⁿ)⁻¹`, and the
layer-cake comparison holds with `Δq̃_n(R) = q̃_n(R) − q̃_n(R+1)`. -/
theorem prop_2_4 (n : ℕ) (a b : ℤ) (W₀ : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Int.gcd a b = 1) (hW : 4 * n * max |a| |b| ≤ W₀) :
    let C : ℤ := max |a| |b|
    let coef : Fin (n + 1) → ℤ := fun i => a ^ (i : ℕ) * (-b) ^ (n - i)
    let Rn : ℕ := W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat
    let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Icc (-(W₀ : ℤ)) W₀
    let Ef : (ℤ → ℝ) → ℝ := fun f =>
      (∑ w ∈ box, f (∑ i, w i * coef i)) / ((2 * W₀ + 1 : ℝ) ^ (n + 1))
    (Rn : ℝ) ≤ (n + 1) * W₀ * (C : ℝ) ^ n ∧ ∃ q : ℝ → ℝ,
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
  refine ⟨Rn_le_succ_mul_pow n a b W₀, ?_⟩
  show LinearFormEquidist n a b W₀
  rcases le_total |b| |a| with h | h
  · exact LinearFormSum.core n a b W₀ hn ha hb hab hW h
  · refine LinearFormSum.body_symm n a b W₀ (LinearFormSum.core n (-b) (-a) W₀ hn (neg_ne_zero.2 hb)
      (neg_ne_zero.2 ha) ?_ ?_ (by simpa using h))
    · rw [Int.gcd_neg, Int.neg_gcd, Int.gcd_comm, hab]
    · simpa [abs_neg, max_comm] using hW

end IntegerFactorization
