import IntegerFactorization.Sec6.DescentTreeValues
import IntegerFactorization.Sec3.LatticeBox
import IntegerFactorization.Elementary

/-!
# Lemma 3.6(2): the exact rejection sampler for `Unif(Λ_{q,r_q} ∩ B_q)` (PDF pp. 24–25)

Lemma 3.6(2) (PDF p. 24): "an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` with
per-proposal acceptance probability `≥ 1/825`". Its proof (PDF p. 25): "Apply Proposition
2.3(1) to the basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` to obtain a reduced basis `(v₁, v₂)` … For
`E₁ < e ≤ E_q`, every `(a′, b′) = x₁v₁ + x₂v₂ ∈ Λ_{q,r_q} ∩ (e⁻¹B_q)` obeys `|x_i| ≤ 2E_q/(e‖v_i‖₂)`
by Proposition 2.3(1) … Finally, putting `K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1`, every point of
`Λ_{q,r_q} ∩ B_q` has `|x_i| ≤ K_i`, and `∏_{i=1}^2 (2K_i + 1) ≤ 25E_q²/q ≤ 825|Λ_{q,r_q} ∩ B_q|`.
Drawing `(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])` and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the
exact rejection sampler."

These facts are proved here for the sampler of `Sec6/DescentTreeComp.lean` (`kC`, `boxSetupC`,
`boxPtC`, `boxPropC`, `boxDrawC`), whose coordinate draws are the §2.1 capped uniform primitive.

* `out_kC`: `kC` computes `K = ⌊√⌊4E²/‖v‖²⌋⌋ = ⌊2E/‖v‖⌋` (`kVal`).
* `redBasis_lg`: `(v₁, v₂) = lagrangeGauss((q,0), (r_q,1))` is a reduced basis of `Λ_{q,r_q}`
  (Proposition 2.3(1)).
* `coord_le_K`: "every point of `Λ_{q,r_q} ∩ B_q` has `|x_i| ≤ K_i`" (Proposition 2.3(1):
  `x_i²‖v_i‖² ≤ 2‖x₁v₁ + x₂v₂‖²`, and `‖a‖² ≤ (17/16)E_q²` on `B_q`).
* `prodK_le`: "`∏(2K_i + 1) ≤ 25E_q²/q ≤ 825|Λ_{q,r_q} ∩ B_q|`" (for `K_i ≥ 2`; `‖v₁‖‖v₂‖ ≥ q`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- `K = ⌊√⌊4E²/‖v‖²⌋⌋`, the value `kC` computes (`= ⌊2E/‖v‖₂⌋`). -/
def kVal (E : ℤ) (v : ℤ × ℤ) : ℤ := (Nat.sqrt ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat) : ℤ)

theorem kVal_nonneg (E : ℤ) (v : ℤ × ℤ) : 0 ≤ kVal E v := Int.natCast_nonneg _

/-- The proposal's point `x₁v₁ + x₂v₂` for the draws `u_i` (`x_i = u_i − K_i`). -/
def boxPt (bd : DescCtx.BoxData) (u₁ u₂ : ℕ) : ℤ × ℤ :=
  (((u₁ : ℤ) - bd.2.1) * bd.1.1.1 + ((u₂ : ℤ) - bd.2.2) * bd.1.2.1,
    ((u₁ : ℤ) - bd.2.1) * bd.1.1.2 + ((u₂ : ℤ) - bd.2.2) * bd.1.2.2)

/-- The acceptance test of `boxPtC`, `a ∈ B_q`. -/
def boxTest (E : ℤ) (w : ℤ × ℤ) : Prop := 3 * E ≤ 4 * w.1 ∧ w.1 ≤ E ∧ E ≤ 8 * w.2 ∧ 4 * w.2 ≤ E

instance (E : ℤ) (w : ℤ × ℤ) : Decidable (boxTest E w) := by unfold boxTest; infer_instance

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- `kC` computes `kVal`. -/
theorem out_kC (E : ℤ) (v : ℤ × ℤ) (ω : ℕ → Bool) : (kC prim E v).out ω = some (kVal E v) := by
  simp only [kC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_divC,
    prim.out_fsqrtC]
  rfl

/-- The sampler's setup computes `(v, (kVal E v₁, kVal E v₂))`. -/
theorem out_boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) (ω : ℕ → Bool) :
    (boxSetupC prim v E).out ω = some (v, (kVal E v.1, kVal E v.2)) := by
  simp only [boxSetupC, Comp.out_bind, out_kC, Option.bind_some]
  rfl

/-- `boxPtC` returns the point if it passes the test, `some none` otherwise. -/
theorem out_boxPtC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) (ω : ℕ → Bool) :
    (X.boxPtC prim E bd u₁ u₂).out ω =
      some (if boxTest E (boxPt bd u₁ u₂) then some (some (boxPt bd u₁ u₂)) else some none) := by
  rfl

end DescCtx

/-- `w ∈ B_q` is the test of `boxPtC` (Definition 2.7(4), PDF p. 11). -/
theorem mem_Bq_iff (P : Params) (q : ℕ) (w : ℤ × ℤ) :
    w ∈ P.Bq q ↔ boxTest (P.Efun q) w := by
  obtain ⟨a, b⟩ := w
  simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, boxTest, Int.ceil_le, Int.le_floor]
  have e1 : ((3 : ℚ) * P.Efun q / 4 ≤ (a : ℚ)) ↔ 3 * (P.Efun q : ℤ) ≤ 4 * a := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    constructor <;> intro h
    · have : ((3 * (P.Efun q : ℤ) : ℤ) : ℚ) ≤ ((4 * a : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((3 * (P.Efun q : ℤ) : ℤ) : ℚ) ≤ ((4 * a : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  have e2 : ((P.Efun q : ℚ) / 8 ≤ (b : ℚ)) ↔ (P.Efun q : ℤ) ≤ 8 * b := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 8)]
    constructor <;> intro h
    · have : ((P.Efun q : ℤ) : ℚ) ≤ ((8 * b : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((P.Efun q : ℤ) : ℚ) ≤ ((8 * b : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  have e3 : ((b : ℚ) ≤ (P.Efun q : ℚ) / 4) ↔ 4 * b ≤ (P.Efun q : ℤ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
    constructor <;> intro h
    · have : ((4 * b : ℤ) : ℚ) ≤ ((P.Efun q : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * b : ℤ) : ℚ) ≤ ((P.Efun q : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  rw [e1, e2, e3]
  tauto

/-- `lagrangeGauss((q, 0), (r_q, 1))` is a reduced basis of `Λ_{q,r_q}` (Proposition 2.3(1), as
in the proof of Lemma 3.6(2), PDF p. 25). -/
theorem redBasis_lg (q rq : ℕ) (hq : 0 < q) :
    RedBasis q rq (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).1
      (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).2 := by
  have hdq : det2 ((q : ℤ), 0) ((rq : ℤ), 1) = q := by simp [det2]
  have hdet : det2 ((q : ℤ), 0) ((rq : ℤ), 1) ≠ 0 := by
    rw [hdq]; exact_mod_cast hq.ne'
  have hlam : ∀ w : ℤ × ℤ, Params.InLam q rq w ↔ InSpan ((q : ℤ), 0) ((rq : ℤ), 1) w := by
    rintro ⟨w1, w2⟩
    constructor
    · intro h
      dsimp only [Params.InLam, InLz] at h
      obtain ⟨k, hk⟩ := h
      unfold InSpan
      refine ⟨k, w2, Prod.ext ?_ ?_⟩ <;> simp <;> linarith
    · rintro ⟨a, b, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      dsimp only [Params.InLam, InLz]
      refine ⟨a, ?_⟩
      rw [h1, h2]; ring
  obtain ⟨hred, hspan, hd⟩ := lagrangeGauss_spec ((q : ℤ), 0) ((rq : ℤ), 1) hdet
  exact ⟨hred, fun w => (hlam w).trans (hspan w).symm, by rw [hd, hdq]⟩

/-- Proposition 2.3(1): `x_i² ‖v_i‖² ≤ 2 ‖x₁v₁ + x₂v₂‖²` for a reduced pair. -/
theorem coord_sq_le {v₁ v₂ : ℤ × ℤ} (h : LGReduced v₁ v₂) (x₁ x₂ : ℤ) :
    x₁ ^ 2 * nsq v₁ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) ∧
      x₂ ^ 2 * nsq v₂ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) := by
  have hb := lagrangeGauss_form_bound (nsq v₁ : ℝ) (nsq v₂) (ip v₁ v₂) x₁ x₂
    (by exact_mod_cast nsq_nonneg v₁) (by exact_mod_cast h.le) (by
      have := h.ip_le
      have : (2 * |(ip v₁ v₂ : ℝ)| : ℝ) ≤ nsq v₁ := by
        rw [← Int.cast_abs]; exact_mod_cast this
      linarith)
  have hb' : x₁ ^ 2 * nsq v₁ + x₂ ^ 2 * nsq v₂ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) := by
    rw [nsq_comb]
    have : ((x₁ ^ 2 * nsq v₁ + x₂ ^ 2 * nsq v₂ : ℤ) : ℝ) ≤
        ((2 * (x₁ ^ 2 * nsq v₁ + 2 * x₁ * x₂ * ip v₁ v₂ + x₂ ^ 2 * nsq v₂) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h1 : 0 ≤ x₁ ^ 2 * nsq v₁ := mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  have h2 : 0 ≤ x₂ ^ 2 * nsq v₂ := mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- `x² ‖v‖² ≤ 4E²` gives `|x| ≤ K = kVal E v` (`v ≠ 0`). -/
theorem abs_le_kVal {E x : ℤ} {v : ℤ × ℤ} (hv : v ≠ 0) (h : x ^ 2 * nsq v ≤ 4 * E * E) :
    |x| ≤ kVal E v := by
  have hn : 0 < v.1 * v.1 + v.2 * v.2 := by
    rw [show v.1 * v.1 + v.2 * v.2 = nsq v by unfold nsq; ring]
    exact lt_of_le_of_ne (nsq_nonneg v) (Ne.symm (nsq_eq_zero.not.2 hv))
  have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
  rw [hn'] at h
  have hq : x ^ 2 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
    (Int.le_ediv_iff_mul_le hn).2 h
  unfold kVal
  have hx : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  rw [← hx]
  have : x.natAbs * x.natAbs ≤ (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat := by
    have : ((x.natAbs * x.natAbs : ℕ) : ℤ) ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) := by
      push_cast; rw [abs_mul_abs_self, ← sq]; exact hq
    omega
  exact_mod_cast Nat.le_sqrt.2 this

/-- "Every point of `Λ_{q,r_q} ∩ B_q` has `|x_i| ≤ K_i`" (proof of Lemma 3.6(2), PDF p. 25). -/
theorem coord_le_K {v₁ v₂ : ℤ × ℤ} (h : LGReduced v₁ v₂) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {E x₁ x₂ : ℤ} (hw : boxTest E (x₁ • v₁ + x₂ • v₂)) :
    |x₁| ≤ kVal E v₁ ∧ |x₂| ≤ kVal E v₂ := by
  obtain ⟨h1, h2⟩ := coord_sq_le h x₁ x₂
  set w := x₁ • v₁ + x₂ • v₂
  obtain ⟨ha1, ha2, hb1, hb2⟩ := hw
  have hw16 : 2 * nsq w ≤ 4 * E * E := by
    unfold nsq; nlinarith
  exact ⟨abs_le_kVal hv₁ (by linarith), abs_le_kVal hv₂ (by linarith)⟩

/-- "`∏_{i=1}^2 (2K_i + 1) ≤ 25E_q²/q`" (proof of Lemma 3.6(2), PDF p. 25), for `K_i ≥ 2`:
`K_i² ‖v_i‖² ≤ 4E²` and `‖v₁‖²‖v₂‖² ≥ det² = q²`. -/
theorem prodK_le {v₁ v₂ : ℤ × ℤ} {q : ℕ} (hq : 0 < q) (hdet : det2 v₁ v₂ ^ 2 = (q : ℤ) ^ 2)
    {E : ℤ} (hK₁ : 2 ≤ kVal E v₁) (hK₂ : 2 ≤ kVal E v₂) :
    (2 * kVal E v₁ + 1) * (2 * kVal E v₂ + 1) * q ≤ 25 * E ^ 2 := by
  -- `K² ‖v‖² ≤ 4E²`
  have hK : ∀ v : ℤ × ℤ, 0 < nsq v → kVal E v ^ 2 * nsq v ≤ 4 * E ^ 2 := by
    intro v hv
    have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
    have hs := Nat.sqrt_le' ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat)
    have hs' : kVal E v ^ 2 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) := by
      unfold kVal
      have h0 : 0 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
        Int.ediv_nonneg (by nlinarith [sq_nonneg E]) (by rw [← hn']; exact hv.le)
      have : ((Nat.sqrt ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat) ^ 2 : ℕ) : ℤ) ≤
          (((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat : ℕ) : ℤ) := by exact_mod_cast hs
      push_cast at this; rwa [Int.toNat_of_nonneg h0] at this
    rw [hn'] at hv ⊢
    have := Int.mul_le_of_le_ediv hv hs'
    nlinarith
  have hl := lagrange_identity v₁ v₂
  rw [hdet] at hl
  have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
  have h1 := nsq_nonneg v₁
  have h2 := nsq_nonneg v₂
  have hip := sq_nonneg (ip v₁ v₂)
  have hn₁ : 0 < nsq v₁ := by
    by_contra hc; push Not at hc; nlinarith
  have hn₂ : 0 < nsq v₂ := by
    by_contra hc; push Not at hc; nlinarith
  have hqn : (q : ℤ) ^ 2 ≤ nsq v₁ * nsq v₂ := by linarith
  set K₁ := kVal E v₁
  set K₂ := kVal E v₂
  have a := hK v₁ hn₁
  have b := hK v₂ hn₂
  have s1 : K₁ ^ 2 * K₂ ^ 2 * (q : ℤ) ^ 2 ≤ K₁ ^ 2 * K₂ ^ 2 * (nsq v₁ * nsq v₂) :=
    mul_le_mul_of_nonneg_left hqn (by positivity)
  have s2 : (K₁ ^ 2 * nsq v₁) * (K₂ ^ 2 * nsq v₂) ≤ (4 * E ^ 2) * (4 * E ^ 2) :=
    mul_le_mul a b (by positivity) (by positivity)
  have s3 : (K₁ * K₂ * q) ^ 2 ≤ (4 * E ^ 2) ^ 2 := by nlinarith
  have hk : K₁ * K₂ * q ≤ 4 * E ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 s3
  have s4 : (4 * K₁ + 2) * (4 * K₂ + 2) ≤ (5 * K₁) * (5 * K₂) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hq0 : (0 : ℤ) ≤ q := by positivity
  nlinarith

/-- `K ≥ 2` when `‖v‖² ≤ E²` (`v ≠ 0`). -/
theorem two_le_kVal {E : ℤ} {v : ℤ × ℤ} (hv : 0 < nsq v) (h : nsq v ≤ E ^ 2) : 2 ≤ kVal E v := by
  have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
  rw [hn'] at hv h
  have h4 : 4 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
    (Int.le_ediv_iff_mul_le hv).2 (by nlinarith)
  unfold kVal
  have : 2 * 2 ≤ (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat := by omega
  exact_mod_cast Nat.le_sqrt.2 this

/-- **`∏_{i=1}^2 (2K_i + 1) ≤ 825 |Λ_{q,r_q} ∩ B_q|`** (proof of Lemma 3.6(2), PDF p. 25), for a
non-skewed `(q, r_q)` with `q ∈ (B, Q₀]` prime, `(v₁, v₂)` the reduced basis: `‖v₂‖ ≤ 2√q S_skew ≤
E_q L_N(1/3, −1.49) ≤ E_q` gives `K_i ≥ 2`, then `prodK_le` and `|Λ ∩ B_q| ≥ E_q²/(33q)`. -/
theorem prodK_le_825 {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q rq : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hns : P.NonSkewed q rq) {v₁ v₂ : ℤ × ℤ}
    (hb : RedBasis q rq v₁ v₂) :
    (2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) ≤
      825 * (P.latBox q rq).card := by
  have hq0 : 0 < q := hq.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  have hρ := rho_le_E hP hL hBq hqQ
  have hL13 := L13_neg149_le hL
  have hv2 := hb.nsq_v₂_le hq0 hS1 hns
  have hE0 : (0 : ℝ) ≤ P.Efun q := Nat.cast_nonneg _
  -- `4 q S² = (2√q S)² ≤ E²`
  have hρE : 2 * Real.sqrt (q : ℝ) * P.Sskew ≤ P.Efun q := by
    have : (P.Efun q : ℝ) * L13 P.N (-1.49) ≤ P.Efun q := by
      have := mul_le_mul_of_nonneg_left hL13 hE0; linarith
    linarith
  have hsq : 4 * (q : ℝ) * (P.Sskew : ℝ) ^ 2 ≤ (P.Efun q : ℝ) ^ 2 := by
    have h0 : 0 ≤ 2 * Real.sqrt (q : ℝ) * P.Sskew := by
      have := Real.sqrt_nonneg (q : ℝ); positivity
    have := pow_le_pow_left₀ h0 hρE 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hqR.le] at this
    linarith
  have hv2E : nsq v₂ ≤ ((P.Efun q : ℤ)) ^ 2 := by
    have : (nsq v₂ : ℝ) ≤ ((P.Efun q : ℤ) : ℝ) ^ 2 := by push_cast; linarith
    exact_mod_cast this
  have hdet : det2 v₁ v₂ ≠ 0 := by
    intro h; have := hb.det; rw [h] at this
    have : (q : ℤ) ^ 2 = 0 := by rw [← this]; ring
    have : (q : ℤ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  have hn1 : 0 < nsq v₁ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm (nsq_eq_zero.not.2
    (by rintro rfl; simp [det2] at hdet)))
  have hn2 : 0 < nsq v₂ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm (nsq_eq_zero.not.2
    (by rintro rfl; simp [det2] at hdet)))
  have hK₁ := two_le_kVal hn1 (hb.red.le.trans hv2E)
  have hK₂ := two_le_kVal hn2 hv2E
  have hprod := prodK_le hq0 hb.det hK₁ hK₂
  have hbox := (latBox_two_sided hP hL hq hBq hqQ hns).1
  rw [div_le_iff₀ (by positivity)] at hbox
  have e1 : ((2 * (kVal (P.Efun q) v₁).toNat + 1 : ℕ) : ℤ) = 2 * kVal (P.Efun q) v₁ + 1 := by
    push_cast; rw [Int.toNat_of_nonneg (kVal_nonneg _ _)]
  have e2 : ((2 * (kVal (P.Efun q) v₂).toNat + 1 : ℕ) : ℤ) = 2 * kVal (P.Efun q) v₂ + 1 := by
    push_cast; rw [Int.toNat_of_nonneg (kVal_nonneg _ _)]
  have hprodR : (((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) :
      ℕ) : ℝ) * q ≤ 25 * (P.Efun q : ℝ) ^ 2 := by
    have : ((((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) : ℕ) :
        ℤ) * q : ℤ) ≤ 25 * ((P.Efun q : ℤ)) ^ 2 := by
      push_cast at e1 e2 ⊢; rw [e1, e2]; exact hprod
    exact_mod_cast this
  have : (((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) :
      ℕ) : ℝ) ≤ 825 * (P.latBox q rq).card := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc hqR
    nlinarith
  exact_mod_cast this

/-! ### The proposal's law -/

/-- Exactly one point of a product of ranges satisfies `R`: the double sum of its indicator is
`1`. -/
theorem sum_ind_unique {n₁ n₂ : ℕ} {R : ℕ → ℕ → Prop} [∀ a b, Decidable (R a b)] {a b : ℕ}
    (ha : a < n₁) (hb : b < n₂) (hR : R a b) (huniq : ∀ a' b', R a' b' → a' = a ∧ b' = b) :
    ∑ u₁ ∈ Finset.range n₁, ∑ u₂ ∈ Finset.range n₂, (if R u₁ u₂ then (1 : ℝ≥0∞) else 0) = 1 := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [hR]
  · intro b' _ hb'; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq a b' h).2 hb'
  · intro h; exact absurd (Finset.mem_range.2 hb) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp only [ite_eq_right_iff]; intro h; exact absurd (huniq a' b' h).1 ha'
  · intro h; exact absurd (Finset.mem_range.2 ha) h

/-- Coordinates in a basis with `det ≠ 0` are unique. -/
theorem coord_unique {v₁ v₂ : ℤ × ℤ} (hdet : det2 v₁ v₂ ≠ 0) {x₁ x₂ y₁ y₂ : ℤ}
    (h : x₁ • v₁ + x₂ • v₂ = y₁ • v₁ + y₂ • v₂) : x₁ = y₁ ∧ x₂ = y₂ := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  unfold det2 at hdet
  have e1 : (x₁ - y₁) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by
    linear_combination v₂.2 * h1 - v₂.1 * h2
  have e2 : (x₂ - y₂) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by
    linear_combination v₁.1 * h2 - v₁.2 * h1
  rcases mul_eq_zero.1 e1 with h | h
  · rcases mul_eq_zero.1 e2 with h' | h'
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h' hdet
  · exact absurd h hdet

theorem boxPt_eq (v₁ v₂ : ℤ × ℤ) (K₁ K₂ : ℤ) (u₁ u₂ : ℕ) :
    boxPt ((v₁, v₂), (K₁, K₂)) u₁ u₂ = ((u₁ : ℤ) - K₁) • v₁ + ((u₂ : ℤ) - K₂) • v₂ := by
  simp [boxPt, Prod.ext_iff]

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- The proposal's result for the draws `u₁, u₂`. -/
def boxRes (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) : Option (Option (ℤ × ℤ)) :=
  if boxTest E (boxPt bd u₁ u₂) then some (some (boxPt bd u₁ u₂)) else some none

open Classical in
/-- The law of one proposal: average over the two capped coordinate draws (each `none` with
probability `f_i`, else uniform on `{0, …, 2K_i}`). -/
theorem outProb_boxPropC [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData)
    (Q : Option (Option (ℤ × ℤ)) → Prop) :
    (X.boxPropC prim E bd).outProb Q =
      (if Q none then 1 else 0) *
          failProb (prim.uniform (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1 +
        ∑ u₁ ∈ Finset.range (2 * bd.2.1.toNat + 1),
          ((if Q none then 1 else 0) *
              failProb (prim.uniform (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 +
            ∑ u₂ ∈ Finset.range (2 * bd.2.2.toNat + 1),
              (if Q (boxRes E bd u₁ u₂) then 1 else 0) *
                ((1 - failProb (prim.uniform (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1) /
                  (2 * bd.2.2.toNat + 1 : ℕ))) *
          ((1 - failProb (prim.uniform (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1) /
            (2 * bd.2.1.toNat + 1 : ℕ)) := by
  unfold boxPropC
  rw [prim.outProb_drawU_bind _ _ (by omega) hT (fun o => by
    rcases o with _ | u₁
    · exact Comp.meas_pure _
    · exact Comp.meas_bind (prim.meas_drawU _ _) fun o₂ => by
        rcases o₂ with _ | u₂
        · exact Comp.meas_pure _
        · exact (X.ok_boxPtC prim _ _ _ _).1) Q]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  congr 1
  rw [prim.outProb_drawU_bind _ _ (by omega) hT (fun o => by
    rcases o with _ | u₂
    · exact Comp.meas_pure _
    · exact (X.ok_boxPtC prim _ _ _ _).1) Q]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [Comp.outProb_of_out (X.out_boxPtC prim E bd u₁ u₂)]
  rfl

/-- `R u₁ u₂`: the proposal from the draws `u₁, u₂` accepts `w`. -/
theorem boxRes_eq_iff (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) (w : ℤ × ℤ) :
    boxRes E bd u₁ u₂ = some (some w) ↔ boxTest E (boxPt bd u₁ u₂) ∧ boxPt bd u₁ u₂ = w := by
  unfold boxRes
  split_ifs with h <;> simp [h]

open Classical in
/-- Exactly one pair of draws accepts each point of `Λ_{q,r_q} ∩ B_q` (its coordinates, by
`|x_i| ≤ K_i`), and no pair accepts a point outside it. -/
theorem sum_boxRes_eq {q rq : ℕ} (hq : 0 < q) {E : ℤ} (hE : E = (X.C.P.Efun q : ℤ))
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    ∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w) then
          (1 : ℝ≥0∞) else 0) = if w ∈ X.C.P.latBox q rq then 1 else 0 := by
  have hdet : det2 v₁ v₂ ≠ 0 := by
    intro h; have := hb.det; rw [h] at this
    have : (q : ℤ) ^ 2 = 0 := by rw [← this]; ring
    have : (q : ℤ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  have hv₁ : v₁ ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hv₂ : v₂ ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hspan : ∀ x₁ x₂ : ℤ, Params.InLam q rq (x₁ • v₁ + x₂ • v₂) := fun x₁ x₂ =>
    (hb.span _).2 ⟨x₁, x₂, rfl⟩
  set K₁ := kVal E v₁
  set K₂ := kVal E v₂
  have hK₁ := kVal_nonneg E v₁
  have hK₂ := kVal_nonneg E v₂
  split_ifs with hw
  · obtain ⟨hwB, hwL⟩ := Finset.mem_filter.1 hw
    obtain ⟨x₁, x₂, hx⟩ := (hb.span w).1 hwL
    have htest : boxTest E w := by rw [hE]; exact (mem_Bq_iff _ _ _).1 hwB
    rw [hx] at htest
    obtain ⟨h1, h2⟩ := coord_le_K hb.red hv₁ hv₂ htest
    have hx1 := abs_le.1 h1
    have hx2 := abs_le.1 h2
    refine sum_ind_unique (a := (x₁ + K₁).toNat) (b := (x₂ + K₂).toNat) (by omega) (by omega)
      ?_ ?_
    · rw [boxRes_eq_iff, boxPt_eq, Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      simp only [add_sub_cancel_right]
      exact ⟨by rw [← hx] at htest ⊢; exact htest, hx.symm⟩
    · intro a' b' h
      rw [boxRes_eq_iff, boxPt_eq, hx] at h
      obtain ⟨e1, e2⟩ := coord_unique hdet h.2
      omega
  · refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
    rw [ite_eq_right_iff]
    intro h
    rw [boxRes_eq_iff, boxPt_eq] at h
    exfalso; apply hw
    rw [← h.2]
    refine Finset.mem_filter.2 ⟨?_, hspan _ _⟩
    rw [mem_Bq_iff, ← hE]; exact h.1

/-- `(1 − f)/(2K + 1)`: the probability that a capped draw on `{0, …, 2K}` returns a given
value. -/
noncomputable def cU (K T : ℕ) (hT : 1 ≤ T) : ℝ≥0∞ :=
  (1 - failProb (prim.uniform (2 * K + 1) T (by omega) hT).1) / (2 * K + 1 : ℕ)

/-- The timeout probability `f` of a capped draw on `{0, …, 2K}`. -/
noncomputable def fU (K T : ℕ) (hT : 1 ≤ T) : ℝ≥0∞ :=
  failProb (prim.uniform (2 * K + 1) T (by omega) hT).1

open Classical in
/-- **The proposal is uniform on `Λ_{q,r_q} ∩ B_q`** (Lemma 3.6(2), PDF p. 24: "an exact
rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)`"): every point of `Λ_{q,r_q} ∩ B_q` is
accepted with the same probability `c₂ c₁`, `c_i = (1 − f_i)/(2K_i + 1)`, and nothing else is
accepted. -/
theorem boxPropC_accept [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q)
    {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some (some w)) =
      (if w ∈ X.C.P.latBox q rq then 1 else 0) *
        (cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT) := by
  rw [X.outProb_boxPropC prim hT]
  simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
  rw [← X.sum_boxRes_eq hq hE hb w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [mul_assoc]
  congr 1
  split_ifs <;> rfl

/-- The accepting pairs of draws are in bijection with `Λ_{q,r_q} ∩ B_q` (by `x ↦ x₁v₁ + x₂v₂`):
their number is `|Λ_{q,r_q} ∩ B_q|`. -/
theorem card_accept {q rq : ℕ} (hq : 0 < q) {E : ℤ} (hE : E = (X.C.P.Efun q : ℤ))
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    ((Finset.range (2 * (kVal E v₁).toNat + 1) ×ˢ Finset.range (2 * (kVal E v₂).toNat + 1)).filter
      (fun u => boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u.1 u.2))).card =
      (X.C.P.latBox q rq).card := by
  classical
  have h := Finset.sum_congr rfl fun w (_ : w ∈ X.C.P.latBox q rq) =>
    X.sum_boxRes_eq hq hE hb w
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ∀ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1), ∑ w ∈ X.C.P.latBox q rq,
        (if boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w) then
          (1 : ℝ≥0∞) else 0) =
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then 1 else 0) := by
    intro u₁ _
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    by_cases ht : boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂)
    · rw [ite_eq_left ht, Finset.sum_eq_single (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂)]
      · simp [boxRes, ht]
      · intro w _ hw; simp [boxRes, ht, Ne.symm hw]
      · intro hw; exfalso; apply hw
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [mem_Bq_iff, ← hE]; exact ht
        · rw [boxPt_eq]; exact (hb.span _).2 ⟨_, _, rfl⟩
    · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun w _ => by simp [boxRes, ht]
  have h3 : (∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0)) =
      (X.C.P.latBox q rq).card := by
    rw [← h, Finset.sum_comm (s := X.C.P.latBox q rq)]
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    rw [← h2 u₁ hu₁, Finset.sum_comm (s := X.C.P.latBox q rq)]
  rw [← Finset.sum_product' (f := fun u₁ u₂ =>
    if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0),
    Finset.sum_boole] at h3
  exact_mod_cast h3

/-- `(2K + 1) · c = 1 − f`. -/
theorem n_mul_cU (K T : ℕ) (hT : 1 ≤ T) :
    ((2 * K + 1 : ℕ) : ℝ≥0∞) * cU prim K T hT = 1 - fU prim K T hT := by
  unfold cU fU
  rw [ENNReal.mul_div_cancel (by exact_mod_cast (show 2 * K + 1 ≠ 0 by omega))
    (ENNReal.natCast_ne_top _)]

theorem fU_le (K T : ℕ) (hT : 1 ≤ T) : fU prim K T hT ≤ 2⁻¹ ^ T :=
  (prim.uniform (2 * K + 1) T (by omega) hT).2.2.1.le

/-- `n₁ n₂ c₂ c₁ = (1 − f₂)(1 − f₁) ≤ 1`. -/
theorem nn_mul_cc_le (K₁ K₂ T : ℕ) (hT : 1 ≤ T) :
    (((2 * K₁ + 1) * (2 * K₂ + 1) : ℕ) : ℝ≥0∞) * (cU prim K₂ T hT * cU prim K₁ T hT) ≤ 1 := by
  have e1 := n_mul_cU prim K₁ T hT
  have e2 := n_mul_cU prim K₂ T hT
  calc (((2 * K₁ + 1) * (2 * K₂ + 1) : ℕ) : ℝ≥0∞) * (cU prim K₂ T hT * cU prim K₁ T hT)
      = (((2 * K₂ + 1 : ℕ) : ℝ≥0∞) * cU prim K₂ T hT) *
          (((2 * K₁ + 1 : ℕ) : ℝ≥0∞) * cU prim K₁ T hT) := by push_cast; ring
    _ ≤ 1 * 1 := by rw [e1, e2]; exact mul_le_mul' tsub_le_self tsub_le_self
    _ = 1 := one_mul 1

open Classical in
/-- One proposal times out (an inner coordinate draw timed out) with probability
`≤ f₁ + f₂ ≤ 2 · 2^{−T_el}`. -/
theorem boxPropC_timeout [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData) :
    (X.boxPropC prim E bd).outProb (· = none) ≤ 2 * 2⁻¹ ^ X.C.P.Tel := by
  rw [X.outProb_boxPropC prim hT]
  have hn : ∀ u₁ u₂, (boxRes E bd u₁ u₂ = none) = False := by
    intro u₁ u₂; unfold boxRes; split_ifs <;> simp
  simp only [hn, ite_true, one_mul, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := fU_le prim bd.2.1.toNat X.C.P.Tel hT
  have h2 := fU_le prim bd.2.2.toNat X.C.P.Tel hT
  have hc := n_mul_cU prim bd.2.1.toNat X.C.P.Tel hT
  unfold fU cU at *
  have e : ((2 * bd.2.1.toNat + 1 : ℕ) : ℝ≥0∞) *
      (failProb (prim.uniform (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 *
        ((1 - failProb (prim.uniform (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1) /
          (2 * bd.2.1.toNat + 1 : ℕ))) ≤
      failProb (prim.uniform (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 := by
    rw [mul_left_comm, hc]
    exact mul_le_of_le_one_right' tsub_le_self
  push_cast at e ⊢
  calc _ ≤ 2⁻¹ ^ X.C.P.Tel + 2⁻¹ ^ X.C.P.Tel := add_le_add h1 (e.trans h2)
    _ = 2 * 2⁻¹ ^ X.C.P.Tel := (two_mul _).symm

open Classical in
/-- One proposal is rejected with probability `((2K₁+1)(2K₂+1) − |Λ_{q,r_q} ∩ B_q|) c₂c₁`. -/
theorem boxPropC_reject [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q)
    {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some none) =
      (((2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) -
          (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) *
        (cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT) := by
  rw [X.outProb_boxPropC prim hT]
  simp only [reduceCtorEq, ite_false, zero_mul, zero_add]
  have hcount := X.card_accept hq hE hb
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * (kVal E v₁).toNat + 1) ×ˢ Finset.range (2 * (kVal E v₂).toNat + 1))
    (fun u => boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u.1 u.2))
  rw [Finset.card_product, Finset.card_range, Finset.card_range, hcount] at hsplit
  have hrej : (∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some none then (1 : ℝ≥0∞)
          else 0)) =
      (((2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) -
          (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) := by
    have e : ∀ u₁ u₂, (boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some none) ↔
        ¬ boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) := by
      intro u₁ u₂; unfold boxRes; split_ifs with h <;> simp [h]
    simp only [e]
    rw [← Finset.sum_product' (f := fun u₁ u₂ =>
      if ¬ boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0),
      Finset.sum_boole]
    congr 1
    omega
  rw [← hrej, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [mul_assoc]
  congr 1
  split_ifs <;> rfl

open Classical in
/-- **Per-proposal acceptance `≥ 1/825`** (Lemma 3.6(2), PDF p. 24), in the form the capped loop
uses: given `∏(2K_i + 1) ≤ 825 |Λ_{q,r_q} ∩ B_q|`, a proposal is rejected with probability
`≤ 824/825`. -/
theorem boxPropC_reject_le [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q)
    {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    (h825 : (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) ≤
      825 * (X.C.P.latBox q rq).card) :
    (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some none) ≤
      824 / 825 := by
  rw [X.boxPropC_reject prim hT hq hE hb]
  have hnc := nn_mul_cc_le prim (kVal E v₁).toNat (kVal E v₂).toNat X.C.P.Tel hT
  set n := (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1)
  set c := cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT
  have hcnt : 825 * (n - (X.C.P.latBox q rq).card) ≤ 824 * n := by omega
  have hcnt' : (825 : ℝ≥0∞) * ((n - (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) ≤
      824 * ((n : ℕ) : ℝ≥0∞) := by exact_mod_cast hcnt
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  calc 825 * (((n - (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) * c)
      = (825 * ((n - (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞)) * c := by ring
    _ ≤ (824 * ((n : ℕ) : ℝ≥0∞)) * c := _root_.mul_le_mul_left hcnt' _
    _ = 824 * (((n : ℕ) : ℝ≥0∞) * c) := by ring
    _ ≤ 824 * 1 := _root_.mul_le_mul_right hnc _
    _ = 824 := mul_one _

/-- **The capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` times out with probability
`≤ T_box · 2 · 2^{−T_el} + (824/825)^{T_box}`** ("capped at `⌈10⁴(L̂₁+1)³⌉` proposals; output
`FAIL` if exceeded", Definition 4.5, PDF p. 38; `Comp.capLoop_none_le`). -/
theorem boxDrawC_none_le [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q)
    {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    (h825 : (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) ≤
      825 * (X.C.P.latBox q rq).card) :
    (X.boxDrawC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = none) ≤
      X.C.P.Tbox * (2 * 2⁻¹ ^ X.C.P.Tel) + (824 / 825) ^ X.C.P.Tbox := by
  refine (Comp.capLoop_none_le _ (X.ok_boxPropC prim _ _).1).trans (add_le_add ?_ ?_)
  · exact _root_.mul_le_mul_right (X.boxPropC_timeout prim hT _ _) _
  · exact pow_le_pow_left₀ (by simp) (X.boxPropC_reject_le prim hT hq hE hb h825) _

open Classical in
/-- **The capped draw is uniform on `Λ_{q,r_q} ∩ B_q` given success** (`Comp.capLoop_some`):
every point of `Λ_{q,r_q} ∩ B_q` is returned with the same probability, nothing else is. -/
theorem boxDrawC_some [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q) {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    (X.boxDrawC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some w) =
      (if w ∈ X.C.P.latBox q rq then 1 else 0) *
        ((cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT) *
          ∑ k ∈ Finset.range X.C.P.Tbox,
            (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb
              (· = some none) ^ k) := by
  unfold boxDrawC
  rw [Comp.capLoop_some _ (X.ok_boxPropC prim _ _).1, X.boxPropC_accept prim hT hq hE hb,
    mul_assoc]

/-- `(1 − r) ∑_{k<T} rᵏ ≤ 1`. -/
theorem one_sub_mul_geom_le (r : ℝ≥0∞) (hr : r ≤ 1) :
    ∀ T : ℕ, (1 - r) * ∑ k ∈ Finset.range T, r ^ k ≤ 1
  | 0 => by simp
  | T + 1 => by
    rw [Finset.sum_range_succ', pow_zero, Comp.geom_shift, mul_add, mul_one, mul_left_comm]
    calc r * ((1 - r) * ∑ k ∈ Finset.range T, r ^ k) + (1 - r) ≤ r * 1 + (1 - r) :=
          add_le_add_left (_root_.mul_le_mul_right (one_sub_mul_geom_le r hr T) _) _
      _ = 1 := by rw [mul_one, add_tsub_cancel_of_le hr]

open Classical in
/-- Each point is returned with probability `≤ 1/|Λ_{q,r_q} ∩ B_q|`, the weight of the exact
uniform draw: `|Λ ∩ B_q| c₂c₁ + r ≤ 1` and `(1 − r) ∑_{k<T} rᵏ ≤ 1`. -/
theorem boxDrawC_some_le [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q)
    {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    ((X.C.P.latBox q rq).card : ℝ≥0∞) *
      (X.boxDrawC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some w) ≤ 1 := by
  rw [X.boxDrawC_some prim hT hq hE hb w]
  have hnc := nn_mul_cc_le prim (kVal E v₁).toNat (kVal E v₂).toNat X.C.P.Tel hT
  have hr : (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some none) =
      (((2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) -
        (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) *
        (cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT) :=
    X.boxPropC_reject prim hT hq hE hb
  have hle : (X.C.P.latBox q rq).card ≤
      (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) := by
    rw [← X.card_accept hq hE hb]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  set n := (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1)
  set c := cU prim (kVal E v₂).toNat X.C.P.Tel hT * cU prim (kVal E v₁).toNat X.C.P.Tel hT
  set r := (X.boxPropC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some none)
  -- `|box| c ≤ 1 − r`
  have hsum : ((X.C.P.latBox q rq).card : ℝ≥0∞) * c + r ≤ 1 := by
    rw [hr, ← add_mul]
    have : ((X.C.P.latBox q rq).card : ℝ≥0∞) + ((n - (X.C.P.latBox q rq).card : ℕ) : ℝ≥0∞) =
        ((n : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hle]
    rw [this]; exact hnc
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hsum)
  have hbox : ((X.C.P.latBox q rq).card : ℝ≥0∞) * c ≤ 1 - r :=
    ENNReal.le_sub_of_add_le_right hrt hsum
  have hr1 : r ≤ 1 := prob_le_one
  split_ifs
  · rw [one_mul, ← mul_assoc]
    calc ((X.C.P.latBox q rq).card : ℝ≥0∞) * c * ∑ k ∈ Finset.range X.C.P.Tbox, r ^ k
        ≤ (1 - r) * ∑ k ∈ Finset.range X.C.P.Tbox, r ^ k := _root_.mul_le_mul_left hbox _
      _ ≤ 1 := one_sub_mul_geom_le r hr1 _
  · simp

end DescCtx

end IntegerFactorization
