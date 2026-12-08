module

public import Mathlib.Algebra.GroupWithZero.Action.Prod
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-!
# Proposition 2.3, part (1) and the lattice half of part (2): Lagrange–Gauss reduction

All statements are for integer vectors in `ℤ²`, with squared norms (no square roots). The rest
of Proposition 2.3 — the smooth modular-ratio splitting (the combinatorial half of part (2)) —
is in `Prop23.lean`; this file is named out of step with the `Prop22*`/`Prop23*` siblings and is
scheduled for a later rename.

## Part (1)
* `LGReduced v₁ v₂`: `‖v₁‖ ≤ ‖v₂‖` and `2|⟨v₁,v₂⟩| ≤ ‖v₁‖²`.
* `LGReduced.norm_ge_v2` / `norm_ge_v1`: `v₁` is a shortest nonzero vector and every vector
  outside `ℤv₁` has norm `≥ ‖v₂‖` (so `‖v₁‖ = λ₁`, `‖v₂‖ = λ₂`).
* `LGReduced.det_sq_bounds`: `(3/4)‖v₁‖²‖v₂‖² ≤ det² ≤ ‖v₁‖²‖v₂‖²`.
* `lagrangeGauss`: the reduction algorithm, with proofs that it terminates, returns a reduced
  basis and preserves the lattice.

## Part (2), lattice half
* `shortest_vector_eq_ratio`: if `z v ≡ u (mod N)` with `gcd(u,v) = 1` and `2(u²+v²) ≤ N`, then
  every shortest nonzero vector `(x,y)` of `L_z = {x ≡ z y (mod N)}` with `x > 0` equals `(u,v)`.
* `ratio_injective`: `(u,v) ↦ u v⁻¹ mod N` is injective on coprime pairs with `4uv`-size bounds.
-/

namespace IntegerFactorization

/-! ### Squared norm and inner product on `ℤ²` -/

def nsq (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

def ip (v w : ℤ × ℤ) : ℤ := v.1 * w.1 + v.2 * w.2

def det2 (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

theorem nsq_nonneg (v : ℤ × ℤ) : 0 ≤ nsq v := by unfold nsq; positivity

theorem nsq_eq_zero {v : ℤ × ℤ} : nsq v = 0 ↔ v = 0 := by
  unfold nsq
  constructor
  · intro h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext h1 h2
  · rintro rfl; simp

theorem nsq_comb (x₁ x₂ : ℤ) (v₁ v₂ : ℤ × ℤ) :
    nsq (x₁ • v₁ + x₂ • v₂) = x₁ ^ 2 * nsq v₁ + 2 * x₁ * x₂ * ip v₁ v₂ + x₂ ^ 2 * nsq v₂ := by
  simp only [nsq, ip, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Lagrange (Gram) identity in dimension 2. -/
theorem lagrange_identity (v w : ℤ × ℤ) : det2 v w ^ 2 = nsq v * nsq w - ip v w ^ 2 := by
  simp only [det2, nsq, ip]; ring

/-! ### Part (1) -/

/-- A Lagrange–Gauss reduced pair. -/
structure LGReduced (v₁ v₂ : ℤ × ℤ) : Prop where
  le : nsq v₁ ≤ nsq v₂
  ip_le : 2 * |ip v₁ v₂| ≤ nsq v₁

/-- The key integer inequality behind Prop. 2.3(1): with `a ≤ b`, `2|c| ≤ a` and `x₂ ≠ 0`,
`x₁²a + 2x₁x₂c + x₂²b ≥ b`. -/
theorem quad_ge_b (a b c x₁ x₂ : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 2 * |c| ≤ a)
    (hx₂ : x₂ ≠ 0) : b ≤ x₁ ^ 2 * a + 2 * x₁ * x₂ * c + x₂ ^ 2 * b := by
  -- `2 x₁ x₂ c ≥ -|x₁||x₂| a`
  have hcross : -(|x₁| * |x₂| * a) ≤ 2 * x₁ * x₂ * c := by
    have h1 : |2 * x₁ * x₂ * c| ≤ |x₁| * |x₂| * a := by
      rw [show 2 * x₁ * x₂ * c = (x₁ * x₂) * (2 * c) by ring, abs_mul, abs_mul,
        abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (by rw [← abs_two, ← abs_mul] at *; linarith [abs_mul 2 c])
        (by positivity)
    linarith [neg_abs_le (2 * x₁ * x₂ * c)]
  have hx₁sq : x₁ ^ 2 = |x₁| ^ 2 := (sq_abs x₁).symm
  have hx₂sq : x₂ ^ 2 = |x₂| ^ 2 := (sq_abs x₂).symm
  have hx₂1 : 1 ≤ |x₂| := Int.one_le_abs hx₂
  set p := |x₁|
  set q := |x₂|
  have hp : 0 ≤ p := abs_nonneg _
  rw [hx₁sq, hx₂sq]
  rcases le_or_gt q p with hqp | hpq
  · -- `|x₁| ≥ |x₂| ≥ 1`: `x₁²a - pqa ≥ 0` and `x₂²b ≥ b`.
    have h1 : 0 ≤ p ^ 2 * a - p * q * a := by
      have : 0 ≤ p * (p - q) * a := by
        apply mul_nonneg (mul_nonneg hp (by linarith)) ha
      nlinarith
    have hb : 0 ≤ b := le_trans ha hab
    have h2 : b ≤ q ^ 2 * b := by nlinarith [mul_nonneg (by nlinarith : (0:ℤ) ≤ q ^ 2 - 1) hb]
    linarith
  · -- `|x₂| > |x₁|`: `(pq - p²) a ≤ (pq - p²) b`, and `p² - pq + q² ≥ 1`.
    have h1 : (p * q - p ^ 2) * a ≤ (p * q - p ^ 2) * b :=
      mul_le_mul_of_nonneg_left hab (by nlinarith)
    have h2 : 1 ≤ p ^ 2 - p * q + q ^ 2 := by nlinarith
    have hb : 0 ≤ b := le_trans ha hab
    nlinarith

/-- Every lattice vector with nonzero `v₂`-coordinate has norm at least `‖v₂‖`. -/
theorem LGReduced.norm_ge_v2 {v₁ v₂ : ℤ × ℤ} (h : LGReduced v₁ v₂) (x₁ x₂ : ℤ) (hx₂ : x₂ ≠ 0) :
    nsq v₂ ≤ nsq (x₁ • v₁ + x₂ • v₂) := by
  rw [nsq_comb]
  exact quad_ge_b _ _ _ _ _ (nsq_nonneg _) h.le h.ip_le hx₂

/-- `v₁` is a shortest nonzero vector of the lattice `ℤv₁ + ℤv₂`. -/
theorem LGReduced.norm_ge_v1 {v₁ v₂ : ℤ × ℤ} (h : LGReduced v₁ v₂) (x₁ x₂ : ℤ)
    (hx : (x₁, x₂) ≠ (0, 0)) : nsq v₁ ≤ nsq (x₁ • v₁ + x₂ • v₂) := by
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    have hx₁ : x₁ ≠ 0 := by rintro rfl; exact hx rfl
    simp only [zero_smul, add_zero]
    rw [show nsq (x₁ • v₁) = x₁ ^ 2 * nsq v₁ by simp [nsq]; ring]
    have : 1 ≤ x₁ ^ 2 := by nlinarith [Int.one_le_abs hx₁, sq_abs x₁]
    nlinarith [nsq_nonneg v₁]
  · exact le_trans h.le (h.norm_ge_v2 x₁ x₂ hx₂)

/-- `det(Λ)² ∈ [(3/4)‖v₁‖²‖v₂‖², ‖v₁‖²‖v₂‖²]`. -/
theorem LGReduced.det_sq_bounds {v₁ v₂ : ℤ × ℤ} (h : LGReduced v₁ v₂) :
    3 * (nsq v₁ * nsq v₂) ≤ 4 * det2 v₁ v₂ ^ 2 ∧ det2 v₁ v₂ ^ 2 ≤ nsq v₁ * nsq v₂ := by
  rw [lagrange_identity]
  have h0 := nsq_nonneg v₁
  have hip : 4 * ip v₁ v₂ ^ 2 ≤ nsq v₁ * nsq v₂ := by
    have : (2 * |ip v₁ v₂|) ^ 2 ≤ nsq v₁ ^ 2 := pow_le_pow_left₀ (by positivity) h.ip_le 2
    rw [mul_pow, sq_abs] at this
    nlinarith [h.le]
  constructor
  · linarith
  · nlinarith [sq_nonneg (ip v₁ v₂)]

/-! ### The Lagrange–Gauss algorithm -/

/-- Nearest-integer rounding of `p / q` (`q > 0`): `⌊p/q + 1/2⌋ = ⌊(2p + q) / 2q⌋`. -/
def roundDiv (p q : ℤ) : ℤ := (2 * p + q) / (2 * q)

theorem roundDiv_spec (p q : ℤ) (hq : 0 < q) :
    |2 * (p - roundDiv p q * q)| ≤ q := by
  unfold roundDiv
  have h1 := Int.emod_nonneg (2 * p + q) (by positivity : (2 * q) ≠ 0)
  have h2 := Int.emod_lt_of_pos (2 * p + q) (by positivity : 0 < 2 * q)
  have h3 := Int.emod_add_mul_ediv (2 * p + q) (2 * q)
  rw [abs_le]
  constructor <;> nlinarith

/-- One size-reduction: `w₂ - k w₁` with `k` the rounding of `⟨w₁,w₂⟩/‖w₁‖²`. -/
def sizeReduce (w₁ w₂ : ℤ × ℤ) : ℤ × ℤ := w₂ - roundDiv (ip w₁ w₂) (nsq w₁) • w₁

theorem ip_sizeReduce (w₁ w₂ : ℤ × ℤ) :
    ip w₁ (sizeReduce w₁ w₂) = ip w₁ w₂ - roundDiv (ip w₁ w₂) (nsq w₁) * nsq w₁ := by
  simp only [sizeReduce, ip, nsq, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; ring

theorem sizeReduce_ip_le (w₁ w₂ : ℤ × ℤ) (hw : w₁ ≠ 0) :
    2 * |ip w₁ (sizeReduce w₁ w₂)| ≤ nsq w₁ := by
  have hpos : 0 < nsq w₁ := lt_of_le_of_ne (nsq_nonneg _) (fun h => hw (nsq_eq_zero.1 h.symm))
  rw [ip_sizeReduce]
  have := roundDiv_spec (ip w₁ w₂) (nsq w₁) hpos
  rw [abs_mul, abs_two] at this
  exact this

/-- The Lagrange–Gauss reduction loop. Input: `w₁ ≠ 0`. The measure `nsq w₁` strictly
decreases at every swap. -/
def lagrangeGaussAux (w₁ w₂ : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if _hw : w₁ = 0 then (w₁, w₂)
  else
    if h : nsq w₁ ≤ nsq (sizeReduce w₁ w₂) then (w₁, sizeReduce w₁ w₂)
    else
      if _hw' : sizeReduce w₁ w₂ = 0 then (w₁, sizeReduce w₁ w₂)
      else lagrangeGaussAux (sizeReduce w₁ w₂) w₁
termination_by (nsq w₁).toNat
decreasing_by
  have := nsq_nonneg (sizeReduce w₁ w₂)
  push Not at h
  omega

/-- Result of the reduction: a pair `(v₁, v₂)`. -/
def lagrangeGauss (w₁ w₂ : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if nsq w₁ ≤ nsq w₂ then lagrangeGaussAux w₁ w₂ else lagrangeGaussAux w₂ w₁

/-- The `ℤ`-span of two vectors, as a predicate. -/
def InSpan (w₁ w₂ v : ℤ × ℤ) : Prop := ∃ a b : ℤ, v = a • w₁ + b • w₂

theorem det2_sizeReduce (w₁ w₂ : ℤ × ℤ) : det2 w₁ (sizeReduce w₁ w₂) = det2 w₁ w₂ := by
  simp only [det2, sizeReduce, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; ring

theorem inSpan_sizeReduce (w₁ w₂ v : ℤ × ℤ) :
    InSpan w₁ (sizeReduce w₁ w₂) v ↔ InSpan w₁ w₂ v := by
  set k := roundDiv (ip w₁ w₂) (nsq w₁)
  have hs : sizeReduce w₁ w₂ = w₂ - k • w₁ := rfl
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a - b * k, b, ?_⟩
    rw [hs, smul_sub, sub_smul, mul_smul]; abel
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b * k, b, ?_⟩
    rw [hs, smul_sub, add_smul, mul_smul]; abel

theorem inSpan_swap (w₁ w₂ v : ℤ × ℤ) : InSpan w₂ w₁ v ↔ InSpan w₁ w₂ v := by
  constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨b, a, add_comm _ _⟩

theorem det2_swap (w₁ w₂ : ℤ × ℤ) : det2 w₂ w₁ = - det2 w₁ w₂ := by simp only [det2]; ring

theorem lagrangeGaussAux_spec (n : ℕ) : ∀ (w₁ w₂ : ℤ × ℤ), (nsq w₁).toNat = n → w₁ ≠ 0 →
    det2 w₁ w₂ ≠ 0 →
    LGReduced (lagrangeGaussAux w₁ w₂).1 (lagrangeGaussAux w₁ w₂).2 ∧
      (∀ v, InSpan (lagrangeGaussAux w₁ w₂).1 (lagrangeGaussAux w₁ w₂).2 v ↔ InSpan w₁ w₂ v) ∧
      det2 (lagrangeGaussAux w₁ w₂).1 (lagrangeGaussAux w₁ w₂).2 ^ 2 = det2 w₁ w₂ ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w₁ w₂ hn hw₁ hind
  rw [lagrangeGaussAux.eq_1]
  simp only [hw₁, dite_false]
  split_ifs with h hw'
  · exact ⟨⟨h, sizeReduce_ip_le w₁ w₂ hw₁⟩, inSpan_sizeReduce w₁ w₂,
      by rw [det2_sizeReduce]⟩
  · exfalso; apply hind
    rw [← det2_sizeReduce, hw']; simp [det2]
  · have hdet' : det2 (sizeReduce w₁ w₂) w₁ ≠ 0 := by
      rw [det2_swap, det2_sizeReduce]; exact neg_ne_zero.2 hind
    push Not at h
    have hlt : (nsq (sizeReduce w₁ w₂)).toNat < n := by
      have := nsq_nonneg (sizeReduce w₁ w₂); omega
    obtain ⟨hred, hspan, hd⟩ := ih _ hlt (sizeReduce w₁ w₂) w₁ rfl hw' hdet'
    refine ⟨hred, fun v => ?_, ?_⟩
    · rw [hspan v, inSpan_swap, inSpan_sizeReduce]
    · rw [hd, det2_swap, det2_sizeReduce, neg_sq]

/-- **Prop. 2.3(1), algorithmic part.** For a basis `(w₁, w₂)` of a rank-2 lattice,
`lagrangeGauss` returns a reduced basis of the same lattice (with the same `|det|`). -/
theorem lagrangeGauss_spec (w₁ w₂ : ℤ × ℤ) (hind : det2 w₁ w₂ ≠ 0) :
    let r := lagrangeGauss w₁ w₂
    LGReduced r.1 r.2 ∧ (∀ v, InSpan r.1 r.2 v ↔ InSpan w₁ w₂ v) ∧
      det2 r.1 r.2 ^ 2 = det2 w₁ w₂ ^ 2 := by
  have hw₁ : w₁ ≠ 0 := by rintro rfl; simp [det2] at hind
  have hw₂ : w₂ ≠ 0 := by rintro rfl; simp [det2] at hind
  simp only [lagrangeGauss]
  split_ifs with h
  · exact lagrangeGaussAux_spec _ w₁ w₂ rfl hw₁ hind
  · have hind' : det2 w₂ w₁ ≠ 0 := by rw [det2_swap]; exact neg_ne_zero.2 hind
    obtain ⟨hred, hspan, hd⟩ := lagrangeGaussAux_spec _ w₂ w₁ rfl hw₂ hind'
    refine ⟨hred, fun v => ?_, ?_⟩
    · rw [hspan v, inSpan_swap]
    · rw [hd, det2_swap, neg_sq]

/-! ### Part (2): the shortest vector of `L_z` is the smooth ratio `(u, v)` -/

/-- Membership in `L_z = {(x, y) : x ≡ z y (mod N)}`. -/
def InLz (N z : ℤ) (w : ℤ × ℤ) : Prop := N ∣ w.1 - z * w.2

/-- If `z v ≡ u (mod N)`, `gcd(u, v) = 1`, `u > 0` and `2(u² + v²) ≤ N`, then every vector
`(x, y) ∈ L_z` with `0 < x` and `x² + y² ≤ u² + v²` is `(u, v)`. In particular the shortest
nonzero vector of `L_z`, normalised to `x > 0` (or `x = 0, y > 0`), is `(u, v)`. -/
theorem shortest_vector_eq_ratio (N z u v : ℤ) (hN : 0 < N) (hz : InLz N z (u, v))
    (hcop : IsCoprime u v) (hu : 0 < u) (hsize : 2 * (u ^ 2 + v ^ 2) ≤ N)
    (w : ℤ × ℤ) (hw : InLz N z w) (hx : 0 ≤ w.1) (hw0 : w ≠ 0)
    (hshort : nsq w ≤ nsq (u, v)) : w = (u, v) := by
  obtain ⟨x, y⟩ := w
  simp only [InLz, nsq] at *
  -- `x v - y u ≡ 0 (mod N)`
  have hdvd : N ∣ x * v - y * u := by
    have : x * v - y * u = (x - z * y) * v - (u - z * v) * y := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left hz _)
  -- `|x v - y u| < N` by Cauchy–Schwarz
  have hcs : (x * v - y * u) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (x * u + y * v)]
  have hsmall : (x * v - y * u) ^ 2 < N ^ 2 := by
    have h1 : (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) ≤ (u ^ 2 + v ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hshort (show (0 : ℤ) ≤ u ^ 2 + v ^ 2 by positivity)
      nlinarith
    have h2 : (u ^ 2 + v ^ 2) ^ 2 < N ^ 2 := by
      have : 0 < u ^ 2 + v ^ 2 := by positivity
      nlinarith
    linarith
  have hzero : x * v - y * u = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hsmall
    have : k ^ 2 < 1 := by
      have : N ^ 2 * k ^ 2 < N ^ 2 * 1 := by nlinarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have : k = 0 := by nlinarith [sq_nonneg k]
    rw [hk, this, mul_zero]
  -- hence `(x, y) = t (u, v)` for an integer `t`
  have hxv : x * v = y * u := by linarith
  have hux : u ∣ x := by
    have : u ∣ x * v := ⟨y, by rw [hxv]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨t, rfl⟩ := hux
  have hy : y = t * v := by
    have : u * (t * v) = u * y := by linarith
    exact (mul_left_cancel₀ hu.ne' this).symm
  subst hy
  have ht0 : 0 ≤ t := by
    by_contra h; push Not at h; nlinarith
  have ht : t ≠ 0 := by rintro rfl; simp at hw0
  have ht1 : t ≤ 1 := by
    by_contra h; push Not at h
    have : 4 * (u ^ 2 + v ^ 2) ≤ (u * t) ^ 2 + (t * v) ^ 2 := by
      have : (4 : ℤ) ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg u, sq_nonneg v]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have : t = 1 := by omega
  subst this
  simp

/-- Injectivity of `(u, v) ↦ u v⁻¹ (mod N)` on coprime pairs with `u, v ≥ 1`, `4uv`-bounds:
if `u₁ v₂ ≡ u₂ v₁ (mod N)` with all of `4u₁v₂, 4u₂v₁ ≤ N`… (strictly: `< N`) then
`(u₁, v₁) = (u₂, v₂)`. -/
theorem ratio_injective (N u₁ v₁ u₂ v₂ : ℤ) (h₁ : IsCoprime u₁ v₁) (h₂ : IsCoprime u₂ v₂)
    (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (hb₁ : u₁ * v₂ < N) (hb₂ : u₂ * v₁ < N)
    (hcong : N ∣ u₁ * v₂ - u₂ * v₁) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hN : 0 < N := lt_trans (mul_pos hu₁ hv₂) hb₁
  have heq : u₁ * v₂ = u₂ * v₁ := by
    obtain ⟨k, hk⟩ := hcong
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · have : N * k ≤ -N := by nlinarith
        nlinarith
      · exact h
      · have : N ≤ N * k := by nlinarith
        nlinarith
    rw [hk0, mul_zero] at hk; linarith
  -- `u₁ ∣ u₂ v₁` and coprime ⇒ `u₁ ∣ u₂`; symmetric.
  have hd1 : u₁ ∣ u₂ := h₁.dvd_of_dvd_mul_right ⟨v₂, by rw [← heq]⟩
  have hd2 : u₂ ∣ u₁ := h₂.dvd_of_dvd_mul_right ⟨v₁, by rw [heq]⟩
  have hu : u₁ = u₂ := Int.dvd_antisymm hu₁.le hu₂.le hd1 hd2
  subst hu
  exact ⟨rfl, (mul_left_cancel₀ hu₁.ne' heq).symm⟩

/-- Normalised shortest vector of `L_z` computed by Lagrange–Gauss from the basis
`(N, 0), (z, 1)`, with sign flipped if the first coordinate is negative. -/
def lgOut (N z : ℤ) : ℤ × ℤ :=
  let v := (lagrangeGauss (N, 0) (z, 1)).1
  if v.1 < 0 then -v else v

end IntegerFactorization
