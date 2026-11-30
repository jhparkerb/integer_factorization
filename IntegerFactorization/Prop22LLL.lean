import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import IntegerFactorization.Prop22

/-!
# Proposition 2.2(1), LLL part

Every `(3/4)`-LLL-reduced basis `(b₁, …, bₙ)` of `Λₙ` satisfies `‖bⱼ‖² ≤ 2^{n+3} G²`, i.e.
`‖bⱼ‖₂ ≤ 2^{(n+3)/2} G`.

Proof: `y := bₙ*/‖bₙ*‖²` lies in the dual lattice `Λₙ*` (`⟨y, bᵢ⟩ = δᵢₙ`), so by the dual bound
`‖y‖ ≥ 1/(4G)`, i.e. `‖bₙ*‖ ≤ 4G`; the Lovász condition gives `‖bₘ*‖² ≤ 2^{n-m}(4G)²` and size
reduction gives `‖bⱼ‖² = ‖bⱼ*‖² + ∑ μ²‖bₘ*‖² ≤ 2^{n-1}(4G)²`.
-/

namespace IntegerFactorization

open InnerProductSpace Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

section GS

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Gram–Schmidt coefficient `μ_{ji} = ⟨bᵢ*, bⱼ⟩ / ‖bᵢ*‖²`. -/
noncomputable def gsMu (b : ι → E) (j i : ι) : ℝ :=
  ⟪gramSchmidt ℝ b i, b j⟫ / ‖gramSchmidt ℝ b i‖ ^ 2

theorem gs_decomp (b : ι → E) (j : ι) :
    b j = gramSchmidt ℝ b j + ∑ i ∈ Iio j, gsMu b j i • gramSchmidt ℝ b i := by
  have := gramSchmidt_def'' ℝ b j
  simpa [gsMu] using this

theorem pyth {x y : E} (h : ⟪x, y⟫ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [sq, sq, sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real h

omit [LocallyFiniteOrderBot ι] in
/-- Pythagoras for a finite orthogonal family. -/
theorem norm_sq_sum_orthogonal (s : Finset ι) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih (fun i hi j hj hij =>
      horth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)]
    apply pyth
    rw [inner_sum]
    apply sum_eq_zero
    intro i hi
    exact horth a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))

/-- `‖bⱼ‖² = ‖bⱼ*‖² + ∑_{i<j} μ_{ji}² ‖bᵢ*‖²`. -/
theorem norm_sq_gs (b : ι → E) (j : ι) :
    ‖b j‖ ^ 2 = ‖gramSchmidt ℝ b j‖ ^ 2 + ∑ i ∈
        Iio j, gsMu b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  classical
  have hsum : ‖∑ i ∈ Iio j, gsMu b j i • gramSchmidt ℝ b i‖ ^ 2 =
      ∑ i ∈ Iio j, gsMu b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
    rw [norm_sq_sum_orthogonal]
    · apply sum_congr rfl; intro i _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · intro i _ k _ hik
      rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hik]; simp
  rw [gs_decomp b j, pyth, hsum]
  rw [inner_sum]
  apply sum_eq_zero; intro i hi
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (mem_Iio.1 hi)), mul_zero]

/-- `⟨bⱼ*, bⱼ⟩ = ‖bⱼ*‖²`. -/
theorem inner_gs_self (b : ι → E) (j : ι) :
    ⟪gramSchmidt ℝ b j, b j⟫ = ‖gramSchmidt ℝ b j‖ ^ 2 := by
  conv_lhs => rw [gs_decomp b j]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [sum_eq_zero, add_zero]
  intro i hi
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (mem_Iio.1 hi)), mul_zero]

end GS

/-! ### LLL-reduced bases -/

variable {n : ℕ}

/-- A `(3/4)`-LLL-reduced basis (size-reduced + Lovász condition). -/
structure LLLReduced (b : Fin n → E) : Prop where
  size : ∀ i j : Fin n, i < j → |gsMu b j i| ≤ 1 / 2
  lovasz : ∀ j k : Fin n, (k : ℕ) = j + 1 →
    (3 / 4 - gsMu b k j ^ 2) * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b k‖ ^ 2

theorem LLLReduced.half {b : Fin n → E} (h : LLLReduced b) (j k : Fin n) (hk : (k : ℕ) = j + 1) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b k‖ ^ 2 := by
  have h1 := h.lovasz j k hk
  have h2 : gsMu b k j ^ 2 ≤ 1 / 4 := by
    have := h.size j k (by rw [Fin.lt_def, hk]; omega)
    have : gsMu b k j ^ 2 = |gsMu b k j| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (gsMu b k j)]
  nlinarith [sq_nonneg ‖gramSchmidt ℝ b j‖]

/-- Geometric decay backwards from the last Gram–Schmidt vector. -/
theorem LLLReduced.gs_le {b : Fin n → E} (h : LLLReduced b) (A : ℝ) (last : Fin n)
    (hlast : (last : ℕ) + 1 = n) (hA : ‖gramSchmidt ℝ b last‖ ^ 2 ≤ A) :
    ∀ m : Fin n, ‖gramSchmidt ℝ b m‖ ^ 2 ≤ 2 ^ (n - 1 - m) * A := by
  -- downward induction on `t = n - 1 - m`
  suffices H : ∀ t : ℕ, ∀ m : Fin n, (m : ℕ) + t + 1 = n → ‖gramSchmidt ℝ b m‖ ^ 2 ≤ 2 ^ t * A by
    intro m; exact H (n - 1 - m) m (by omega)
  intro t
  induction t with
  | zero =>
    intro m hm
    have : m = last := Fin.ext (by omega)
    subst this; simpa using hA
  | succ t ih =>
    intro m hm
    have hk : (m : ℕ) + 1 < n := by omega
    have := h.half m ⟨m + 1, hk⟩ rfl
    have := ih ⟨m + 1, hk⟩ (by simp; omega)
    have e : (2 : ℝ) ^ (t + 1) = 2 ^ t * 2 := pow_succ _ _
    rw [e]; nlinarith

/-- Numeric core: `‖bⱼ‖² ≤ 2^{n-1} A` once `‖bₘ*‖² ≤ 2^{n-1-m} A`. -/
theorem LLLReduced.norm_sq_le {b : Fin n → E} (h : LLLReduced b) (A : ℝ) (hA0 : 0 ≤ A)
    (hgs : ∀ m : Fin n, ‖gramSchmidt ℝ b m‖ ^ 2 ≤ 2 ^ (n - 1 - m) * A) (j : Fin n) :
    ‖b j‖ ^ 2 ≤ 2 ^ (n - 1) * A := by
  rw [norm_sq_gs]
  have hterm : ∀ i ∈ Iio j, gsMu b j i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
      (1 / 4) * (2 ^ (n - 1 - i) * A) := by
    intro i hi
    have hμ : gsMu b j i ^ 2 ≤ 1 / 4 := by
      have := h.size i j (mem_Iio.1 hi)
      have : gsMu b j i ^ 2 = |gsMu b j i| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (gsMu b j i)]
    exact mul_le_mul hμ (hgs i) (by positivity) (by norm_num)
  have hsum : ∑ i ∈ Iio j, (1 / 4 : ℝ) * (2 ^ (n - 1 - (i : ℕ)) * A) ≤
      (1 / 4) * ((2 ^ n - 2 ^ (n - j)) * A) := by
    rw [← mul_sum, ← sum_mul]
    gcongr
    -- `∑_{i<j} 2^{n-1-i} = 2^n - 2^{n-j}`
    have key : ∀ k : ℕ, k ≤ n → ∑ i ∈ range k, (2 : ℝ) ^ (n - 1 - i) = 2 ^ n - 2 ^ (n - k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih (by omega)]
        have e1 : (2 : ℝ) ^ (n - k) = 2 * 2 ^ (n - 1 - k) := by
          rw [← pow_succ']; congr 1; omega
        rw [e1, show n - (k + 1) = n - 1 - k by omega]; ring
    have hmap : ∑ i ∈ Iio j, (2 : ℝ) ^ (n - 1 - (i : ℕ)) = ∑ i ∈
        range j, (2 : ℝ) ^ (n - 1 - i) := by
      rw [show (Iio j : Finset (Fin n)) = univ.filter (fun i => i < j) by ext; simp, sum_filter]
      simp only [Fin.lt_def]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < (j : ℕ) then (2 : ℝ) ^ (n - 1 - i) else 0),
        ← sum_filter]
      congr 1; ext i; simp only [mem_filter, mem_range]; have := j.2; omega
    rw [hmap, key j (by omega)]
  have hj : ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ (n - 1 - j) * A := hgs j
  calc _ ≤ 2 ^ (n - 1 - (j : ℕ)) * A + (1 / 4) * ((2 ^ n - 2 ^ (n - (j : ℕ))) * A) :=
        add_le_add hj ((sum_le_sum hterm).trans hsum)
    _ ≤ 2 ^ (n - 1) * A := by
      have hn : 1 ≤ n := by have := j.2; omega
      have e1 : (2 : ℝ) ^ (n - j) = 2 * 2 ^ (n - 1 - j) := by
        rw [← pow_succ']; congr 1; have := j.2; omega
      have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      have e3 : (2 : ℝ) ^ (n - 1 - j) ≤ 2 ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [e1, e2]; nlinarith

/-! ### The dual vector `bₙ*/‖bₙ*‖²` and the final bound -/

/-- **Prop. 2.2(1), LLL bound, for a sublattice.** Let `S` be a sublattice of `ℤⁿ` containing
`q₁ Λₙ` (`q₁ ≥ 1`), and `B` the rows of a `(3/4)`-LLL-reduced basis of `S`. Then every row has
`‖bⱼ‖² ≤ 2^{n-1}(4 q₁ G)²` (the dual lattice `S*` satisfies `q₁ S* ⊆ Λₙ*`; PDF p. 31). -/
theorem lll_norm_sq_le_of_scaled_lambda_sub (N G g₀ g₁ m : ℤ) (q1 : ℕ) (hq1 : 0 < q1) (hn : 2 ≤ n)
    (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (S : (Fin n → ℤ) → Prop) (hsub : ∀ h, InLambda N m h → S fun s => (q1 : ℤ) * h s)
    (B : Fin n → Fin n → ℤ)
    (hspan : ∀ h : Fin n → ℤ, S h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hli : LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))))
    (hLLL : LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n)))) (j : Fin n) :
    ‖(WithLp.toLp 2 (fun s => (B j s : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      2 ^ (n - 1) * (4 * (q1 : ℝ) * G) ^ 2 := by
  set b : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (fun s => (B i s : ℝ))
  set last : Fin n := ⟨n - 1, by omega⟩
  set bs := gramSchmidt ℝ b last
  have hbs0 : bs ≠ 0 := gramSchmidt_ne_zero last hli
  have hnorm : 0 < ‖bs‖ := norm_pos_iff.2 hbs0
  -- the dual vector
  set y : EuclideanSpace ℝ (Fin n) := (1 / ‖bs‖ ^ 2) • bs
  have hyb : ∀ i, ⟪y, b i⟫ = if i = last then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      rw [inner_smul_left, inner_gs_self]
      change (starRingEnd ℝ) (1 / ‖bs‖ ^ 2) * ‖bs‖ ^ 2 = 1
      simp only [conj_trivial]; field_simp
    · have hlt : i < last := by
        rw [Fin.lt_def]; have := i.2; have : (i : ℕ) ≠ n - 1 := fun h =>
            hi (Fin.ext h); simp [last]; omega
      rw [inner_smul_left, gramSchmidt_inv_triangular ℝ b hlt]; simp
  -- `q₁ y ∈ Λₙ*`
  have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hq1
  have hdual : InDual N m (fun s => (q1 : ℝ) * y s) := by
    intro h hh
    obtain ⟨c, hc⟩ := hspan _ (hsub h hh)
    refine ⟨c last, ?_⟩
    have hin : ∀ i, ⟪y, b i⟫ = ∑ s, y s * (B i s : ℝ) := by
      intro i; simp [b, PiLp.inner_apply, mul_comm]
    have : ∑ s, y s * ((q1 : ℝ) * h s) = ∑ i, (c i : ℝ) * ⟪y, b i⟫ := by
      simp_rw [hin]
      have hc' : ∀ s, ((q1 : ℝ) * h s) = ∑ i, (c i : ℝ) * (B i s : ℝ) := by
        intro s
        have := congrArg (Int.cast : ℤ → ℝ) (hc s)
        push_cast at this
        exact this
      simp_rw [hc']
      simp_rw [mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro s _; ring
    have e : ∑ s, (q1 : ℝ) * y s * (h s : ℝ) = ∑ s, y s * ((q1 : ℝ) * h s) :=
      sum_congr rfl fun s _ => by ring
    rw [e, this]
    simp_rw [hyb]; simp
  have hy0 : (fun s => (q1 : ℝ) * y s) ≠ 0 := by
    intro h0
    have : ⟪y, b last⟫ = 0 := by
      have : y = 0 := by
        ext s
        have := congrFun h0 s
        simpa [hq1r.ne'] using this
      rw [this, inner_zero_left]
    rw [hyb] at this; simp at this
  obtain ⟨s, hs⟩ := dual_sup_norm_ge N G g₀ g₁ m hn hG hg₀ hg₁ hcop hm hbig hN _ hdual hy0
  -- `‖bs‖ ≤ 4 q₁ G`
  have hGr : (0 : ℝ) < G := by exact_mod_cast (by linarith : (0 : ℤ) < G)
  have hynorm : ‖y‖ = 1 / ‖bs‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have hys : |y s| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y s; simpa using this
  have hbsle : ‖bs‖ ^ 2 ≤ (4 * (q1 : ℝ) * G) ^ 2 := by
    have h1 : 1 / (4 * (q1 : ℝ) * G) ≤ 1 / ‖bs‖ := by
      rw [← hynorm]
      have h2 : 1 / (4 * (G : ℝ)) ≤ q1 * |y s| := by
        rw [abs_mul, abs_of_pos hq1r] at hs; exact hs
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left hys (by positivity : (0 : ℝ) ≤ q1 * (4 * G))
      nlinarith only [h2, h3]
    have h2 : ‖bs‖ ≤ 4 * q1 * G := by
      rw [div_le_div_iff₀ (by positivity) hnorm] at h1; linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hgs := hLLL.gs_le ((4 * (q1 : ℝ) * G) ^ 2) last (by simp [last]; omega) hbsle
  exact hLLL.norm_sq_le _ (by positivity) hgs j

/-- **Prop. 2.2(1), LLL bound.** Let `B : Fin n → Fin n → ℤ` be the rows of a `(3/4)`-LLL-reduced
basis of `Λₙ` (every `h ∈ Λₙ` is an integer combination of the rows). Then every row has
`‖bⱼ‖² ≤ 2^{n-1}(4G)² = 2^{n+3} G²`. -/
theorem prop22_LLL (N G g₀ g₁ m : ℤ) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (B : Fin n → Fin n → ℤ)
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hli : LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))))
    (hLLL : LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n)))) (j : Fin n) :
    ‖(WithLp.toLp 2 (fun s => (B j s : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
      2 ^ (n - 1) * (4 * G : ℝ) ^ 2 := by
  have := lll_norm_sq_le_of_scaled_lambda_sub N G g₀ g₁ m 1 one_pos hn hG hg₀ hg₁ hcop hm hbig hN
      (InLambda N m)
    (fun h hh => by simpa using hh) B hspan hli hLLL j
  simpa using this

end IntegerFactorization
