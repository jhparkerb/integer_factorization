import IntegerFactorization.Sec5.Lemma513

/-!
# Lower bound on `|I_ch(ι)|` for Lemma 5.1(3)'s sampler (PDF p. 42)

The proof of Lemma 5.1(3) (PDF p. 42) bounds the number of proposals of the `I_ch(ι)` sampler by
the size of `I_ch(ι)`:

> "Because `d` is odd, `K_ι` has no quadratic subfield; hence Stark's lemma and effective
> Chebotarev (Proposition 2.6(5)) applied to `K_ι/K_ι` yield `|I_ch(ι)| = (½ + o(1)) Li(x_ch)`
> (ideals of degree `≥ 2` or dividing `2NΔ̃_ι` contribute `O(d x_ch^{1/2})`). Each sample
> therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)` proposals, giving total expected time
> `≤ L_N(1/3, 7)` and capped timeout probability `≤ L_N(1/3, −1)`."

`lemma_5_1_3_step_Ich_upper` (Lemma513.lean) is the upper half of `(½ + o(1)) Li(x_ch)`; this
file proves the lower half, `lemma_5_1_3_step_Ich_lower`, from the same inputs
(`cheb_K_close`, `diff_le_Ich_card`, `badCount_small`, `Li_diff_half`), and its consequence
`|I_ch(ι)| ≥ x_ch / (4 ln x_ch)` (`lemma_5_1_3_step_Ich_ge_div_log`), which is the form the
"expected `O(d ln x_ch)` proposals" count uses.
-/

namespace IntegerFactorization

open Real

/-- `e^{−22} ≤ e^{−19}/4` (since `e³ ≥ 4`). -/
theorem exp_neg22_le_quarter : exp (-22 : ℝ) ≤ exp (-19) / 4 := by
  have h3 : (4 : ℝ) ≤ exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
  have he : exp (-22 : ℝ) = exp (-19) * exp (-3) := by rw [← Real.exp_add]; norm_num
  rw [he, Real.exp_neg 3]
  have h19 : 0 < exp (-19 : ℝ) := exp_pos _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h3) h19.le

/-- **L5.1(3) step (size of `I_ch`, lower half)** (PDF p. 42): "Stark's lemma and effective
Chebotarev (Proposition 2.6(5)) applied to `K_ι/K_ι` yield `|I_ch(ι)| = (½ + o(1)) Li(x_ch)`
(ideals of degree `≥ 2` or dividing `2NΔ̃_ι` contribute `O(d x_ch^{1/2})`)": the lower half,
`|I_ch(ι)| ≥ (½ − e^{−19}) Li(x_ch)`, by the same argument as `lemma_5_1_3_step_Ich_nonempty`. -/
theorem lemma_5_1_3_step_Ich_lower (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      (1 / 2 - exp (-19)) * Li P.xch ≤ ((F.Ich P.N P.xch).card : ℝ) := by
  have hε : (0 : ℝ) < exp (-19) / 4 := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (Li_diff_half hε)
  refine (((cheb_K_close hC hε).and (xch_large (max X 4))).and (badCount_small hC)).mono
    fun P hspec hP F hF hH => ?_
  obtain ⟨⟨hcheb, hxl⟩, hbad⟩ := hP
  obtain ⟨c1, c2⟩ := hcheb F hF hH
  have hx : X ≤ (P.xch : ℝ) := le_trans (le_max_left _ _) hxl
  have hx4 : 4 ≤ (P.xch : ℝ) := le_trans (le_max_right _ _) hxl
  have hN : P.N ≠ 0 := by have := hspec.N_gt; omega
  have hd := abs_le.1 (hX _ hx)
  have hI := diff_le_Ich_card hC F hF P.N P.xch hN
  have hLpos : 0 < Li (P.xch : ℝ) := Li_pos_of_three_le (by linarith)
  have hc1 := abs_le.1 c1
  have hc2 := abs_le.1 c2
  have hb := hbad F hF hH
  have hB : exp (-22) * Li (P.xch : ℝ) ≤ exp (-19) / 4 * Li (P.xch : ℝ) :=
    mul_le_mul_of_nonneg_right exp_neg22_le_quarter hLpos.le
  linarith [hd.1, hd.2, hc1.1, hc1.2, hc2.1, hc2.2]

/-- **`|I_ch(ι)| ≥ x_ch / (4 ln x_ch)`** (PDF p. 42, the bound behind "each sample therefore
needs expected `O(d ln x_ch)` proposals"): from `lemma_5_1_3_step_Ich_lower` and
`Li(x) ≥ (x − 2)/ln x`. -/
theorem lemma_5_1_3_step_Ich_ge_div_log (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      (P.xch : ℝ) / (4 * log P.xch) ≤ ((F.Ich P.N P.xch).card : ℝ) := by
  refine ((lemma_5_1_3_step_Ich_lower hC).and (xch_large 5)).mono fun P _ hP F hF hH => ?_
  obtain ⟨hlow, hx5⟩ := hP
  have hI := hlow F hF hH
  have hlog : 0 < log (P.xch : ℝ) := log_pos (by linarith)
  have hLi : ((P.xch : ℝ) - 2) / log P.xch ≤ Li P.xch := by
    have := Li_seg_ge (le_refl (2 : ℝ)) (show (2 : ℝ) ≤ P.xch by linarith)
    rwa [Li_two, sub_zero] at this
  have e19 := exp_neg19_le
  have hc : (7 : ℝ) / 16 ≤ 1 / 2 - exp (-19) := by linarith
  have hLi0 : 0 ≤ Li (P.xch : ℝ) := le_trans (div_nonneg (by linarith) hlog.le) hLi
  have h1 : (7 : ℝ) / 16 * (((P.xch : ℝ) - 2) / log P.xch) ≤ (1 / 2 - exp (-19)) * Li P.xch :=
    mul_le_mul hc hLi (div_nonneg (by linarith) hlog.le) (by linarith)
  have h2 : (P.xch : ℝ) / (4 * log P.xch) ≤ (7 : ℝ) / 16 * (((P.xch : ℝ) - 2) / log P.xch) := by
    rw [div_le_iff₀ (by positivity)]
    rw [show (7 : ℝ) / 16 * (((P.xch : ℝ) - 2) / log P.xch) * (4 * log P.xch) =
      7 / 4 * ((P.xch : ℝ) - 2) by field_simp; ring]
    linarith
  linarith

end IntegerFactorization
