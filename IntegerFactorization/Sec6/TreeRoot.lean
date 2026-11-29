import IntegerFactorization.Sec6.TreeNode
import IntegerFactorization.Sec4.Lemma421
import IntegerFactorization.Sec4.Lemma43
import IntegerFactorization.Sec6.ShiftSteps

/-!
# Lemma 4.6(2), one telescoping level at the root (PDF p. 40) — `tree_root_cancel`

`lemma_4_6_2_tree_root_cancel` is proved from Lemma 4.4(2) (first moments, `μ_root > 0`) and three
proved steps:
* `root_cancel_acc`: on a locally good root,
  `Pr[accept a₀] ≤ X_{a₀}^{(0)}/Z^{(0)} ≤ 2X_{a₀}^{(0)}/μ_root`
  for `a₀ ∈ R_{q₀}` (every `a₀ ∈ R_{q₀}` passes all filters of the root trial,
  `f_{c̃}(a₀) ∈ [1, ½√N]` for every `c̃ ∈ B̃`);
* `root_cancel_count`: at most `log₂ N` candidate children;
* `root_cancel_kid`: the child slices are `L̃_N ∩ B̃` cut by `f(a₀) = y`, and for a nice pick with
  `X_{a₀}^{(0)} > 0` a child whose slices meet `B̃_core` satisfies the hypotheses of Lemma 4.4(1)
  (`X_{a₀}^{(0)} > 0` makes `f₁(a₀)` `y_{2,a₀}`-smooth, so `¬E_sk^{(0)}(a₀)` covers every child
  prime).

`lemma_4_6_2_tree_root_bad` (moved here from `Sec6/Lemma46Tree.lean`, statement unchanged) is proved
from Lemma 4.4(2) (local goodness, `E_sk^{(0)}` mass, first moments), `root_cancel_acc`, the proved
helpers `accRoot_eq_zero` (accepted pairs lie in `R_{q₀}`), `crossP_card_le` (`≤ log₂ N`
cross-divisibility candidates), `E2_X0a_crossInd_le` (independence), `rootBad_pt` (pointwise bound),
`root_bad_numeric`, and two sorried steps `root_bad_timeout` (`≤ e^{−4(ln N)²}`) and
`root_bad_cross` (`P_Lap(p₁ ∣ f(a₀)) ≤ 3L_N(1/3,−5)`).

The assembly `lemma_4_6_2_step_tree` moved here from `Sec6/TreeCancel.lean` (statement unchanged).
-/

namespace IntegerFactorization

open Real

/-! ### Acceptance probabilities of a trial loop, by predicate -/

/-- `Pr[trialLoop accepts a value in Q] ≤ Pr[accept in Q] / (1 − p_skip)`. -/
theorem trialLoop_prob_okP_le {α : Type} (T : ℕ) (tr : Dist (TrialStep α)) (htr : tr.Valid)
    (Q : α → Prop) (hs : tr.prob (fun o => o = .skip) < 1) :
    (trialLoop T tr).prob (fun o => ∃ a, o = .ok a ∧ Q a) ≤
      tr.prob (fun o => ∃ a, o = .accept a ∧ Q a) / (1 - tr.prob (fun o => o = .skip)) := by
  classical
  set s := tr.prob (fun o => o = .skip)
  set p := tr.prob (fun o => ∃ a, o = .accept a ∧ Q a)
  have hp0 : 0 ≤ p := Dist.prob_nonneg htr.1 _
  have hs0 : 0 ≤ s := Dist.prob_nonneg htr.1 _
  have h1s : 0 < 1 - s := by linarith
  induction T with
  | zero => simp [trialLoop, Dist.prob]; positivity
  | succ T ih =>
    have e : (trialLoop (T + 1) tr).prob (fun o => ∃ a, o = .ok a ∧ Q a) =
        s * (trialLoop T tr).prob (fun o => ∃ a, o = .ok a ∧ Q a) + p := by
      unfold Dist.prob
      simp only [trialLoop]
      rw [Dist.expect_bind]
      refine (Dist.expect_congr (ψ := fun o =>
          (trialLoop T tr).expect (fun o => if ∃ a, o = .ok a ∧ Q a then (1 : ℝ) else 0) *
            (if o = TrialStep.skip then 1 else 0) +
            (if ∃ a, o = TrialStep.accept a ∧ Q a then 1 else 0))
          fun o _ => ?_).trans ?_
      · cases o with
        | skip => simp
        | fail => simp
        | split g => simp
        | accept b => by_cases hb : Q b <;> simp [hb]
      rw [Dist.expect_add, Dist.expect_const_mul, mul_comm]
      rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left ih hs0
    calc s * (trialLoop T tr).prob (fun o => ∃ a, o = .ok a ∧ Q a) + p ≤ s * (p / (1 - s)) + p := by
          linarith
      _ = p / (1 - s) := by field_simp; ring

/-- `p_skip + ∑_{k ∈ S} Pr[accept a with key a = k] ≤ 1`. -/
theorem prob_skip_add_acceptKey_le {α κ : Type} [DecidableEq κ] (d : Dist (TrialStep α))
    (hd : d.Valid) (key : α → κ) (S : Finset κ) :
    d.prob (fun o => o = .skip) + ∑ k ∈ S, d.prob (fun o => ∃ a, o = .accept a ∧ key a = k) ≤
        1 := by
  classical
  have e : d.prob (fun o => o = .skip) + ∑ k ∈ S, d.prob (fun o => ∃ a, o = .accept a ∧ key a = k) =
      d.expect (fun o => (if o = .skip then 1 else 0) +
        ∑ k ∈ S, if ∃ a, o = .accept a ∧ key a = k then 1 else 0) := by
    unfold Dist.prob
    rw [Dist.expect_add, DescCtx.expect_finset_sum]
  rw [e]
  apply Dist.expect_le_mass hd
  intro o _
  cases o with
  | skip => simp
  | fail => simp
  | split g => simp
  | accept b =>
    simp only [reduceCtorEq, if_false, zero_add, TrialStep.accept.injEq, exists_eq_left']
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num

/-! ### One trial of the root step -/

namespace DescCtx
variable (X : DescCtx)

open Classical in
/-- One trial of the root step after the uniform draw `w`. -/
noncomputable def rootF (q₀ : ℕ) (w : ℤ × ℤ) : Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else
  if 1 < Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N ∧
      Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N < X.C.P.N then
    Dist.pure (.split (Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N)) else
  if Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = X.C.P.N then Dist.pure .skip else
  if ¬ (1 ≤ (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ ∧
      (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs .one w ∧
      X.fs .one w ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs .two w ∧ X.fs .two w ≤ X.C.P.sqrtHalf) then
    Dist.pure .skip else
  if (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2 < 2 ^ 100 ∨
      (X.C.tuned0 w).2 < 2 ^ 100 then Dist.pure .skip else
  if ¬ (0 < wt (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2
        (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).1
        ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀) ∧
      ∀ p ∈ dyadicPrimes (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2,
        ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀).toNat.factorization p ≤ 1) then
    Dist.pure .skip else
  Dist.map (fun b => if b then .accept (w, (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀) else .skip)
    (coin (wt (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w) : ℝ))

open Classical in
theorem rootTrial_eq (q₀ : ℕ) :
    X.rootTrial q₀ =
      if ¬ (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty then Dist.pure .fail else
        Dist.bind (Dist.uniform (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))) (X.rootF q₀) := by
  rfl

theorem rootF_only (q₀ : ℕ) (a : ℤ × ℤ) :
    (X.rootF q₀ a).All fun o => ∀ x, o = .accept x → x.1 = a := by
  classical
  unfold rootF
  split_ifs
  all_goals first
    | exact Dist.all_pure (by intro b hb; cases hb)
    | exact Dist.all_map fun t => by cases t <;> simp

theorem coin_map_probKey (p : ℝ) (w : ℤ × ℤ) (n : ℤ) :
    (Dist.map (fun b => if b then TrialStep.accept (w, n) else .skip) (coin p)).prob
      (fun o => ∃ x, o = .accept x ∧ x.1 = w) = max 0 (min 1 p) := by
  by_cases hp : 0 < p
  · have hm : max 0 (min 1 p) = min 1 p := max_eq_right (le_min zero_le_one hp.le)
    rw [hm]
    simp [Dist.prob, coin, hp, Dist.bernoulli, Dist.map, Dist.expect]
  · have hm : max 0 (min 1 p) = 0 := max_eq_left (le_trans (min_le_right _ _) (not_lt.1 hp))
    rw [hm]
    simp [Dist.prob, coin, hp, Dist.map, Dist.expect, Dist.pure]

theorem prob_acceptKey_pure {o : TrialStep ((ℤ × ℤ) × ℤ)} (w : ℤ × ℤ) (h : ∀ b, o ≠ .accept b) :
    (Dist.pure o).prob (fun o' => ∃ x, o' = .accept x ∧ x.1 = w) = 0 := by
  simp only [Dist.prob, Dist.expect_pure]
  rw [if_neg]
  rintro ⟨x, hx, -⟩; exact h x hx

/-- The acceptance probability of `w` after drawing `w` is at most `X_w^{(0)}(c̃⁽¹⁾)`. -/
theorem rootF_accept_le (q₀ : ℕ) (w : ℤ × ℤ) :
    (X.rootF q₀ w).prob (fun o => ∃ x, o = .accept x ∧ x.1 = w) ≤ X.C.X0a w X.c₁ := by
  classical
  have h0 : (0 : ℝ) ≤ X.C.X0a w X.c₁ := by
    unfold PolyCtx.X0a; exact_mod_cast wt_nonneg _ _ _
  have e : X.C.X0a w X.c₁ = (wt (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w) : ℝ) := rfl
  unfold rootF
  split_ifs
  all_goals first
    | (rw [prob_acceptKey_pure w (fun b h => by cases h)]; exact h0)
    | (rw [coin_map_probKey, e]; rw [e] at h0; exact max_le h0 (min_le_right _ _))

theorem rootTrial_prob_accept (q₀ : ℕ) {w : ℤ × ℤ}
    (hw : w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) :
    (X.rootTrial q₀).prob (fun o => ∃ x, o = .accept x ∧ x.1 = w) =
      (X.rootF q₀ w).prob (fun o => ∃ x, o = .accept x ∧ x.1 = w) /
        (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).card := by
  classical
  rw [rootTrial_eq, if_neg (not_not.2 ⟨w, hw⟩)]
  unfold Dist.prob
  rw [Dist.expect_bind, Dist.expect_uniform]
  congr 1
  rw [Finset.sum_eq_single w]
  · intro a _ haw
    have := prob_zero_of_all (X.rootF_only q₀ a) (Q := fun o => ∃ x, o = .accept x ∧ x.1 = w)
      (fun o h ⟨x, hx, hxw⟩ => haw ((h x hx).symm.trans hxw))
    unfold Dist.prob at this; exact this
  · intro h; exact absurd hw h

end DescCtx

/-! ### Values `f_{c̃}(a)` on a special-`q` box -/

/-- `∑_{i<d} aⁱ b^{d−i} ≤ a^d / 2` for `0 ≤ b`, `3b ≤ a`. -/
theorem sum_pow_mul_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : 3 * b ≤ a) : ∀ d : ℕ,
    ∑ i ∈ Finset.range d, a ^ i * b ^ (d - i) ≤ a ^ d / 2
  | 0 => by simp
  | d + 1 => by
    have ih := sum_pow_mul_pow_le hb hab d
    rw [Finset.sum_range_succ]
    have e : ∑ i ∈ Finset.range d, a ^ i * b ^ (d + 1 - i) =
        b * ∑ i ∈ Finset.range d, a ^ i * b ^ (d - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : d + 1 - i = (d - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ]; ring
    rw [e, show d + 1 - d = 1 by omega, pow_one]
    have ha : 0 ≤ a := by linarith
    have had : 0 ≤ a ^ d := pow_nonneg ha d
    calc b * ∑ i ∈ Finset.range d, a ^ i * b ^ (d - i) + a ^ d * b ≤ b * (a ^ d / 2) + a ^ d * b :=
          by have := mul_le_mul_of_nonneg_left ih hb; linarith
      _ = 3 * b * a ^ d / 2 := by ring
      _ ≤ a * a ^ d / 2 := by have := mul_le_mul_of_nonneg_right hab had; linarith
      _ = a ^ (d + 1) / 2 := by ring

namespace PolyCtx
variable (C : PolyCtx)

/-- For `c̃ ∈ B̃` and `0 ≤ 3b ≤ a`: `(M − 3W/2) a^d ≤ f_{c̃}(a, b) ≤ (M + 15W/2 + 2) a^d`. -/
theorem f_bounds_real (hC : C.Hyp) {c : C.Vec} (hc : c ∈ C.Bt) {a b : ℤ} (hb : 0 ≤ b)
    (hab : 3 * b ≤ a) :
    ((C.P.M : ℝ) - 3 / 2 * C.P.W) * (a : ℝ) ^ C.d ≤ C.f c a b ∧
      (C.f c a b : ℝ) ≤ ((C.P.M : ℝ) + 15 / 2 * C.P.W + 2) * (a : ℝ) ^ C.d := by
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : 3 * (b : ℝ) ≤ a := by exact_mod_cast hab
  have ha' : (0 : ℝ) ≤ a := by linarith
  have hW0 : (0 : ℝ) ≤ C.P.W := by positivity
  -- the low part
  set L : ℝ := ∑ i : Fin C.d, (C.coeff c i.castSucc : ℝ) * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)
    with hLdef
  have hcoef : ∀ i : Fin C.d, |(C.coeff c i.castSucc : ℝ)| ≤ 3 * C.P.W + 2 := by
    intro i
    rw [C.coeff_castSucc]
    have h3 : C.hbar i ≤ 2 := by have := hC.2.2.1 i; omega
    have h3' : (C.hbar i : ℝ) ≤ 2 := by exact_mod_cast h3
    have hci := C.abs_le_W_of_mem_Bt hc i.castSucc
    push_cast
    calc |(C.hbar i : ℝ) + 3 * (c i.castSucc : ℝ)| ≤ |(C.hbar i : ℝ)| + |3 * (c i.castSucc : ℝ)| :=
          abs_add_le _ _
      _ ≤ 2 + 3 * C.P.W := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
      _ = 3 * C.P.W + 2 := by ring
  have hL : |L| ≤ (3 * C.P.W + 2) * ((a : ℝ) ^ C.d / 2) := by
    calc |L| ≤ ∑ i : Fin C.d, |(C.coeff c i.castSucc : ℝ) * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^
        (C.d - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin C.d, (3 * C.P.W + 2) * ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha' _), abs_of_nonneg (pow_nonneg hb' _),
            mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcoef i) (by positivity)
      _ = (3 * C.P.W + 2) * ∑ i ∈ Finset.range C.d, (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i =>
              (a : ℝ) ^ i * (b : ℝ) ^ (C.d - i))]
      _ ≤ (3 * C.P.W + 2) * ((a : ℝ) ^ C.d / 2) :=
          mul_le_mul_of_nonneg_left (sum_pow_mul_pow_le hb' hab' C.d) (by positivity)
  -- the leading coefficient
  have hlast := C.abs_le_W_of_mem_Bt hc (Fin.last C.d)
  have hl1 := (abs_le.1 hlast).1
  have hl2 := (abs_le.1 hlast).2
  have hsplit : (C.f c a b : ℝ) = L + (C.coeff c (Fin.last C.d) : ℝ) * (a : ℝ) ^ C.d := by
    rw [C.f_split]; push_cast; rfl
  have hcl : (C.coeff c (Fin.last C.d) : ℝ) = C.P.M + 3 * C.P.W + 1 + 3 * c (Fin.last C.d) := by
    rw [C.coeff_last]; push_cast; ring
  have hLa := abs_le.1 hL
  have had : 0 ≤ (a : ℝ) ^ C.d := pow_nonneg ha' _
  rw [hsplit, hcl]
  constructor
  · have : ((C.P.M : ℝ) + 1) * (a : ℝ) ^ C.d ≤
        (C.P.M + 3 * C.P.W + 1 + 3 * c (Fin.last C.d)) * (a : ℝ) ^ C.d :=
      mul_le_mul_of_nonneg_right (by linarith) had
    nlinarith
  · have : ((C.P.M : ℝ) + 3 * C.P.W + 1 + 3 * c (Fin.last C.d)) * (a : ℝ) ^ C.d ≤
        (C.P.M + 6 * C.P.W + 1) * (a : ℝ) ^ C.d :=
      mul_le_mul_of_nonneg_right (by linarith) had
    nlinarith

theorem six_W_le_M : 6 * C.P.W ≤ C.P.M := by
  unfold Params.W
  rcases Nat.eq_zero_or_pos C.P.Kξ with h | h
  · simp [h]
  · calc 6 * (C.P.M / (6 * C.P.Kξ)) ≤ (6 * C.P.Kξ) * (C.P.M / (6 * C.P.Kξ)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ C.P.M := Nat.mul_div_le C.P.M (6 * C.P.Kξ)

/-- On a special-`q` box, `f_{c̃}(a) ∈ [1, ⌊½√N⌋]` for every `c̃ ∈ B̃`. -/
theorem f_range (hP : C.P.Spec) (hL : LargeN C.P.N) (hC : C.Hyp) {q : ℕ} (hBq : C.P.B < q)
    (hqQ : q ≤ C.P.Q0) {w : ℤ × ℤ} (hw : w ∈ C.P.Bq q) {c : C.Vec} (hc : c ∈ C.Bt) :
    1 ≤ C.f c w.1 w.2 ∧ C.f c w.1 w.2 ≤ C.P.sqrtHalf := by
  obtain ⟨b1, b2, b3, b4⟩ := Params.box_facts hw
  obtain ⟨hw1, hw2⟩ := Params.Bq_nonneg hw
  obtain ⟨-, ha0, -, -⟩ := Params.a_log hP hL hBq hqQ hw
  have hab : 3 * w.2 ≤ w.1 := by
    have : 3 * (w.2 : ℝ) ≤ w.1 := by linarith
    exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := C.f_bounds_real hC hc hw2 hab
  have h6W : (6 : ℝ) * C.P.W ≤ C.P.M := by exact_mod_cast C.six_W_le_M
  obtain ⟨hM1, -, -⟩ := Params.M_log hP hL
  have hM3 : (3 : ℝ) ≤ C.P.M := by
    have hm := (Params.m_facts hP hL).1
    have h1 : (3 : ℝ) ≤ log (C.P.M : ℝ) := by linarith
    have h2 : (C.P.M : ℝ) = exp (log (C.P.M : ℝ)) := (exp_log (by
      have := (Params.M_log hP hL).2.2; linarith)).symm
    rw [h2]; linarith [add_one_le_exp (log (C.P.M : ℝ))]
  have ha1 : (1 : ℝ) ≤ w.1 := by exact_mod_cast ha0
  have had : (1 : ℝ) ≤ (w.1 : ℝ) ^ C.d := one_le_pow₀ ha1
  set F := C.f c w.1 w.2 with hF
  have hF1 : (1 : ℝ) ≤ F := by nlinarith
  have hF1' : 1 ≤ F := by exact_mod_cast hF1
  refine ⟨hF1', ?_⟩
  -- `M a^d ≤ N^{1/4}`
  have hX := Params.alg_X_quarter hP hL hBq hqQ hw
  push_cast at hX
  have hMa0 : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by positivity
  set t := exp (log (C.P.N : ℝ) / 4) with ht
  have hMa : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ≤ t := by
    rw [← exp_log hMa0]; exact exp_le_exp.2 hX
  have hFu : (F : ℝ) ≤ 3 * t := by
    have : ((C.P.M : ℝ) + 15 / 2 * C.P.W + 2) * (w.1 : ℝ) ^ C.d ≤
        3 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) := by
      have : (C.P.M : ℝ) + 15 / 2 * C.P.W + 2 ≤ 3 * C.P.M := by linarith
      calc ((C.P.M : ℝ) + 15 / 2 * C.P.W + 2) * (w.1 : ℝ) ^ C.d ≤ (3 * C.P.M) * (w.1 : ℝ) ^ C.d :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = 3 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) := by ring
    linarith
  have hlogN := hL.logN
  have ht7 : (7 : ℝ) ≤ t := by
    have := add_one_le_exp (log (C.P.N : ℝ) / 4); rw [← ht] at this; linarith
  have ht49 : 49 ≤ t ^ 2 := by nlinarith
  have ht4 : t ^ 4 = C.P.N := by
    rw [ht, ← exp_nat_mul, show ((4 : ℕ) : ℝ) * (log (C.P.N : ℝ) / 4) =
        log C.P.N by push_cast; ring,
      exp_log hL.N_pos]
  have hsq : (2 * (F : ℝ) + 1) ^ 2 ≤ C.P.N := by
    have h0 : 0 ≤ 2 * (F : ℝ) + 1 := by linarith
    have h1 : (2 * (F : ℝ) + 1) ^ 2 ≤ (7 * t) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
    nlinarith
  have hFn : ((F.toNat : ℕ) : ℝ) = F := by
    have : ((F.toNat : ℕ) : ℤ) = F := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hnat : (2 * F.toNat + 1) * (2 * F.toNat + 1) ≤ C.P.N := by
    have : ((2 * F.toNat + 1 : ℕ) : ℝ) ^ 2 ≤ C.P.N := by push_cast; rw [hFn]; exact hsq
    rw [← sq]; exact_mod_cast this
  have := Nat.le_sqrt.2 hnat
  have hle : F.toNat ≤ C.P.sqrtHalf := by unfold Params.sqrtHalf; omega
  have : F = ((F.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [this]; exact_mod_cast hle

end PolyCtx

/-! ### Every `a₀ ∈ R_{q₀}` passes the filters of the root trial -/

/-- `⌊½√N⌋ ≥ G`. -/
theorem Params.G_le_sqrtHalf {P : Params} (hP : P.Spec) (hL : LargeN P.N) : P.G ≤ P.sqrtHalf := by
  have h := Params.two_G_le hP hL
  have hpos : (0 : ℝ) < 2 * P.G + 1 := by positivity
  have h1 : 2 * (P.G : ℝ) + 1 ≤ exp (log P.N / 2) := by
    rw [← exp_log hpos]; exact exp_le_exp.2 h
  have h2 : (2 * (P.G : ℝ) + 1) ^ 2 ≤ P.N := by
    calc (2 * (P.G : ℝ) + 1) ^ 2 ≤ exp (log P.N / 2) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
      _ = P.N := by
          rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (log (P.N : ℝ) / 2) = log P.N by push_cast; ring,
            exp_log hL.N_pos]
  have hnat : (2 * P.G + 1) * (2 * P.G + 1) ≤ P.N := by
    have : ((2 * P.G + 1 : ℕ) : ℝ) ^ 2 ≤ P.N := by push_cast; exact h2
    rw [← sq]; exact_mod_cast this
  have := Nat.le_sqrt.2 hnat
  unfold Params.sqrtHalf; omega

namespace DescCtx
variable (X : DescCtx)

theorem rootF_accept_eq (q₀ : ℕ) (w : ℤ × ℤ) (h1 : Int.gcd w.1 w.2 = 1)
    (h2 : Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = 1) (hN : 1 < X.C.P.N)
    (h4 : 1 ≤ (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ ∧
      (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs .one w ∧
      X.fs .one w ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs .two w ∧ X.fs .two w ≤ X.C.P.sqrtHalf)
    (h5 : ¬ ((X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2 < 2 ^ 100 ∨
      (X.C.tuned0 w).2 < 2 ^ 100))
    (h6 : 0 < wt (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2
        (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).1
        ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀) ∧
      ∀ p ∈ dyadicPrimes (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀ : ℤ) : ℚ) X.C.P.J).2,
        ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀).toNat.factorization p ≤ 1) :
    (X.rootF q₀ w).prob (fun o => ∃ x, o = .accept x ∧ x.1 = w) =
      max 0 (min 1 (wt (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w) : ℝ)) := by
  classical
  unfold rootF
  rw [if_neg (not_not.2 h1), h2, if_neg (by omega), if_neg (by omega), if_neg (not_not.2 h4),
    if_neg h5, if_neg (not_not.2 h6)]
  exact coin_map_probKey _ _ _

end DescCtx

/-- Every `a₀ ∈ R_{q₀}` passes the filters of the root trial (for `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃`), so it is
accepted after being drawn with probability exactly `X_{a₀}^{(0)}(c̃⁽¹⁾)`. -/
theorem DescCtx.root_pass {C : PolyCtx} (hP : C.P.Spec) (hL : LargeN C.P.N) (hC : C.Hyp)
    {q₀ : ℕ} (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {c c' : C.Vec} (hc : c ∈ C.Bt)
    (hc' : c' ∈ C.Bt) {a : ℤ × ℤ} (ha : a ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    ((DescCtx.mk C c c').rootF q₀ a).prob (fun o => ∃ x, o = .accept x ∧ x.1 = a) = C.X0a a c := by
  classical
  obtain ⟨haB, hgcd, hq1, hq2⟩ := Params.Rq0_facts hq ha
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  have hR := Finset.mem_filter.1 ha
  have hlat : a ∈ C.P.latBoxPrim q₀ (Params.rrat C.g₀ C.g₁ q₀) := hR.1
  obtain ⟨hgN, hwt, hsf⟩ := hR.2
  have hInL : Params.InLam q₀ (Params.rrat C.g₀ C.g₁ q₀) a :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hlat).1).2
  have hqr := (Finset.mem_filter.1 hq).1
  obtain ⟨-, hqp, hqd⟩ := Finset.mem_filter.1 hqr
  have hqg1 : ¬ q₀ ∣ C.g₁ := fun h => hqd (dvd_mul_of_dvd_right h _)
  have hdvd := lam_rrat_dvd hqp hqg1 hInL
  obtain ⟨-, hg0, hg0', hg1, hg1', -, -⟩ := hC.1
  have hN1 : 1 < C.P.N := by have := hP.four_le_N; omega
  -- the rational value
  set n : ℤ := a.1 * C.g₁ - a.2 * C.g₀ with hn
  set z : ℤ := n / q₀ with hz
  have hzz : z = Params.zab C.g₀ C.g₁ q₀ a := rfl
  have hq0 : (0 : ℝ) < q₀ := by
    have : 0 < q₀ := hqp.pos
    exact_mod_cast this
  have hz1 : 1 ≤ z := by
    by_contra h; rw [← hzz] at hwt; unfold wt at hwt; rw [if_neg (by omega)] at hwt
    exact lt_irrefl _ hwt
  have hzG : z ≤ C.P.G := by
    obtain ⟨b1, b2, b3, b4⟩ := Params.box_facts haB
    have hE := Params.E_le hP hL hBq hq2
    have hL2 : (2 : ℝ) ≤ L13 C.P.N 6.9 := by
      unfold L13; have := add_one_le_exp (6.9 * Lambda13 (C.P.N : ℝ)); nlinarith [hL.lam]
    have hEq : (C.P.Efun q₀ : ℝ) ≤ q₀ / 2 := by
      have : (q₀ : ℝ) / L13 C.P.N 6.9 ≤ q₀ / 2 := div_le_div_of_nonneg_left hq0.le (by norm_num) hL2
      linarith
    have hzq : (z : ℝ) * q₀ ≤ n := by
      have := Int.ediv_mul_le n (show (q₀ : ℤ) ≠ 0 by exact_mod_cast hqp.ne_zero)
      exact_mod_cast this
    have hnr : (n : ℝ) = (a.1 : ℝ) * C.g₁ - (a.2 : ℝ) * C.g₀ := by simp [hn]
    have hb0 : (0 : ℝ) ≤ a.2 := by have := (Params.Bq_nonneg haB).2; exact_mod_cast this
    have hg1r : (C.g₁ : ℝ) ≤ 2 * C.P.G := by exact_mod_cast hg1'
    have ha0 : (0 : ℝ) ≤ a.1 := by have := (Params.Bq_nonneg haB).1; exact_mod_cast this
    have h1 : (a.1 : ℝ) * C.g₁ ≤ (q₀ / 2) * (2 * C.P.G) :=
      mul_le_mul (b2.trans hEq) hg1r (by positivity) (by positivity)
    have h2 : (0 : ℝ) ≤ (a.2 : ℝ) * C.g₀ := by positivity
    have : (z : ℝ) * q₀ ≤ C.P.G * q₀ := by nlinarith
    have : (z : ℝ) ≤ C.P.G := le_of_mul_le_mul_right this hq0
    exact_mod_cast this
  have hzS : z ≤ C.P.sqrtHalf := hzG.trans (by exact_mod_cast Params.G_le_sqrtHalf hP hL)
  -- the algebraic values
  obtain ⟨f1lo, f1hi⟩ := C.f_range hP hL hC hBq hq2 haB hc
  obtain ⟨f2lo, f2hi⟩ := C.f_range hP hL hC hBq hq2 haB hc'
  -- tuned pairs
  have hzq : ((z : ℤ) : ℚ) = ((n : ℤ) : ℚ) / q₀ := by
    rw [hz, Int.cast_div hdvd (by exact_mod_cast hqp.ne_zero)]; push_cast; rfl
  have hTr := Params.rat_case hP hL hq1 hq2 haB hg0 hg0' hg1 hg1'
  obtain ⟨hyr, -⟩ := hTr.bounds hP hL
  rw [← hzq] at hyr
  have hTa := Params.root_case hP hL hq1 hq2 haB
  obtain ⟨hya, hua⟩ := hTa.bounds hP hL
  have h5 : ¬ ((C.P.tuned ((z : ℤ) : ℚ) C.P.J).2 < 2 ^ 100 ∨ (C.tuned0 a).2 < 2 ^ 100) := by
    push Not; exact ⟨hyr, hya⟩
  have h6 : 0 < wt (C.P.tuned ((z : ℤ) : ℚ) C.P.J).2 (C.P.tuned ((z : ℤ) : ℚ) C.P.J).1 z ∧
      ∀ p ∈ dyadicPrimes (C.P.tuned ((z : ℤ) : ℚ) C.P.J).2, z.toNat.factorization p ≤ 1 :=
    ⟨hwt, hsf⟩
  have := (DescCtx.mk C c c').rootF_accept_eq q₀ a hgcd hgN hN1
    ⟨hz1, hzS, f1lo, f1hi, f2lo, f2hi⟩ h5 h6
  rw [this]
  have hya' : 2 ^ 100 ≤ (C.tuned0 a).2 := hya
  have hua' : 10 ≤ (C.tuned0 a).1 := hua
  have a1 : wt (C.tuned0 a).2 (C.tuned0 a).1 (C.f c a.1 a.2) ≤ 1 := wt_le_one hya' hua' _
  have hX0 : (0 : ℝ) ≤ (wt (C.tuned0 a).2 (C.tuned0 a).1 (C.f c a.1 a.2) : ℝ) :=
    Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  have hX1 : (wt (C.tuned0 a).2 (C.tuned0 a).1 (C.f c a.1 a.2) : ℝ) ≤ 1 :=
    ((Rat.cast_le (K := ℝ)).2 a1).trans_eq Rat.cast_one
  show max 0 (min 1 (wt (C.tuned0 a).2 (C.tuned0 a).1 (C.f c a.1 a.2) : ℝ)) =
    (wt (C.tuned0 a).2 (C.tuned0 a).1 (C.f c a.1 a.2) : ℝ)
  rw [min_eq_right hX1, max_eq_right hX0]

/-! ### Root cancel steps -/

/-- **Root cancel step (acceptance probability)** (PDF p. 40, at the root): on a locally
good root, for `a₀ ∈ R_{q₀}`, `Pr[accept a₀] ≤ X_{a₀}^{(0)}/Z^{(0)} ≤ 2X_{a₀}^{(0)}/μ_root`. Each
trial draws `a₀` uniformly from `Λ_{q₀,r^{rat}} ∩ B_{q₀}`; every `a₀ ∈ R_{q₀}` passes the filters
and is then accepted with probability `X_{a₀}^{(0)}` (`root_pass`). -/
theorem lemma_4_6_2_root_cancel_acc : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.Bt, ∀ c' ∈ C.Bt,
      (DescCtx.mk C c c').LocGoodRoot q₀ → 0 < C.μroot q₀ →
      ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀, (DescCtx.mk C c c').accRoot q₀ w ≤ 2 * C.X0a w c / C.μroot q₀ := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP hC q₀ hq c hc c' hc' hLG hμ w hw
  subst hCP
  set X := DescCtx.mk C c c' with hX
  set box := C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀) with hbox
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  have hRsub : R ⊆ box := fun a ha => (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
  have hTv := X.valid_rootTrial q₀
  have hwb := hRsub hw
  have hB : (0 : ℝ) < box.card := by exact_mod_cast Finset.card_pos.2 ⟨w, hwb⟩
  have hsum : (∑ a ∈ R, C.X0a a c) / box.card ≤
      ∑ a ∈ R, (X.rootTrial q₀).prob (fun o => ∃ x, o = .accept x ∧ x.1 = a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => le_of_eq ?_
    rw [X.rootTrial_prob_accept q₀ (hRsub ha), DescCtx.root_pass hP hL hC hq hc hc' ha]
  have hpw : (X.rootTrial q₀).prob (fun o => ∃ x, o = .accept x ∧ x.1 = w) ≤
      C.X0a w c / box.card := by
    rw [X.rootTrial_prob_accept q₀ hwb]
    exact div_le_div_of_nonneg_right (X.rootF_accept_le q₀ w) hB.le
  have hX0 : 0 ≤ C.X0a w c := Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  have hZ : C.μroot q₀ / 2 ≤ ∑ a ∈ R, C.X0a a c := hLG
  have hsk := prob_skip_add_acceptKey_le _ hTv Prod.fst R
  refine DescCtx.acc_arith hB hμ hZ hX0 hpw hsum hsk fun hs1 => ?_
  have e : X.accRoot q₀ w = (X.rootOut q₀).prob (fun o => ∃ a, o = .ok a ∧ a.1 = w) := by
    unfold DescCtx.accRoot Dist.prob
    refine Dist.expect_congr fun o _ => ?_
    have : (∃ n, o = .ok (w, n)) ↔ ∃ a : (ℤ × ℤ) × ℤ, o = .ok a ∧ a.1 = w := by
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨(w, n), rfl, rfl⟩
      · rintro ⟨⟨w', n⟩, rfl, rfl⟩; exact ⟨n, rfl⟩
    simp only [this]
  rw [e]
  unfold DescCtx.rootOut
  exact trialLoop_prob_okP_le _ _ hTv _ hs1

/-- Root primes lie in the bucket `I₀ = (Y₁, Y₀]`: `Y₁ < q₀` for `q₀ ∈ (Q₀/2, Q₀]`. -/
theorem Params.Y_one_lt {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    (hq1 : P.Q0 < 2 * q) (hq2 : q ≤ P.Q0) : P.Y 1 < q := by
  have hJ := Params.four_le_J hP hL
  obtain ⟨hY0, -, hY1⟩ := Params.Y_log hP hL (j := 1) (by omega)
  obtain ⟨hBq, hlq1, -⟩ := Params.top_range hP hL hq1 hq2
  have hQn := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨-, hQ1, -⟩ := Params.Q0_facts hP hL
  have hm := (Params.m_facts hP hL).1
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  rw [pow_one] at hY1
  have : log (P.Y 1 : ℝ) < log q := by linarith
  have := (log_lt_log_iff hY0 hq0).1 this
  exact_mod_cast this

/-- **Root cancel step (child count)** (PDF p. 40): the candidate children of the root
are primes `> B` dividing `f₁(a₀) ∈ [1, ½√N]`, so there are at most `log₂ N`. -/
theorem lemma_4_6_2_root_cancel_count : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.Bt, ∀ c' : C.Vec, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      (((DescCtx.mk C c c').rootKids w).length : ℝ) ≤ logb 2 P.N := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP hC q₀ hq c hc c' w hw
  subst hCP
  obtain ⟨haB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  obtain ⟨f1, f2⟩ := C.f_range hP hL hC hBq hq2 haB hc
  have hBge := Params.B_ge hP hL
  have hB1 : 1 ≤ C.P.B := le_trans (Nat.one_le_two_pow) hBge
  have hB2 : (2 : ℝ) ≤ C.P.B := by
    have : 2 ≤ C.P.B := le_trans (by norm_num) hBge
    exact_mod_cast this
  have h1 := DescCtx.childPrimes_length_mul_log_le (C.f c w.1 w.2) C.P.B (C.P.Y 2) 1 hB1
  have hlen : (((DescCtx.mk C c c').rootKids w).length : ℝ) ≤
      (DescCtx.childPrimes (C.f c w.1 w.2) C.P.B (C.P.Y 2) 1).length := by
    unfold DescCtx.rootKids; rw [List.length_map]; exact_mod_cast List.length_filter_le _ _
  have hf1 : (1 : ℝ) ≤ C.f c w.1 w.2 := by exact_mod_cast f1
  have hfN : (C.f c w.1 w.2 : ℝ) ≤ C.P.N := by
    have : C.P.sqrtHalf ≤ C.P.N := by
      unfold Params.sqrtHalf; exact (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    have : (C.f c w.1 w.2) ≤ (C.P.N : ℤ) := f2.trans (by exact_mod_cast this)
    exact_mod_cast this
  have hlogf : log |(C.f c w.1 w.2 : ℝ)| ≤ log C.P.N := by
    rw [abs_of_pos (by linarith)]; exact log_le_log (by linarith) hfN
  have hlB : log 2 ≤ log (C.P.B : ℝ) := log_le_log (by norm_num) hB2
  have hl2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hlogb : logb 2 (C.P.N : ℝ) = log C.P.N / log 2 := rfl
  rw [hlogb, le_div_iff₀ hl2]
  have hl0 : (0 : ℝ) ≤ (DescCtx.childPrimes (C.f c w.1 w.2) C.P.B (C.P.Y 2) 1).length := by
    positivity
  calc (((DescCtx.mk C c c').rootKids w).length : ℝ) * log 2
      ≤ (DescCtx.childPrimes (C.f c w.1 w.2) C.P.B (C.P.Y 2) 1).length * log 2 :=
        mul_le_mul_of_nonneg_right hlen hl2.le
    _ ≤ (DescCtx.childPrimes (C.f c w.1 w.2) C.P.B (C.P.Y 2) 1).length * log C.P.B :=
        mul_le_mul_of_nonneg_left hlB hl0
    _ ≤ log C.P.N := h1.trans hlogf

/-- **Root cancel step (children)** (PDF p. 40, at the root): for a candidate child `k` of
`a₀`, the child's slices are `L̃_N ∩ B̃` cut by `f(a₀) = y` (`p₁ ∣ f(r_{p₁},1)` follows from
`p₁ ∣ f₁(a₀)`, `p₁ ∤ b₀`); for a nice pick with `X_{a₀}^{(0)} > 0` a child whose slices meet
`B̃_core` satisfies the hypotheses of Lemma 4.4(1) (ancestor `q₀ ∈ I₀`; `X_{a₀}^{(0)} > 0` makes
`f₁(a₀)` `y_{2,a₀}`-smooth, so `¬E_sk^{(0)}(a₀)` excludes exceptional and skewed `p₁`; no
cross-divisibility gives `p₁ ∤ f₂(a₀)`). -/
theorem lemma_4_6_2_root_cancel_kid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.LNBt, ∀ c' ∈ C.LNBt, ∀ w : ℤ × ℤ,
      (DescCtx.mk C c c').NiceRoot q₀ w → 0 < C.X0a w c →
      ∀ k ∈ (DescCtx.mk C c c').rootKids w,
        C.slice k .one = C.LNBt.filter (fun d => C.f d w.1 w.2 = C.f c w.1 w.2) ∧
        C.slice k .two = C.LNBt.filter (fun d => C.f d w.1 w.2 = C.f c' w.1 w.2) ∧
        ((C.slice k .one ∩ C.Bcore).Nonempty → (C.slice k .two ∩ C.Bcore).Nonempty →
          C.GoodNode k) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP hC q₀ hq c hc c' hc' w hN hXpos
    k hk
  subst hPN; subst hCP
  obtain ⟨hwR, hnsk, hcross⟩ := hN
  obtain ⟨haB, hgcd, hq1, hq2⟩ := Params.Rq0_facts hq hwR
  have hgN : Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.P.N = 1 := (Finset.mem_filter.1 hwR).2.1
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  have hJ := Params.four_le_J hP hL
  obtain ⟨f1lo, f1hi⟩ := C.f_range hP hL hC hBq hq2 haB (C.LNBt_subset hc)
  obtain ⟨f2lo, f2hi⟩ := C.f_range hP hL hC hBq hq2 haB (C.LNBt_subset hc')
  have hSN : (C.P.sqrtHalf : ℤ) ≤ C.P.N := by
    have : C.P.sqrtHalf ≤ C.P.N := by
      unfold Params.sqrtHalf; exact (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    exact_mod_cast this
  -- the child
  unfold DescCtx.rootKids at hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  obtain ⟨hpc, hpb⟩ := List.mem_filter.1 hp
  have hpb' : ¬ (p : ℤ) ∣ w.2 := of_decide_eq_true hpb
  obtain ⟨hI, hpp, hpd, -, -⟩ := DescCtx.mem_childPrimes.1 hpc
  obtain ⟨hBp, hpY⟩ := Finset.mem_Ioc.1 hI
  have hpd' : (p : ℤ) ∣ C.f c w.1 w.2 := hpd
  refine ⟨?_, ?_, fun hn1 hn2 => ⟨?_, hn1, hn2⟩⟩
  · ext d
    simp only [PolyCtx.slice, Finset.mem_filter, List.mem_singleton, forall_eq, DescCtx.hy,
      DescCtx.fs, DescCtx.vec]
    constructor
    · rintro ⟨hd, h1, -⟩; exact ⟨hd, h1⟩
    · rintro ⟨hd, h1⟩
      exact ⟨hd, h1, fun _ => C.dvd_f_childRes d hpp hpb' (h1 ▸ hpd')⟩
  · ext d
    simp only [PolyCtx.slice, Finset.mem_filter, List.mem_singleton, forall_eq, DescCtx.hy,
      DescCtx.fs, DescCtx.vec]
    constructor
    · rintro ⟨hd, h1, -⟩; exact ⟨hd, h1⟩
    · rintro ⟨hd, h1⟩; exact ⟨hd, h1, fun h => absurd h (by decide)⟩
  -- the hypotheses of Lemma 4.4(1) at the child
  -- smoothness of `f₁(a₀)`
  have hTa := Params.root_case hP hL hq1 hq2 haB
  obtain ⟨hya, hua⟩ := hTa.bounds hP hL
  have hya' : 2 ^ 100 ≤ (C.tuned0 w).2 := hya
  have hua' : 10 ≤ (C.tuned0 w).1 := hua
  have hpy : p ≤ (C.tuned0 w).2 := by
    have hwt : 0 < wt (C.tuned0 w).2 (C.tuned0 w).1 (C.f c w.1 w.2) := Rat.cast_pos.1 hXpos
    have e : C.f c w.1 w.2 = (((C.f c w.1 w.2).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
    rw [e] at hwt
    have hsm := (lemma_3_5_1 _ _ _ hya' hua' hwt).1
    apply hsm p
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by omega⟩
    have : ((p : ℕ) : ℤ) ∣ (((C.f c w.1 w.2).toNat : ℕ) : ℤ) := by rw [← e]; exact hpd'
    exact Int.natCast_dvd_natCast.1 this
  have hpbad : ∀ (h : p ∈ C.P.Qexc ∨ (p : ℤ) ∣ w.2 ∨ p ∣ 1 ∨
      (¬ (p : ℤ) ∣ w.2 ∧ ¬ C.P.NonSkewed p ((w.1 : ZMod p) * (w.2 : ZMod p)⁻¹).val)), False := by
    intro h
    exact hnsk ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBp, hpy⟩, hpp, h⟩, hpd'⟩
  -- buckets
  have hY2 : C.P.Y 2 ≤ C.P.ycap 0 := by
    unfold Params.ycap; rw [show min (0 + 2) C.P.J = 2 by omega]
  obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL (j := 0) hBp (hpY.trans hY2)
  have hbk := Params.bucket_eq hP hL hj'J hj'b
  have hq0b : C.P.InBucket 0 q₀ := ⟨Params.Y_one_lt hP hL hq1 hq2, by rw [Params.Y_zero]; exact hq2⟩
  refine ⟨fun _ => q₀, fun _ => 0, ?_⟩
  have hl1 : ([(w, (DescCtx.mk C c c').fs .one w, (DescCtx.mk C c c').fs .two w)] :
      List HEntry).length
      = 1 := rfl
  refine ⟨?_, hpp, ?_, fun h => hpbad (Or.inl h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show C.P.bucket p < C.P.J; rw [hbk]; exact hj'J
  · show C.P.InBucket (C.P.bucket p) p; rw [hbk]; exact hj'b
  · have := Fact.mk hpp
    exact ZMod.val_lt _
  · by_contra hns
    exact hpbad (Or.inr (Or.inr (Or.inr ⟨hpb', hns⟩)))
  · show 1 ≤ (C.P.J + 1) / 2; omega
  · intro t
    have ht : (t : ℕ) = 0 := by have := t.2; simp only [TNode.toND, hl1] at this; omega
    simp only [TNode.toND, Fin.getElem_fin, ht, List.getElem_cons_zero, DescCtx.hy, Side.other,
      DescCtx.fs, DescCtx.vec]
    refine ⟨by omega, hq0b, haB, hgcd, hgN, by omega, ?_, by omega, ?_, ?_⟩
    · have : C.f c w.1 w.2 ≤ (C.N : ℤ) := f1hi.trans hSN
      omega
    · have : C.f c' w.1 w.2 ≤ (C.N : ℤ) := f2hi.trans hSN
      omega
    · intro hdiv
      have h2 : (p : ℤ) ∣ C.f c' w.1 w.2 := by
        have e : C.f c' w.1 w.2 = (((C.f c' w.1 w.2).toNat : ℕ) : ℤ) :=
          (Int.toNat_of_nonneg (by omega)).symm
        rw [e]; exact Int.natCast_dvd_natCast.2 hdiv
      exact hcross p hpp hBp hpY hpb' ⟨hpd', h2⟩
  · intro t₁ t₂ h
    have h1 := t₁.2; have h2 := t₂.2
    simp only [TNode.toND, hl1] at h1 h2
    omega
  · intro t _
    show 0 + 2 ≤ C.P.bucket p
    rw [hbk]; exact hj'
  · intro hdvd
    have hR : (TNode.toND C.P ⟨.one, p, DescCtx.childRes p w,
        [(w, (DescCtx.mk C c c').fs .one w, (DescCtx.mk C c c').fs .two w)]⟩
        (fun _ => q₀) (fun _ => 0)).anc.Ranc = 1 := by
      unfold AncestorData.Ranc
      refine Finset.prod_eq_one fun t₁ _ => Finset.prod_eq_one fun t₂ _ => ?_
      have h1 := t₁.2; have h2 := t₂.2
      simp only [NodeData.anc, TNode.toND, hl1] at h1 h2
      rw [if_neg]
      intro hlt
      have : (t₁ : ℕ) < t₂ := hlt
      omega
    rw [hR] at hdvd
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hdvd)

/-! ### Invariance under equal values at `a₀` -/

theorem DescCtx.niceRoot_congr {C : PolyCtx} {c c' d d' : C.Vec} (q₀ : ℕ) (w : ℤ × ℤ)
    (h1 : C.f d w.1 w.2 = C.f c w.1 w.2) (h2 : C.f d' w.1 w.2 = C.f c' w.1 w.2) :
    (DescCtx.mk C d d').NiceRoot q₀ w ↔ (DescCtx.mk C c c').NiceRoot q₀ w := by
  simp only [DescCtx.NiceRoot, PolyCtx.Esk0, DescCtx.fs, DescCtx.vec, h1, h2]

theorem DescCtx.rootKids_congr {C : PolyCtx} {c c' d d' : C.Vec} (w : ℤ × ℤ)
    (h1 : C.f d w.1 w.2 = C.f c w.1 w.2) (h2 : C.f d' w.1 w.2 = C.f c' w.1 w.2) :
    (DescCtx.mk C d d').rootKids w = (DescCtx.mk C c c').rootKids w := by
  simp only [DescCtx.rootKids, DescCtx.fs, DescCtx.vec, h1, h2]

theorem PolyCtx.X0a_congr (C : PolyCtx) {c d : C.Vec} (w : ℤ × ℤ)
    (h : C.f d w.1 w.2 = C.f c w.1 w.2) : C.X0a w d = C.X0a w c := by
  unfold PolyCtx.X0a; rw [h]

/-! ### Assembly -/

/-- **Tree step (one telescoping level at the root)** (PDF p. 40): if the children
`k` satisfying the hypotheses of Lemma 4.4(1) have conditional (history-slice) mass `≤ K`, then
the root level has mass `≤ 3 log₂ N · K`. Condition on `(f₁(a₀), f₂(a₀))`: the children are
determined, nice picks give `GoodNode` children (or a child slice missing `B̃_core`),
`Pr[accept a₀] ≤ 2X_{a₀}/μ_root` on locally good roots with `X_{a₀}` constant on the slice, at most
`log₂ N` children, and `∑_{a₀} 2E[X_{a₀}]/μ_root ≤ 2(1 + e^{−26(ln ln N)²}) < 3` (Lemma 4.4(2)). -/
theorem lemma_4_6_2_tree_root_cancel (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ∀ (φ : TNode → C.Vec → C.Vec → ℝ) (K : ℝ), 0 ≤ K → (∀ k c₁ c₂, 0 ≤ φ k c₁ c₂) →
      (∀ k, C.GoodNode k →
        C.E2 (C.slice k .one) (C.slice k .two) (fun c₁ c₂ => C.core c₁ c₂ * φ k c₁ c₂) ≤ K) →
      C.E2 C.LNBt C.LNBt (fun c₁ c₂ =>
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootStep q₀ (fun k => φ k c₁ c₂)) ≤
        3 * logb 2 P.N * K := by
  classical
  have H := (lemma_4_6_2_root_cancel_acc.and lemma_4_6_2_root_cancel_count).and
    (lemma_4_6_2_root_cancel_kid.and ((lemma_4_4_2 hC).and (lemma_4_6_2_cancel_numeric.and
      (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩))))
  refine H.mono fun P _ ⟨⟨hacc, hcnt⟩, hkid, h442, hnum, hN3⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀ φ K hK hφ hgood
  subst hCP
  set U := C.LNBt with hU
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  set Lg := logb 2 (C.P.N : ℝ) with hLg
  have hLg0 : 0 ≤ Lg := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N))
  obtain ⟨hμ, hmom⟩ := h442 C rfl hHyp hg q₀ hq₀
  obtain ⟨hfirst, -, -⟩ := hmom true
  simp only [ite_true] at hfirst
  set μ := C.μroot q₀ with hμdef
  have hμpos : 0 < μ := lt_of_lt_of_le (exp_pos _) hμ
  -- the weight `X_{a₀}^{(0)}(c̃⁽¹⁾)` and the children term
  let Xw : ℤ × ℤ → C.Vec → C.Vec → ℝ := fun w c _ => C.X0a w c
  let Ψ : ℤ × ℤ → C.Vec → C.Vec → ℝ := fun w c c' =>
    if (DescCtx.mk C c c').NiceRoot q₀ w ∧ 0 < C.X0a w c then
      (((DescCtx.mk C c c').rootKids w).map fun k => C.core c c' * φ k c c').sum else 0
  have hXw0 : ∀ w c c', 0 ≤ Xw w c c' := fun w c c' => Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  have hΨ0 : ∀ w c c', 0 ≤ Ψ w c c' := fun w c c' => by
    simp only [Ψ]; split_ifs
    · exact DescCtx.list_sum_map_nonneg (fun k => mul_nonneg (C.core_nonneg c c') (hφ k c c')) _
    · exact le_rfl
  -- first moments (Lemma 4.4(2) under `P_Lap`)
  have hXmom : ∀ w ∈ R, C.E2 U U (Xw w) ≤ (1 + exp (-26 * C.P.llN ^ 2)) * C.ν0 w := by
    intro w hw
    by_cases hZ : C.Z0 U = 0
    · rw [C.E2_of_Z0_eq_zero (Or.inl hZ)]
      exact mul_nonneg (by positivity) (PolyCtx.nu_nonneg _ _ _)
    · have e : Xw w = fun c _ => C.X0a w c := rfl
      rw [e, C.E2_left hZ]; exact hfirst w hw
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U, ∀ c' ∈ U,
      C.core c c' * (DescCtx.mk C c c').rootStep q₀ (fun k => φ k c c') ≤
        ∑ w ∈ R, 2 / μ * (Xw w c c' * Ψ w c c') := by
    intro c hc c' hc'
    set X := DescCtx.mk C c c' with hX
    have hR0 : 0 ≤ ∑ w ∈ R, 2 / μ * (Xw w c c' * Ψ w c c') := Finset.sum_nonneg fun w _ =>
      mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
    unfold DescCtx.rootStep
    by_cases hLG : X.LocGoodRoot q₀
    swap
    · rw [if_neg hLG, mul_zero]; exact hR0
    rw [if_pos hLG, Finset.mul_sum]
    calc _ ≤ ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
          (if w ∈ R then 2 / μ * (Xw w c c' * Ψ w c c') else 0) :=
          Finset.sum_le_sum fun w _ => by
            by_cases hN : X.NiceRoot q₀ w
            · have hwR : w ∈ R := hN.1
              rw [if_pos hN, if_pos hwR]
              have ha := hacc C rfl hHyp q₀ hq₀ c (C.LNBt_subset hc) c' (C.LNBt_subset hc') hLG
                hμpos w hwR
              have hS0 := DescCtx.list_sum_map_nonneg (fun k => hφ k c c') (X.rootKids w)
              have hcs := mul_nonneg (C.core_nonneg c c') hS0
              by_cases hXp : 0 < C.X0a w c
              · have hΨw : Ψ w c c' = C.core c c' * ((X.rootKids w).map fun k => φ k c c').sum := by
                  simp only [Ψ, ← hX, if_pos (And.intro hN hXp), List.sum_map_mul_left]
                rw [hΨw]
                have ha' : X.accRoot q₀ w ≤ 2 / μ * Xw w c c' := by
                  calc X.accRoot q₀ w ≤ 2 * C.X0a w c / μ := ha
                    _ = 2 / μ * Xw w c c' := by simp only [Xw]; ring
                calc C.core c c' * (X.accRoot q₀ w * ((X.rootKids w).map fun k => φ k c c').sum)
                    = X.accRoot q₀ w * (C.core c c' *
                        ((X.rootKids w).map fun k => φ k c c').sum) := by
                      ring
                  _ ≤ 2 / μ * Xw w c c' * (C.core c c' *
                      ((X.rootKids w).map fun k => φ k c c').sum) :=
                      mul_le_mul_of_nonneg_right ha' hcs
                  _ = _ := by ring
              · have h0 : C.X0a w c = 0 := le_antisymm (not_lt.1 hXp) (hXw0 w c c')
                have hle : X.accRoot q₀ w ≤ 0 := by
                  have := ha; rw [h0, mul_zero, zero_div] at this; exact this
                have hacc0 : X.accRoot q₀ w = 0 := le_antisymm hle (X.accRoot_nonneg q₀ w)
                rw [hacc0, zero_mul, mul_zero]
                exact mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
            · rw [if_neg hN, mul_zero, mul_zero]
              split_ifs
              · exact mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
              · exact le_rfl
      _ = ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀) ∩ R, 2 / μ * (Xw w c c' * Ψ w c c') :=
          Finset.sum_ite_mem _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
  -- Step 2: conditioning on `(f(a₀), f'(a₀))`
  have htower : ∀ w ∈ R, C.E2 U U (fun c c' => Xw w c c' * Ψ w c c') ≤
      (Lg * K) * C.E2 U U (Xw w) := by
    intro w hw
    refine C.E2_tower U U (fun d => C.f d w.1 w.2) (Xw w) (Ψ w) (Lg * K)
      (fun c _ c' _ => hXw0 w c c') ?_ ?_
    · intro c _ c' _ d _ d' _ h1 _
      exact C.X0a_congr w h1
    · intro c hc c' hc'
      set X := DescCtx.mk C c c' with hX
      set F1 := U.filter fun d => C.f d w.1 w.2 = C.f c w.1 w.2 with hF1
      set F2 := U.filter fun d => C.f d w.1 w.2 = C.f c' w.1 w.2 with hF2
      have hcond : ∀ d ∈ F1, ∀ d' ∈ F2,
          ((DescCtx.mk C d d').NiceRoot q₀ w ∧ 0 < C.X0a w d) ↔
            (X.NiceRoot q₀ w ∧ 0 < C.X0a w c) := by
        intro d hd d' hd'
        have h1 := (Finset.mem_filter.1 hd).2
        have h2 := (Finset.mem_filter.1 hd').2
        rw [DescCtx.niceRoot_congr q₀ w h1 h2, C.X0a_congr w h1]
      by_cases hN : X.NiceRoot q₀ w ∧ 0 < C.X0a w c
      · have hle : C.E2 F1 F2 (Ψ w) ≤ C.E2 F1 F2 (fun d d' =>
            ((X.rootKids w).map fun k => C.core d d' * φ k d d').sum) := by
          refine C.E2_mono fun d hd d' hd' => le_of_eq ?_
          have h1 := (Finset.mem_filter.1 hd).2
          have h2 := (Finset.mem_filter.1 hd').2
          simp only [Ψ, if_pos ((hcond d hd d' hd').2 hN), DescCtx.rootKids_congr w h1 h2, ← hX]
        refine hle.trans ?_
        rw [C.E2_list_sum]
        have hk : ∀ k ∈ X.rootKids w,
            C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤ K := by
          intro k hk
          obtain ⟨e1, e2, hgk⟩ := hkid C rfl hHyp q₀ hq₀ c hc c' hc' w hN.1 hN.2 k hk
          by_cases hn1 : (C.slice k .one ∩ C.Bcore).Nonempty
          · by_cases hn2 : (C.slice k .two ∩ C.Bcore).Nonempty
            · have := hgood k (hgk hn1 hn2)
              rw [e1, e2] at this; exact this
            · refine (C.E2_mono fun d _ d' hd' => ?_).trans (le_of_eq (C.E2_zero_fun F1 F2))
                |>.trans hK
              have : d' ∉ C.Bcore := fun hb => hn2 ⟨d', Finset.mem_inter.2 ⟨e2 ▸ hd', hb⟩⟩
              simp [PolyCtx.core, this]
          · refine (C.E2_mono fun d hd d' _ => ?_).trans (le_of_eq (C.E2_zero_fun F1 F2))
              |>.trans hK
            have : d ∉ C.Bcore := fun hb => hn1 ⟨d, Finset.mem_inter.2 ⟨e1 ▸ hd, hb⟩⟩
            simp [PolyCtx.core, this]
        have hlen := hcnt C rfl hHyp q₀ hq₀ c (C.LNBt_subset hc) c' w hN.1.1
        have hsum : ∀ l : List TNode,
            (∀ k ∈ l, C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤ K) →
            (l.map fun k => C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d')).sum ≤
              l.length * K := by
          intro l hl
          induction l with
          | nil => simp
          | cons k l ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
            have := hl k List.mem_cons_self
            have := ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')
            linarith
        calc _ ≤ ((X.rootKids w).length : ℝ) * K := hsum _ hk
          _ ≤ Lg * K := mul_le_mul_of_nonneg_right hlen hK
      · refine (C.E2_mono fun d hd d' hd' => ?_).trans
          ((le_of_eq (C.E2_zero_fun F1 F2)).trans (mul_nonneg hLg0 hK))
        have hn : ¬ ((DescCtx.mk C d d').NiceRoot q₀ w ∧ 0 < C.X0a w d) :=
          fun h => hN ((hcond d hd d' hd').1 h)
        simp only [Ψ, if_neg hn, le_refl]
  -- assembly
  set e := exp (-26 * C.P.llN ^ 2) with he
  have hνsum : ∑ w ∈ R, C.ν0 w = μ := rfl
  calc C.E2 U U (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootStep q₀ (fun k => φ k c₁ c₂))
      ≤ C.E2 U U (fun c c' => ∑ w ∈ R, 2 / μ * (Xw w c c' * Ψ w c c')) := C.E2_mono hpt
    _ = ∑ w ∈ R, 2 / μ * C.E2 U U (fun c c' => Xw w c c' * Ψ w c c') := by
        rw [C.E2_sum]
        exact Finset.sum_congr rfl fun w _ => C.E2_const_mul _ _ _ _
    _ ≤ ∑ w ∈ R, 2 / μ * ((Lg * K) * ((1 + e) * C.ν0 w)) :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          ((htower w hw).trans (mul_le_mul_of_nonneg_left (hXmom w hw) (mul_nonneg hLg0 hK)))
          (by positivity)
    _ = 2 * (1 + e) * (Lg * K) / μ * ∑ w ∈ R, C.ν0 w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    _ = 2 * (1 + e) * (Lg * K) := by rw [hνsum]; field_simp
    _ ≤ 3 * (Lg * K) := mul_le_mul_of_nonneg_right hnum (mul_nonneg hLg0 hK)
    _ = 3 * logb 2 C.P.N * K := by ring

/-! ### The bad root (`tree_root_bad`) -/

namespace DescCtx
variable (X : DescCtx)

/-- An accepted root pair lies in `R_{q₀}`: the filters of the root trial are those of `R_{q₀}`
(`gcd(a₀, b₀) = 1`, `gcd(a₀g₁ − b₀g₀, N) = 1` since `1 < g* < N` splits and `g* = N` skips,
`w̃(n_rat) > 0`, `n_rat` squarefree on `P(y*)`). -/
theorem rootTrial_accR (hN : X.C.P.N ≠ 0) (q₀ : ℕ) :
    (X.rootTrial q₀).All fun o => ∀ x, o = .accept x → x.1 ∈ X.C.P.Rq0 X.C.g₀ X.C.g₁ q₀ := by
  classical
  unfold rootTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure (by intro a ha; cases ha)) fun _ => ?_
  refine Dist.all_bind_supp fun w hw => ?_
  have hw' := Dist.supp_uniform hw
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | exact Dist.all_pure (by intro a ha; cases ha)
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · intro a ha; cases ha
  · intro a ha; cases ha
    have hpos : 0 < Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N :=
      Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hN)
    have hle : Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N ≤ X.C.P.N :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.gcd_dvd_right _ _)
    have hg1 : Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = 1 := by omega
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hw', not_not.1 h1⟩, hg1, h6⟩

/-- `Pr[the root accepts a₀] = 0` for `a₀ ∉ R_{q₀}`. -/
theorem accRoot_eq_zero (hN : X.C.P.N ≠ 0) (q₀ : ℕ) {w : ℤ × ℤ}
    (hw : w ∉ X.C.P.Rq0 X.C.g₀ X.C.g₁ q₀) : X.accRoot q₀ w = 0 := by
  unfold accRoot rootOut
  exact prob_zero_of_all (all_trialLoop_ok _ (X.rootTrial_accR hN q₀))
    fun o ho ⟨n, hn⟩ => hw (ho _ hn)

end DescCtx

namespace PolyCtx
variable (C : PolyCtx)

/-- The primes `p ∈ (B, Y₂]` with `p ∤ b₀` dividing `f_{c̃}(a₀)`. -/
noncomputable def crossP (w : ℤ × ℤ) (c : C.Vec) : Finset ℕ :=
  (Finset.Ioc C.P.B (C.P.Y 2)).filter fun p =>
    p.Prime ∧ (p : ℤ) ∣ C.f c w.1 w.2 ∧ ¬ (p : ℤ) ∣ w.2

/-- `{c̃ ∈ B̃ : p ∣ f_{c̃}(a₀)}`. -/
noncomputable def divF (p : ℕ) (w : ℤ × ℤ) : Finset C.Vec :=
  C.Bt.filter fun c => (p : ℤ) ∣ C.f c w.1 w.2

/-- The number of cross-divisibility primes at `a₀`: `p ∈ (B, Y₂]`, `p ∤ b₀`,
`p ∣ f_{c̃⁽¹⁾}(a₀)` and `p ∣ f_{c̃⁽²⁾}(a₀)`. -/
noncomputable def crossInd (w : ℤ × ℤ) (c c' : C.Vec) : ℝ :=
  ∑ p ∈ Finset.Ioc C.P.B (C.P.Y 2),
    (if p ∈ C.crossP w c then 1 else 0) * (if c' ∈ C.divF p w then 1 else 0)

theorem crossInd_nonneg (w : ℤ × ℤ) (c c' : C.Vec) : 0 ≤ C.crossInd w c c' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

theorem one_le_crossInd {w : ℤ × ℤ} {c c' : C.Vec} (hc' : c' ∈ C.Bt) {p : ℕ} (hp : p.Prime)
    (hB : C.P.B < p) (hY : p ≤ C.P.Y 2) (hb : ¬ (p : ℤ) ∣ w.2) (h1 : (p : ℤ) ∣ C.f c w.1 w.2)
    (h2 : (p : ℤ) ∣ C.f c' w.1 w.2) : 1 ≤ C.crossInd w c c' := by
  have hmem : p ∈ Finset.Ioc C.P.B (C.P.Y 2) := Finset.mem_Ioc.2 ⟨hB, hY⟩
  have hterm : (if p ∈ C.crossP w c then (1 : ℝ) else 0) * (if c' ∈ C.divF p w then 1 else 0)
      = 1 := by
    have hm1 : p ∈ C.crossP w c := Finset.mem_filter.2 ⟨hmem, hp, h1, hb⟩
    have hm2 : c' ∈ C.divF p w := Finset.mem_filter.2 ⟨hc', h2⟩
    rw [if_pos hm1, if_pos hm2, one_mul]
  calc (1 : ℝ) = _ := hterm.symm
    _ ≤ C.crossInd w c c' :=
      Finset.single_le_sum (f := fun p => (if p ∈ C.crossP w c then (1 : ℝ) else 0) *
          (if c' ∈ C.divF p w then 1 else 0))
        (fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) hmem

/-- At most `log₂ N` cross-divisibility candidates: they are distinct primes dividing
`f_{c̃}(a₀) ∈ [1, ½√N]`. -/
theorem crossP_card_le (hP : C.P.Spec) (hL : LargeN C.P.N) (hC : C.Hyp) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {c : C.Vec} (hc : c ∈ C.Bt) : ((C.crossP w c).card : ℝ) ≤ logb 2 C.P.N := by
  obtain ⟨haB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  obtain ⟨f1, f2⟩ := C.f_range hP hL hC hBq hq2 haB hc
  set n := (C.f c w.1 w.2).natAbs with hn
  have hnf : (n : ℤ) = C.f c w.1 w.2 := Int.natAbs_of_nonneg (by omega)
  have hn0 : n ≠ 0 := by omega
  have hsub : C.crossP w c ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨-, hpp, hpd, -⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hpd, hn0⟩
  have h1 : 2 ^ (C.crossP w c).card ≤ ∏ p ∈ C.crossP w c, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Finset.mem_filter.1 hp).2.1.two_le
  have h2 : ∏ p ∈ C.crossP w c, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n))
  have hsN : C.P.sqrtHalf ≤ C.P.N := by
    unfold Params.sqrtHalf; exact (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hnN : n ≤ C.P.N := by omega
  have h3 : (2 : ℝ) ^ (C.crossP w c).card ≤ C.P.N := by exact_mod_cast (h1.trans h2).trans hnN
  rw [logb, le_div_iff₀ (log_pos one_lt_two)]
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this

/-- `E[X_{a₀}^{(0)}(c̃⁽¹⁾) · #cross(a₀)] ≤ ε · Lg · E[X_{a₀}^{(0)}]` when each
`P(p ∣ f_{c̃⁽²⁾}(a₀)) ≤ ε` and there are at most `Lg` candidates (independence of
`c̃⁽¹⁾, c̃⁽²⁾`). -/
theorem E2_X0a_crossInd_le (U : Finset C.Vec) (w : ℤ × ℤ) {ε Lg : ℝ} (hε : 0 ≤ ε)
    (hcr : ∀ p : ℕ, p.Prime → C.P.B < p → p ≤ C.P.Y 2 → ¬ (p : ℤ) ∣ w.2 →
      C.P0 U (C.divF p w) ≤ ε)
    (hcard : ∀ c ∈ U, ((C.crossP w c).card : ℝ) ≤ Lg) :
    C.E2 U U (fun c c' => C.X0a w c * C.crossInd w c c') ≤ ε * Lg * C.E0 U (C.X0a w) := by
  classical
  have hX0 : ∀ c, 0 ≤ C.X0a w c := fun c => Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  set I := Finset.Ioc C.P.B (C.P.Y 2) with hI
  let φ : ℕ → C.Vec → ℝ := fun p c => C.X0a w c * (if p ∈ C.crossP w c then 1 else 0)
  have hφ0 : ∀ p c, 0 ≤ φ p c := fun p c =>
    mul_nonneg (hX0 c) (by split_ifs <;> norm_num)
  have e1 : (fun c c' => C.X0a w c * C.crossInd w c c') =
      fun c c' => ∑ p ∈ I, φ p c * (if c' ∈ C.divF p w then 1 else 0) := by
    funext c c'
    unfold crossInd
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by simp only [φ]; ring
  rw [e1, C.E2_sum]
  have e2 : ∀ p, C.E2 U U (fun c c' => φ p c * (if c' ∈ C.divF p w then 1 else 0)) =
      C.E0 U (φ p) * C.P0 U (C.divF p w) := by
    intro p; rw [C.E2_mul, C.E0_ind]
  simp only [e2]
  have hcnt : ∀ c, ∑ p ∈ I, (if p ∈ C.crossP w c then (1 : ℝ) else 0) = (C.crossP w c).card := by
    intro c
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (show C.crossP w c ⊆
        I from Finset.filter_subset _ _),
      Finset.sum_const,
      nsmul_eq_mul, mul_one]
  calc ∑ p ∈ I, C.E0 U (φ p) * C.P0 U (C.divF p w) ≤ ∑ p ∈ I, C.E0 U (φ p) * ε := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hpp : p.Prime ∧ ¬ (p : ℤ) ∣ w.2
        · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hp
          exact mul_le_mul_of_nonneg_left (hcr p hpp.1 h1 h2 hpp.2)
            (C.E0_nonneg fun c _ => hφ0 p c)
        · have : φ p = fun _ => 0 := by
            funext c; simp only [φ]; rw [if_neg, mul_zero]; intro hm
            obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hm; exact hpp ⟨h1, h3⟩
          rw [this, C.E0_zero_fun, zero_mul, zero_mul]
    _ = ε * C.E0 U (fun c => C.X0a w c * ((C.crossP w c).card : ℝ)) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [← C.E0_sum]
        congr 1; funext c
        simp only [φ]; rw [← Finset.mul_sum, hcnt]
    _ ≤ ε * (Lg * C.E0 U (C.X0a w)) := by
        refine mul_le_mul_of_nonneg_left ?_ hε
        rw [← C.E0_const_mul]
        exact C.E0_mono fun c hc => by
          rw [mul_comm Lg]; exact mul_le_mul_of_nonneg_left (hcard c hc) (hX0 c)
    _ = _ := by ring

end PolyCtx

open Classical in
/-- Pointwise bound for the bad root: `1_{B̃²_core} rootBad ≤ 1_{Z^{(0)} < μ/2} + T₀ +
∑_{a₀ ∈ R_{q₀}} (2/μ)(X_{a₀}1_{E_sk^{(0)}(a₀)} + X_{a₀} · #cross(a₀))`. -/
theorem DescCtx.rootBad_pt {C : PolyCtx} {q₀ : ℕ} {c c' : C.Vec} (hc' : c' ∈ C.Bt) {T : ℝ}
    (hμ : 0 < C.μroot q₀) (hT0 : 0 ≤ T) (hns : C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀))
    (hT : (DescCtx.mk C c c').LocGoodRoot q₀ →
      ((DescCtx.mk C c c').rootOut q₀).prob (fun o => o = .fail) ≤ T)
    (hacc : (DescCtx.mk C c c').LocGoodRoot q₀ → ∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀,
      (DescCtx.mk C c c').accRoot q₀ w ≤ 2 * C.X0a w c / C.μroot q₀)
    (hzero : ∀ w ∉ C.P.Rq0 C.g₀ C.g₁ q₀, (DescCtx.mk C c c').accRoot q₀ w = 0) :
    C.core c c' * (DescCtx.mk C c c').rootBad q₀ ≤
      ((if C.Zroot q₀ c < C.μroot q₀ / 2 then 1 else 0) + T) +
        ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, (2 / C.μroot q₀ * (if C.Esk0 w c then C.X0a w c else 0) +
          2 / C.μroot q₀ * (C.X0a w c * C.crossInd w c c')) := by
  set X := DescCtx.mk C c c' with hX
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  set μ := C.μroot q₀ with hμd
  have hX0 : ∀ w, 0 ≤ C.X0a w c := fun w => Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  have hterm0 : ∀ w, 0 ≤ 2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
      2 / μ * (C.X0a w c * C.crossInd w c c') := fun w =>
    add_nonneg (mul_nonneg (by positivity) (by split_ifs; exacts [hX0 w, le_rfl]))
      (mul_nonneg (by positivity) (mul_nonneg (hX0 w) (C.crossInd_nonneg w c c')))
  have hS0 := Finset.sum_nonneg fun w (_ : w ∈ R) => hterm0 w
  have hcore1 : C.core c c' ≤ 1 := by unfold PolyCtx.core; split_ifs <;> norm_num
  refine (mul_le_of_le_one_left (X.rootBad_nonneg q₀) hcore1).trans ?_
  unfold DescCtx.rootBad
  by_cases hLG : X.LocGoodRoot q₀
  swap
  · rw [if_neg hLG, if_pos (not_le.1 hLG)]; linarith
  rw [if_pos hLG, if_pos hns, zero_add, if_neg (not_lt.2 hLG), zero_add]
  have hbox : ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
      X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) ≤
      ∑ w ∈ R, (2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
          2 / μ * (C.X0a w c * C.crossInd w c c')) := by
    calc _ ≤ ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
          (if w ∈ R then 2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
            2 / μ * (C.X0a w c * C.crossInd w c c') else 0) :=
          Finset.sum_le_sum fun w _ => by
            by_cases hwR : w ∈ R
            · rw [if_pos hwR]
              by_cases hN : X.NiceRoot q₀ w
              · rw [if_pos hN, mul_zero]; exact hterm0 w
              · rw [if_neg hN, mul_one]
                have ha : X.accRoot q₀ w ≤ 2 / μ * C.X0a w c := by
                  have := hacc hLG w hwR
                  calc X.accRoot q₀ w ≤ 2 * C.X0a w c / μ := this
                    _ = _ := by ring
                have hc0 : 0 ≤ 2 / μ * (C.X0a w c * C.crossInd w c c') :=
                  mul_nonneg (by positivity) (mul_nonneg (hX0 w) (C.crossInd_nonneg w c c'))
                by_cases hE : C.Esk0 w c
                · rw [if_pos hE]; linarith
                · have hex : ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.Y 2 ∧ ¬ (p : ℤ) ∣ w.2 ∧
                      (p : ℤ) ∣ C.f c w.1 w.2 ∧ (p : ℤ) ∣ C.f c' w.1 w.2 := by
                    by_contra hno
                    exact hN ⟨hwR, hE, fun p hp hB hY hb hpq =>
                      hno ⟨p, hp, hB, hY, hb, hpq.1, hpq.2⟩⟩
                  obtain ⟨p, hp, hB, hY, hb, h1, h2⟩ := hex
                  have h1c := C.one_le_crossInd hc' hp hB hY hb h1 h2
                  rw [if_neg hE, mul_zero, zero_add]
                  calc X.accRoot q₀ w ≤ 2 / μ * C.X0a w c := ha
                    _ ≤ 2 / μ * (C.X0a w c * C.crossInd w c c') :=
                      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hX0 w) h1c)
                        (by positivity)
            · rw [if_neg hwR, hzero w hwR, zero_mul]
      _ = ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀) ∩ R,
          (2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
            2 / μ * (C.X0a w c * C.crossInd w c c')) := Finset.sum_ite_mem _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun w _ _ => hterm0 w
  linarith [hT hLG]

/-- A trial of the root step after the uniform draw never returns `FAIL`. -/
theorem DescCtx.rootF_nofail (X : DescCtx) (q₀ : ℕ) (a : ℤ × ℤ) :
    (X.rootF q₀ a).All fun o => o ≠ .fail := by
  classical
  unfold DescCtx.rootF
  split_ifs
  all_goals first
    | exact Dist.all_pure (by intro h; cases h)
    | exact Dist.all_map fun t => by cases t <;> simp

/-- **Root bad step (one trial)** (PDF pp. 38, 40, at the root): on a locally good root, each
trial accepts with probability `≥ (μ_root/2)/⌈E_{q₀}²/(31q₀)⌉`: `Λ_{q₀,r^{rat}} ∩ B_{q₀}` is
nonempty, a trial never returns `FAIL`, and a trial skips with probability
`≤ 1 − (L_N(1/3, 2.80)/2)/⌈E_{q₀}²/(31q₀)⌉`. -/
theorem lemma_4_6_2_root_skip : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.Bt, ∀ c' ∈ C.Bt,
      (DescCtx.mk C c c').LocGoodRoot q₀ → L13 P.N 2.80 ≤ C.μroot q₀ →
      (P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀)).Nonempty ∧
      0 < (⌈(P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) ∧
      ((DescCtx.mk C c c').rootTrial q₀).prob (fun o => o = .fail) = 0 ∧
      ((DescCtx.mk C c c').rootTrial q₀).prob (fun o => o = .skip) ≤
        1 - L13 (P.N : ℝ) 2.80 / 2 / (⌈(P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) := by
  classical
  obtain ⟨C0, h362⟩ := lemma_3_6_2
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine (h362.and hLN).mono fun P hP ⟨h36, hL⟩ => ?_
  intro C hCP hC q₀ hq c hc c' hc' hLG hμ
  subst hCP
  set X := DescCtx.mk C c c' with hX
  set box := C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀) with hbox
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  obtain ⟨hqr, hrg⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqI, hqp, -⟩ := Finset.mem_filter.1 hqr
  have hqI' := Finset.mem_Ioc.1 hqI
  have hq1 : C.P.Q0 < 2 * q₀ := by omega
  have hq2 : q₀ ≤ C.P.Q0 := hqI'.2
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  haveI : NeZero q₀ := ⟨hqp.ne_zero⟩
  have hrlt : Params.rrat C.g₀ C.g₁ q₀ < q₀ := by
    unfold Params.rrat; exact ZMod.val_lt _
  have hcard : (box.card : ℝ) ≤ (C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀) :=
    (h36 q₀ _ hqp hBq hq2 hrlt hrg.1).2.1  -- UNCHECKED: hrg.1 on the def RationallyGood
  have hRsub : R ⊆ box := fun a ha => (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
  have hμpos : 0 < C.μroot q₀ := lt_of_lt_of_le (exp_pos _) hμ
  have hZ : C.μroot q₀ / 2 ≤ ∑ a ∈ R, C.X0a a c := hLG
  have hRne : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hZ
    linarith
  have hne : box.Nonempty := hRne.mono hRsub
  have hB : (0 : ℝ) < box.card := by exact_mod_cast Finset.card_pos.2 hne
  have hKpos : 0 < (⌈(C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) := by
    have h1 : 0 < (C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀) := lt_of_lt_of_le hB hcard
    exact_mod_cast Nat.ceil_pos.2 h1
  have hBK : (box.card : ℝ) ≤ (⌈(C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) :=
    hcard.trans (Nat.le_ceil _)
  have hTv := X.valid_rootTrial q₀
  have hfail : (X.rootTrial q₀).prob (fun o => o = .fail) = 0 := by
    rw [DescCtx.rootTrial_eq, if_neg (not_not.2 hne)]
    unfold Dist.prob
    rw [Dist.expect_bind, Dist.expect_uniform]
    have hz : ∀ a ∈ box,
        (X.rootF q₀ a).expect (fun o => if o = .fail then (1 : ℝ) else 0) = 0 := by
      intro a _
      have := DescCtx.prob_zero_of_all (X.rootF_nofail q₀ a)
        (Q := fun o => o = .fail) (fun o h ho => h ho)
      unfold Dist.prob at this; exact this
    rw [Finset.sum_eq_zero hz, zero_div]
  have hsum : (∑ a ∈ R, C.X0a a c) / box.card ≤
      ∑ a ∈ R, (X.rootTrial q₀).prob (fun o => ∃ x, o = .accept x ∧ x.1 = a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => le_of_eq ?_
    rw [X.rootTrial_prob_accept q₀ (hRsub ha), DescCtx.root_pass hP hL hC hq hc hc' ha]
  have hsk := prob_skip_add_acceptKey_le _ hTv Prod.fst R
  have hL2 : L13 (C.P.N : ℝ) 2.80 / 2 ≤ ∑ a ∈ R, C.X0a a c := by linarith
  have hchain : L13 (C.P.N : ℝ) 2.80 / 2 / (⌈(C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) ≤
      (∑ a ∈ R, C.X0a a c) / box.card :=
    (div_le_div_of_nonneg_left (div_nonneg (exp_pos _).le (by norm_num)) hB hBK).trans
      (div_le_div_of_nonneg_right hL2 hB.le)
  have hs : (X.rootTrial q₀).prob (fun o => o = .skip) ≤
      1 - L13 (C.P.N : ℝ) 2.80 / 2 / (⌈(C.P.Efun q₀ : ℝ) ^ 2 / (31 * q₀)⌉₊ : ℝ) := by
    linarith
  exact ⟨hne, hKpos, hfail, hs⟩


/-- **Root bad step (timeout)** (PDF pp. 38, 40, at the root): on a locally good
root, each trial accepts with probability `≥ ∑_{a₀ ∈ R_{q₀}} X_{a₀}^{(0)}/|Λ_{q₀,r^{rat}} ∩ B_{q₀}|
≥ (μ_root/2)/⌈E_{q₀}²/(31q₀)⌉` (Lemma 3.6(2), `q₀` non-skewed), and `μ_root ≥ L_N(1/3, 2.80)`
(Lemma 4.4(2)); `T_{try,0} = ⌈8(L̂₁+1)³⌈E_{q₀}²/(31q₀)⌉/exp(2.75Λ̂_{1/3})⌉` independent trials all
fail with probability `≤ e^{−4(ln N)²}`. -/
theorem lemma_4_6_2_root_bad_timeout : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.Bt, ∀ c' ∈ C.Bt,
      (DescCtx.mk C c c').LocGoodRoot q₀ → L13 P.N 2.80 ≤ C.μroot q₀ →
      ((DescCtx.mk C c c').rootOut q₀).prob (fun o => o = .fail) ≤ exp (-4 * log P.N ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine ((lemma_4_6_2_root_skip).and hLN).mono fun P hP ⟨hsk, hL⟩ => ?_
  intro C hCP hC q₀ hq c hc c' hc' hLG hμ
  obtain ⟨-, hKpos, hfail, hs⟩ := hsk C hCP hC q₀ hq c hc c' hc' hLG hμ
  subst hCP
  obtain ⟨hqr, -⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqI, -, -⟩ := Finset.mem_filter.1 hqr
  have hqI' := Finset.mem_Ioc.1 hqI
  have hq1 : C.P.Q0 < 2 * q₀ := by omega
  have hq2 : q₀ ≤ C.P.Q0 := hqI'.2
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  have hTv := (DescCtx.mk C c c').valid_rootTrial q₀
  unfold DescCtx.rootOut
  refine (trialLoop_prob_fail_le _ _ hTv hfail _ le_rfl).trans ?_
  exact timeout_final hP hL q₀ hBq hq2 (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) hKpos
    (Dist.prob_nonneg hTv.1 _) hs

/-- **Root bad step (cross-divisibility)** (PDF p. 40, with p. 39): for
`a₀ = (a₀, b₀) ∈ R_{q₀}` and a prime `p₁ ∈ (B, Y₂]` with `p₁ ∤ b₀`,
`P_Lap(p₁ ∣ f_{c̃}(a₀)) ≤ 3L_N(1/3,−5)`. The shift `3(g₁X − g₀Y)uY^{d−1}` preserves `L̃_N` and
moves `f_{c̃}(a₀)` by `3q₀n_{rat}ub₀^{d−1}`, and `p₁ ∤ 3q₀n_{rat}b₀` (`p₁ ≤ Y₂ < q₀`, `n_{rat}` is
`B`-smooth); Lemma 4.2(2),(4) give `≤ e^{1/16}(2/B + L_N(1/3,−5)) ≤ 3L_N(1/3,−5)`. -/
theorem lemma_4_6_2_root_bad_cross : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ w ∈ P.Rq0 C.g₀ C.g₁ q₀,
      ∀ p : ℕ, p.Prime → P.B < p → p ≤ P.Y 2 → ¬ (p : ℤ) ∣ w.2 →
        C.P0 C.LNBt (C.Bt.filter fun c => (p : ℤ) ∣ C.f c w.1 w.2) ≤ 3 * L13 P.N (-5) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine (shift_prob.and (shift_basic.and (two_Y2_lt_Q0.and hLN))).mono
    fun P hP ⟨hsp, ⟨hd2, hN0, hB⟩, hY2, hL⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀ w hw p hp hBp hpY hpb
  subst hCP
  obtain ⟨-, hg0, -, hg1, hcop⟩ := C.g_facts hHyp
  obtain ⟨hg0', hg0'', hg1', hg1'', -⟩ := C.g_facts hHyp
  have hCN : C.N ≠ 0 := hN0
  have hd2' : 2 ≤ C.d := hd2
  obtain ⟨haB, hgcd, hq1, hq2⟩ := Params.Rq0_facts hq₀ hw
  have hR := Finset.mem_filter.1 hw
  have hlat : w ∈ C.P.latBoxPrim q₀ (Params.rrat C.g₀ C.g₁ q₀) := hR.1
  obtain ⟨hgN, hwt, hsf⟩ := hR.2
  have hInL : Params.InLam q₀ (Params.rrat C.g₀ C.g₁ q₀) w :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hlat).1).2
  have hqr := (Finset.mem_filter.1 hq₀).1
  obtain ⟨-, hqp, hqd⟩ := Finset.mem_filter.1 hqr
  have hqg1 : ¬ q₀ ∣ C.g₁ := fun h => hqd (dvd_mul_of_dvd_right h _)
  have hdvd := lam_rrat_dvd hqp hqg1 hInL
  set n : ℤ := w.1 * C.g₁ - w.2 * C.g₀ with hn
  set z : ℤ := n / q₀ with hz
  have hzz : z = Params.zab C.g₀ C.g₁ q₀ w := rfl
  have hnz : n = q₀ * z := (Int.mul_ediv_cancel' hdvd).symm
  have hz1 : 0 < z := by
    by_contra h; rw [← hzz] at hwt; unfold wt at hwt; rw [if_neg h] at hwt
    exact lt_irrefl _ hwt
  -- `p ∤ z` since `z` is `B`-smooth
  have hzq : ((z : ℤ) : ℚ) = ((n : ℤ) : ℚ) / q₀ := by
    rw [hz, Int.cast_div hdvd (by exact_mod_cast hqp.ne_zero)]; push_cast; rfl
  have hTr := Params.rat_case hP hL hq1 hq2 haB hg0' hg0'' hg1' hg1''
  rw [← hzq] at hTr
  obtain ⟨hy100, hu10⟩ := hTr.bounds hP hL
  obtain ⟨-, -, -, hysY, -⟩ := hTr
  have hYJ : C.P.Y C.P.J = C.P.B := Params.Y_of_ge hP hL le_rfl
  have hpz : ¬ (p : ℤ) ∣ z := by
    intro h
    have e : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz1.le
    have hwt' : 0 < wt (C.P.tuned ((z : ℤ) : ℚ) C.P.J).2 (C.P.tuned ((z : ℤ) : ℚ) C.P.J).1
        ((z.toNat : ℕ) : ℤ) := by rw [e]; exact hwt
    have hS := (lemma_3_5_1 _ _ z.toNat hy100 hu10 hwt').1
    have hdz : p ∣ z.toNat := by
      have : (p : ℤ) ∣ ((z.toNat : ℕ) : ℤ) := by rw [e]; exact h
      exact Int.natCast_dvd_natCast.1 this
    have hpm : p ∈ z.toNat.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, hdz, by omega⟩
    have := hS p hpm
    omega
  have hpq : ¬ (p : ℤ) ∣ (q₀ : ℤ) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hqp).1 (Int.natCast_dvd_natCast.1 h)
    omega
  have hn' : ¬ (p : ℤ) ∣ n := by rw [hnz]; exact not_dvd_mul_int hp hpq hpz
  have hk : ¬ (p : ℤ) ∣ 3 * (w.2 ^ (C.d - 1) * n) :=
    not_dvd_mul_int hp (not_dvd_three hB hBp) (not_dvd_mul_int hp (not_dvd_pow_int hp hpb _) hn')
  have hm := C.mN_mul hCN hcop
  let i1 : Fin (C.d + 1) := ⟨1, by omega⟩
  let i0 : Fin (C.d + 1) := ⟨0, by omega⟩
  have hij : i1 ≠ i0 := by simp [i1, i0, Fin.ext_iff]
  refine hsp C rfl hHyp (C.vecSh i1 i0) (fun c => (p : ℤ) ∣ C.f c w.1 w.2) p ?_
    (C.linf_vecSh_le hij (by omega) (by omega)) hBp ?_
  · rw [C.latHom_vecSh, ← hm]
    simp [i1, i0]
  · intro c
    have hfe : ∀ u ∈ Finset.Icc (-(C.P.shiftU0 : ℤ)) C.P.shiftU0,
        ((p : ℤ) ∣ C.f (c + u • C.vecSh i1 i0) w.1 w.2) ↔
          (p : ℤ) ∣ C.f c w.1 w.2 + (3 * (w.2 ^ (C.d - 1) * n)) * u := by
      intro u _
      have : C.f (c + u • C.vecSh i1 i0) w.1 w.2 =
          C.f c w.1 w.2 + (3 * (w.2 ^ (C.d - 1) * n)) * u := by
        rw [C.f_shift hd2' c u]; simp only [hn]; ring
      rw [this]
    have := card_dvd_le p hp (3 * (w.2 ^ (C.d - 1) * n)) (C.f c w.1 w.2) hk C.P.shiftU0
    rw [Finset.filter_congr hfe]
    exact this

/-- **Root bad step (numerics)** (PDF p. 40): `e^{−25(ln ln N)²} + e^{−4(ln N)²} +
2L_N(1/3,−0.4) + 9 log₂N · L_N(1/3,−5) ≤ 2e^{−25(ln ln N)²}`. -/
theorem lemma_4_6_2_root_bad_numeric : EvParams fun P =>
    exp (-25 * P.llN ^ 2) + exp (-4 * log P.N ^ 2) + 2 * L13 P.N (-0.4) +
      9 * logb 2 P.N * L13 P.N (-5) ≤ 2 * exp (-25 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le_exp_loglog 2 0 26 (ε := 0.4) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 1 26 (ε := 5) (by norm_num),
    eventually_const_mul_exp_loglog_le 3 (a := 26) (b := 25) (by norm_num),
    eventually_loglog_ge 20, eventually_log_ge 1] with N h1 h2 h3 h4 h5 P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ)) with hx
  simp only [pow_zero, mul_one, pow_one] at h1 h2
  have hlx : exp x = log (P.N : ℝ) := exp_log (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  have he : 10 * x ≤ exp x := by nlinarith
  have he2 : (10 * x) ^ 2 ≤ exp x ^ 2 := pow_le_pow_left₀ (by linarith) he 2
  have hT : exp (-4 * log (P.N : ℝ) ^ 2) ≤ exp (-26 * x ^ 2) := by
    apply exp_le_exp.2
    rw [← hlx]
    nlinarith
  have hlg : logb 2 (P.N : ℝ) ≤ 2 * (log P.N + 1) := by
    rw [logb, div_le_iff₀ (log_pos one_lt_two)]
    have := log_two_gt_d9
    nlinarith
  have hL5 : 0 ≤ L13 (P.N : ℝ) (-5) := (exp_pos _).le
  have : 9 * logb 2 (P.N : ℝ) * L13 P.N (-5) ≤ 18 * (log P.N + 1) * L13 P.N (-5) := by
    nlinarith
  linarith

/-- **Tree step (bad root)** (PDF p. 40): under `P_Lap^{⊗2}`,
`E[1_{B̃²_core} rootBad] ≤ 2e^{−25(ln ln N)²}`: not locally good `≤ e^{−25(ln ln N)²}`
(Lemma 4.4(2)); `q₀` is non-skewed (rationally good); timeout `≤ e^{−4(ln N)²}`; accepted
`a₀ ∈ R_{q₀}` (the trial's filters); `Pr[accept a₀] ≤ 2X_{a₀}/μ_root` and Lemma 4.4(2) give
`E_sk^{(0)}` mass `≤ 2L_N(1/3,−0.4)`; cross-divisibility `≤ 3L_N(1/3,−5)` per `p₁ ∤ b₀`
(Lemma 4.2(2),(4), shift `3(g₁X − g₀Y)uY^{d−1}`). -/
theorem lemma_4_6_2_tree_root_bad (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      C.E2 C.LNBt C.LNBt (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootBad q₀) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  have H := ((lemma_4_6_2_root_cancel_acc.and lemma_4_6_2_root_bad_timeout).and
    (lemma_4_6_2_root_bad_cross.and (lemma_4_4_2 hC))).and
    ((lemma_4_6_2_root_bad_numeric.and lemma_4_6_2_cancel_numeric).and
      (hLN.and (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩)))
  refine H.mono fun P hP ⟨⟨⟨hacc, htime⟩, hcross, h442⟩, ⟨hnum, hnum2⟩, hL, hN3⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀
  subst hCP
  set U := C.LNBt with hU
  set R := C.P.Rq0 C.g₀ C.g₁ q₀ with hR
  obtain ⟨hμ, hmom⟩ := h442 C rfl hHyp hg q₀ hq₀
  obtain ⟨hfirst, hloc, hesk⟩ := hmom true
  simp only [ite_true] at hfirst hloc hesk
  have hμpos : 0 < C.μroot q₀ := lt_of_lt_of_le (exp_pos _) hμ
  have hN0 : C.P.N ≠ 0 := by omega
  have hns : C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀) := (Finset.mem_filter.1 hq₀).2.1
  have he25 : 0 ≤ exp (-25 * C.P.llN ^ 2) := (exp_pos _).le
  by_cases hZ : C.Z0 U = 0
  · rw [C.E2_of_Z0_eq_zero (Or.inl hZ)]; linarith
  set T := exp (-4 * log (C.P.N : ℝ) ^ 2) with hT
  set Lg := logb 2 (C.P.N : ℝ) with hLg
  set μ := C.μroot q₀ with hμd
  have hLg0 : 0 ≤ Lg := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N))
  have hL5 : 0 ≤ L13 (C.P.N : ℝ) (-5) := (exp_pos _).le
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U, ∀ c' ∈ U, C.core c c' * (DescCtx.mk C c c').rootBad q₀ ≤
      ((if C.Zroot q₀ c < μ / 2 then 1 else 0) + T) +
        ∑ w ∈ R, (2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
          2 / μ * (C.X0a w c * C.crossInd w c c')) := fun c hc c' hc' =>
    DescCtx.rootBad_pt (C.LNBt_subset hc') hμpos (exp_pos _).le hns
      (fun hLG => htime C rfl hHyp q₀ hq₀ c (C.LNBt_subset hc) c' (C.LNBt_subset hc') hLG hμ)
      (fun hLG => hacc C rfl hHyp q₀ hq₀ c (C.LNBt_subset hc) c' (C.LNBt_subset hc') hLG hμpos)
      (fun w hw => (DescCtx.mk C c c').accRoot_eq_zero hN0 q₀ hw)
  refine (C.E2_mono hpt).trans ?_
  rw [C.E2_add, C.E2_add, C.E2_sum]
  -- local goodness
  have hA : C.E2 U U (fun c _ => if C.Zroot q₀ c < μ / 2 then (1 : ℝ) else 0) ≤
      exp (-25 * C.P.llN ^ 2) := by
    rw [C.E2_left hZ (fun c => if C.Zroot q₀ c < μ / 2 then (1 : ℝ) else 0)]
    exact hloc
  -- timeout
  have hTe : C.E2 U U (fun _ _ => T) = T := by
    have := C.E2_const_mul U U T (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, C.E2_one hZ hZ, mul_one]
  -- the sum over `R_{q₀}`
  have hterm : ∀ w ∈ R, C.E2 U U (fun c c' => 2 / μ * (if C.Esk0 w c then C.X0a w c else 0) +
        2 / μ * (C.X0a w c * C.crossInd w c c')) =
      2 / μ * C.E0 U (fun c => if C.Esk0 w c then C.X0a w c else 0) +
        2 / μ * C.E2 U U (fun c c' => C.X0a w c * C.crossInd w c c') := by
    intro w _
    rw [C.E2_add, C.E2_const_mul, C.E2_const_mul,
      C.E2_left hZ (fun c => if C.Esk0 w c then C.X0a w c else 0)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hS1 : ∑ w ∈ R, 2 / μ * C.E0 U (fun c => if C.Esk0 w c then C.X0a w c else 0) ≤
      2 * L13 C.P.N (-0.4) := by
    have e := C.E0_sum R U (fun w c => if C.Esk0 w c then C.X0a w c else 0)
    calc _ = 2 / μ * C.E0 U (fun c => ∑ w ∈ R, if C.Esk0 w c then C.X0a w c else 0) := by
          rw [← Finset.mul_sum, e]
      _ ≤ 2 / μ * (L13 C.P.N (-0.4) * μ) := mul_le_mul_of_nonneg_left hesk (by positivity)
      _ = _ := by field_simp
  set e := exp (-26 * C.P.llN ^ 2) with he
  have hS2 : ∑ w ∈ R, 2 / μ * C.E2 U U (fun c c' => C.X0a w c * C.crossInd w c c') ≤
      2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) := by
    calc _ ≤ ∑ w ∈ R, 2 / μ * (3 * L13 C.P.N (-5) * Lg * ((1 + e) * C.ν0 w)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
            ((C.E2_X0a_crossInd_le U w (by positivity)
              (fun p hp hB hY hb => hcross C rfl hHyp hg q₀ hq₀ w hw p hp hB hY hb)
              (fun c hc => C.crossP_card_le hP hL hHyp hq₀ hw (C.LNBt_subset hc))).trans
              (mul_le_mul_of_nonneg_left (hfirst w hw) (by positivity))) (by positivity)
      _ = 2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) / μ * ∑ w ∈ R, C.ν0 w := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by
          have hνsum : ∑ w ∈ R, C.ν0 w = μ := rfl
          rw [hνsum]; field_simp
  have hS3 : 2 * (1 + e) * (3 * L13 C.P.N (-5) * Lg) ≤ 9 * Lg * L13 C.P.N (-5) := by
    have : 0 ≤ 3 * L13 C.P.N (-5) * Lg := by positivity
    nlinarith
  rw [hTe]
  linarith

/-! ### Assembly of the path telescoping -/

/-- **L4.6(2) step (path telescoping)** (PDF pp. 40–41): for `q₀ ∈ Q₀(g₀,g₁)`, on
`B̃²_core ∩ {q₀ ∤ c_{1,d}c_{2,d}}` (and `gcd(c_{1,d}c_{2,d},N) = 1`), `DescentTree(q₀) = FAIL`
forces a failure at some node `r ≤ r_max` of a valid chain (local goodness, timeout,
`a* ∉ A_clean`, `E_sk`, or cross-divisibility at the root), each of conditional probability
`≤ 2e^{−25(ln ln N)²}` by Lemma 4.4(1),(2), Lemma 3.6(4), Lemma 4.2(2),(4); telescoping backwards
with `≤ log₂N` candidate children and the smoothness-cancelling bound `< 3` gives
`∑_{r=0}^{r_max} (3 log₂N)^r · 2e^{−25(ln ln N)²}`, `r_max = ⌊(J−1)/2⌋ + 1`. -/
theorem lemma_4_6_2_step_tree (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      C.E2 C.LNBt C.LNBt (C.treeFail q₀) ≤
        ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2),
          (3 * logb 2 P.N) ^ r * (2 * exp (-25 * P.llN ^ 2)) := by
  have H := (lemma_4_6_2_tree_local.and (lemma_4_6_2_tree_root_bad hC)).and
    (((lemma_4_6_2_tree_node_bad hC).and (lemma_4_6_2_tree_root_cancel hC)).and
      ((lemma_4_6_2_tree_node_cancel hC).and
        (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩)))
  refine H.mono fun P _ ⟨⟨hloc, hrb⟩, ⟨hnb, hrc⟩, hnc, hN⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀
  subst hCP
  set K0 := 2 * exp (-25 * C.P.llN ^ 2) with hK0
  set L := 3 * logb 2 (C.P.N : ℝ) with hL
  have hK0n : 0 ≤ K0 := by positivity
  have hLn : 0 ≤ L := mul_nonneg (by norm_num)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N)))
  -- depth induction below a good node
  have claim : ∀ r, ∀ v, C.GoodNode v →
      C.E2 (C.slice v .one) (C.slice v .two)
        (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).badSum r v) ≤ L ^ r * K0 := by
    intro r
    induction r with
    | zero =>
      intro v hv
      simpa [DescCtx.badSum] using hnb C rfl hHyp hg v hv
    | succ r ih =>
      intro v hv
      have := hnc C rfl hHyp hg v hv (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSum r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSum_nonneg _ r k) ih
      simp only [DescCtx.badSum]
      calc _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  have hroot : ∀ r, C.E2 C.LNBt C.LNBt
      (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) ≤ L ^ r * K0 := by
    intro r
    cases r with
    | zero => simpa [DescCtx.rootSum] using hrb C rfl hHyp hg q₀ hq₀
    | succ r =>
      have := hrc C rfl hHyp hg q₀ hq₀ (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSum r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSum_nonneg _ r k) (claim r)
      simp only [DescCtx.rootSum]
      calc _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  calc C.E2 C.LNBt C.LNBt (C.treeFail q₀)
      ≤ C.E2 C.LNBt C.LNBt (fun c₁ c₂ => ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2),
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) := by
        refine C.E2_mono fun c₁ h₁ c₂ h₂ => ?_
        unfold PolyCtx.treeFail
        split_ifs with hc
        · obtain ⟨hb₁, hb₂, hq, hgcd⟩ := hc
          have hcore : C.core c₁ c₂ = 1 := by unfold PolyCtx.core; simp [hb₁, hb₂]
          simp only [hcore, one_mul]
          exact hloc C rfl hHyp hg q₀ hq₀ c₁ h₁ c₂ h₂ hq hgcd
        · exact Finset.sum_nonneg fun r _ =>
            mul_nonneg (C.core_nonneg c₁ c₂) (DescCtx.rootSum_nonneg _ q₀ r)
    _ = ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2), C.E2 C.LNBt C.LNBt
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) :=
        C.E2_sum _ _ _ (fun r c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r)
    _ ≤ _ := Finset.sum_le_sum fun r _ => by
        have := hroot r
        simp only [hL, hK0] at this
        exact this

end IntegerFactorization
